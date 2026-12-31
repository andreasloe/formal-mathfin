/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.Insolvency

/-!
# Debt coverage at a valuation node

Compare the cash available at each maturity with the library's risk-free debt
cash flow. Conditional expectations are compared only on the date-t event A.
Positive probability of an intersection with A is equivalent to positive
conditional probability given this event when it has positive probability.
At liquidation the remaining debt is zero. For a perpetual firm the discounted
conditional debt must tend to zero. Neither conclusion asserts a loss to lenders.

## Main definitions

* `DebtPolicy`: adapted balances and contractual coupons with a deterministic floor.
* `Shortfall`: a funding gap before any intervention at a positive date.

## Main results

* `DebtPolicy.measurableSet_shortfall`: observability at maturity.
* `DebtPolicy.coverage`: a discounted bound including terminal debt.
* `DebtPolicy.finite_illiquidity` and `DebtPolicy.perpetual_illiquidity`:
  negative ex post equity implies a possible later shortfall.
* `illiquid_or_overIndebted` and `exAnte_illiquidity`: reduction at the payment date.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027],
  Chapter 2 (DCF framework).

## Tags

insolvency, debt, discounted cash flow, MSC 91G20, JEL G33
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathFinLib.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {F : Filtration ℕ m} {CF V D c : ℕ → Ω → ℝ} {r : ℕ → ℝ} {t T : ℕ} {A : Set Ω}

/-- At date zero no previous balance falls due. -/
def Shortfall (CF D c : ℕ → Ω → ℝ) : ℕ → Ω → Prop
  | 0, _ => False
  | i + 1, ω => Illiquid (CF (i + 1) ω) (D (i + 1) ω) ((1 + c i ω) * D i ω)

/-- A coupon is fixed at origination, not at maturity. A zero balance places
no restriction on the reported coupon. -/
structure DebtPolicy (Q : Measure Ω) (F : Filtration ℕ m)
    (D c : ℕ → Ω → ℝ) (r : ℕ → ℝ) : Prop where
  balance : Adapted F D
  coupon : Adapted F c
  integrable : ∀ i, Integrable (D i) Q
  nonneg : ∀ i, ∀ᵐ ω ∂Q, 0 ≤ D i ω
  floor : ∀ i, ∀ᵐ ω ∂Q, 0 < D i ω → r i ≤ c i ω
  gross : ∀ i, 0 < 1 + r i

/-- Ex ante over-indebtedness gives a shortfall now or negative equity after refinancing. -/
theorem illiquid_or_overIndebted {v x d b : ℝ} (h : OverIndebtedExAnte v x b) :
    Illiquid x d b ∨ OverIndebtedExPost v d := by
  unfold OverIndebtedExAnte at h
  unfold Illiquid OverIndebtedExPost
  by_cases hx : x + d < b
  · exact Or.inl hx
  · exact Or.inr (by linarith)

namespace DebtPolicy

/-- Each positive-date event is measurable at that date under the policy. -/
theorem measurableSet_shortfall (h : DebtPolicy Q F D c r) (hf : Adapted F CF) (i : ℕ) :
    MeasurableSet[F (i + 1)] {ω | Shortfall CF D c (i + 1) ω} :=
  measurableSet_illiquid hf h.balance h.coupon i

private theorem debt_integrable (h : DebtPolicy Q F D c r) (i : ℕ) :
    Integrable (debtCashFlow D r (i + 1)) Q :=
  ((h.integrable i |>.add ((h.integrable i).const_mul (r i))).sub (h.integrable (i + 1)))

private theorem debt_step [IsProbabilityMeasure Q] (h : DebtPolicy Q F D c r) (i : ℕ) :
    (1 + r i) • D i =ᵐ[Q] Q[debtCashFlow D r (i + 1) + D (i + 1) | F i] := by
  have he : debtCashFlow D r (i + 1) + D (i + 1) = (1 + r i) • D i :=
    funext (debtCashFlow_add_value D r i)
  rw [he, condExp_of_stronglyMeasurable (F.le i)
    ((h.balance i).const_smul (1 + r i)).stronglyMeasurable
    ((h.integrable i).const_mul (1 + r i))]

private theorem on_node (hA : MeasurableSet[F t] A)
    {f g : Ω → ℝ} (hf : Integrable f Q) (hg : Integrable g Q)
    (hle : ∀ᵐ ω ∂Q, ω ∈ A → f ω ≤ g ω) :
    ∀ᵐ ω ∂Q, ω ∈ A → Q[f | F t] ω ≤ Q[g | F t] ω := by
  have hm := F.le t A hA
  have hi : A.indicator f ≤ᵐ[Q] A.indicator g := by
    filter_upwards [hle] with ω hw
    by_cases ha : ω ∈ A
    · simpa only [Set.indicator_of_mem ha] using hw ha
    · simp [ha]
  filter_upwards [condExp_mono (m := F t) (hf.indicator hm) (hg.indicator hm) hi,
    condExp_indicator hf hA, condExp_indicator hg hA] with ω hw h₁ h₂ ha
  rwa [h₁, h₂, Set.indicator_of_mem ha, Set.indicator_of_mem ha] at hw

/-- Under liquidity on A, the discounted cash flows plus discounted remaining
debt cover the balance at t. Only the risk-free comparator is integrated. -/
theorem coverage (h : DebtPolicy Q F D c r)
    (he : IsEquivProbMeasure P Q) (hA : MeasurableSet[F t] A)
    (hf : ∀ i, Integrable (CF (i + 1)) Q) (ht : t ≤ T)
    (hl : ∀ s ∈ Finset.Ioc t T, P {ω | ω ∈ A ∧ Shortfall CF D c s ω} = 0) :
    ∀ᵐ ω ∂P, ω ∈ A → D t ω ≤
      (∑ s ∈ Finset.Ioc t T, Q[CF s | F t] ω / discountDenom r t s) +
        Q[D T | F t] ω / discountDenom r t T := by
  let _ := he.isProb
  apply he.ac'.ae_le
  have hb := valuationWithContinuation (T := T) (fun i _ => h.debt_integrable i)
    (fun i _ => h.integrable i) (h.balance t) (fun i _ => (h.gross i).ne')
    (fun i _ => h.debt_step i) ht le_rfl
  have hcmp : ∀ᵐ ω ∂Q, ∀ s ∈ Finset.Ioc t T, ω ∈ A →
      Q[debtCashFlow D r s | F t] ω ≤ Q[CF s | F t] ω := by
    apply ae_all_iff.mpr
    intro s
    by_cases hs : s ∈ Finset.Ioc t T
    swap
    · simp [hs]
    simp only [hs, forall_const]
    cases s with
    | zero => simp at hs
    | succ i =>
      apply on_node hA (h.debt_integrable i) (hf i)
      have hn : ∀ᵐ ω ∂P, ¬ (ω ∈ A ∧ Shortfall CF D c (i + 1) ω) := by
        simpa only [ae_iff, not_not] using hl _ hs
      filter_upwards [he.ac.ae_le hn, h.nonneg i, h.floor i] with ω hw hd hc ha
      have hp := le_of_not_gt (show ¬ Illiquid (CF (i + 1) ω) (D (i + 1) ω)
        ((1 + c i ω) * D i ω) from fun e => hw ⟨ha, e⟩)
      have hr : r i * D i ω ≤ c i ω * D i ω := by
        rcases hd.eq_or_lt with hz | hz
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_right (hc hz) hd
      linarith [debtCashFlow_add_value D r i ω]
  filter_upwards [hb, hcmp] with ω hw hs ha
  rw [hw]
  exact add_le_add_left (Finset.sum_le_sum fun s hst =>
    div_le_div_of_nonneg_right (hs s hst ha)
      (discountDenom_pos (fun i _ => h.gross i)).le) _

private theorem node_contradiction (hp : 0 < P A)
    (hbad : ∀ᵐ ω ∂P, ω ∈ A → OverIndebtedExPost (V t ω) (D t ω))
    (hgood : ∀ᵐ ω ∂P, ω ∈ A → D t ω ≤ V t ω) : False := by
  have hn : ∀ᵐ ω ∂P, ω ∉ A := by
    filter_upwards [hbad, hgood] with ω hb hg ha
    exact (not_lt.mpr (hg ha)) (hb ha)
  exact hp.ne' (by simpa [ae_iff] using hn)

/-- Negative equity after payment forces a later shortfall before or at liquidation. -/
theorem finite_illiquidity (h : DebtPolicy Q F D c r)
    (he : IsEquivProbMeasure P Q) (hA : MeasurableSet[F t] A) (hp : 0 < P A)
    (hf : ∀ i, Integrable (CF (i + 1)) Q) (ht : t ≤ T) (hz : D T =ᵐ[Q] 0)
    (hv : V t =ᵐ[Q] fun ω =>
      ∑ s ∈ Finset.Ioc t T, Q[CF s | F t] ω / discountDenom r t s)
    (hb : ∀ᵐ ω ∂P, ω ∈ A → OverIndebtedExPost (V t ω) (D t ω)) :
    ∃ s ∈ Finset.Ioc t T, 0 < P {ω | ω ∈ A ∧ Shortfall CF D c s ω} := by
  by_contra! hn
  have hzero : Q[D T | F t] =ᵐ[Q] 0 := by
    simpa using condExp_congr_ae (m := F t) hz
  have hh := h.coverage he hA hf ht (fun i hi => nonpos_iff_eq_zero.mp (hn i hi))
  apply node_contradiction hp hb
  filter_upwards [hh, he.ac'.ae_le hv, he.ac'.ae_le hzero] with ω hw hwv hwz ha
  simpa [hwv, hwz] using hw ha

/-- Under conditional DCF valuation and debt transversality the date can depend on A. -/
theorem perpetual_illiquidity (h : DebtPolicy Q F D c r)
    (he : IsEquivProbMeasure P Q) (hA : MeasurableSet[F t] A) (hp : 0 < P A)
    (hf : ∀ i, Integrable (CF (i + 1)) Q)
    (hv : ∀ᵐ ω ∂Q, Tendsto (fun n => ∑ s ∈ Finset.Ioc t (t + n),
      Q[CF s | F t] ω / discountDenom r t s) atTop (𝓝 (V t ω)))
    (hz : ∀ᵐ ω ∂Q, Tendsto (fun n =>
      Q[D (t + n) | F t] ω / discountDenom r t (t + n)) atTop (𝓝 0))
    (hb : ∀ᵐ ω ∂P, ω ∈ A → OverIndebtedExPost (V t ω) (D t ω)) :
    ∃ s > t, 0 < P {ω | ω ∈ A ∧ Shortfall CF D c s ω} := by
  by_contra! hn
  have hh : ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∈ A → D t ω ≤
      (∑ s ∈ Finset.Ioc t (t + n), Q[CF s | F t] ω / discountDenom r t s) +
        Q[D (t + n) | F t] ω / discountDenom r t (t + n) :=
    ae_all_iff.mpr fun n => h.coverage he hA hf (Nat.le_add_right t n)
      (fun i hi => nonpos_iff_eq_zero.mp (hn i (Finset.mem_Ioc.mp hi).1))
  apply node_contradiction hp hb
  filter_upwards [hh, he.ac'.ae_le hv, he.ac'.ae_le hz] with ω hw hwv hwz ha
  simpa only [add_zero] using ge_of_tendsto (hwv.add hwz) (Eventually.of_forall fun n => hw n ha)

end DebtPolicy

/-- Use either horizon's post-payment implication. If the current shortfall event
is null on the node, ex ante over-indebtedness gives negative equity there a.s. -/
theorem exAnte_illiquidity {i : ℕ} {dates : Set ℕ}
    (hb : ∀ᵐ ω ∂P, ω ∈ A → OverIndebtedExAnte (V (i + 1) ω) (CF (i + 1) ω)
      ((1 + c i ω) * D i ω))
    (later : (∀ᵐ ω ∂P, ω ∈ A → OverIndebtedExPost (V (i + 1) ω) (D (i + 1) ω)) →
      ∃ s ∈ dates, 0 < P {ω | ω ∈ A ∧ Shortfall CF D c s ω}) :
    ∃ s ∈ insert (i + 1) dates, 0 < P {ω | ω ∈ A ∧ Shortfall CF D c s ω} := by
  by_cases hn : P {ω | ω ∈ A ∧ Shortfall CF D c (i + 1) ω} = 0
  · have hn' : ∀ᵐ ω ∂P, ¬ (ω ∈ A ∧ Shortfall CF D c (i + 1) ω) := by
      simpa only [ae_iff, not_not] using hn
    obtain ⟨s, hs, hp⟩ := later (by
      filter_upwards [hb, hn'] with ω ho hx ha
      exact (illiquid_or_overIndebted (ho ha)).resolve_left fun e => hx ⟨ha, e⟩)
    exact ⟨s, Set.mem_insert_of_mem _ hs, hp⟩
  · exact ⟨i + 1, Set.mem_insert _ _, pos_of_ne_zero hn⟩

end MathFinLib.DCF
