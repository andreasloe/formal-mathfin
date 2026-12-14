/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFin.Pricing.DCF.RiskNeutralValuation
public import MathFin.Pricing.FTAP.FTAP
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Discounted gains and the risk-neutral pricing recursion

For deterministic risk-free rates, the discounted gains process includes the ex-payment
value and all discounted payments through the current date, starting at date one.
The equivalence of Q (a probability measure) to P, adaptedness and integrability are
separate hypotheses; the recursion alone does not imply them.

## Main definitions

* `discountedPayments`, `discountedGains`
* `firmCashFlowAfterTax`, `taxShield`

## Main results

* `isEMM_discountedGains_iff`: the gains martingale condition is equivalent to the
  one-period risk-neutral pricing recursion under the stated analytic assumptions.
* `debtInterest_eq_of_isEMM`: full repayment and interest known at the borrowing date,
  together with the debt gains martingale condition, imply risk-free interest.
* `firmIncomeTax_difference_of_isEMM`: for an unlevered and a levered firm whose
  tax bases differ only by interest, the tax difference equals the constant tax
  rate times risk-free interest under the debt gains martingale condition.
* `firmCashFlowAfterTax_difference`: equal pre-tax, pre-financing cash flows imply
  that the difference in total after-tax cash flows equals the tax difference.
* `taxShield_eq_of_taxDifference`: the tax shield can be represented by the
  discounted conditional expectations of the tax-rate-weighted interest.
* `modiglianiMiller_withTaxes`: the levered firm value equals the unlevered
  firm value plus the tax shield under common risk-neutral valuation and equal
  pre-tax, pre-financing cash flows, with zero terminal ex-payment values.
* `fernandezTheorem`: the levered firm value equals the unlevered firm value
  plus the tax-rate-weighted current debt and discounted expected debt changes.
* `myersTheorem`: deterministic debt balances yield the APV tax-shield formula.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027]

## Tags

discounted cash flow, equivalent martingale measure, risk-neutral valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFin.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- The cumulative payments discounted to date zero, excluding date zero itself. -/
noncomputable def discountedPayments (r : ℕ → ℝ) (CF : Process Ω) (t : ℕ) : Ω → ℝ :=
  ∑ s ∈ Finset.Ioc 0 t, (discountDenom r 0 s)⁻¹ • CF s

/-- Discounted ex-payment value plus cumulative discounted payments. -/
noncomputable def discountedGains (r : ℕ → ℝ) (CF V : Process Ω) : Process Ω :=
  fun t => (discountDenom r 0 t)⁻¹ • V t + discountedPayments r CF t

/-- For a probability measure Q equivalent to P, deterministic positive gross risk-free rates,
adapted integrable payments and values, a discounted gains martingale up to the
horizon is equivalent to the almost sure one-period risk-neutral pricing recursion. -/
theorem isEMM_discountedGains_iff {P Q : Measure Ω} {F : Filtration ℕ m}
    {CF V : Process Ω} {r : ℕ → ℝ} {T : ℕ}
    (hequiv : IsEquivProbMeasure P Q)
    (hr : ∀ i < T, 0 < 1+r i)
    (hCF : ∀ i < T, Integrable (CF (i+1)) Q)
    (hV : ∀ i ≤ T, Integrable (V i) Q)
    (hCFknown : ∀ i < T, Measurable[F (i+1)] (CF (i+1)))
    (hVknown : ∀ i ≤ T, Measurable[F i] (V i)) :
    IsEMM F P (discountedGains r CF V) T Q ↔
      ∀ i < T, (1+r i) • V i =ᵐ[Q] Q[CF (i+1) + V (i+1) | F i] := by
  haveI := hequiv.isProb
  have hA (t : ℕ) (ht : t ≤ T) :
      StronglyMeasurable[F t] (discountedPayments r CF t) ∧
        Integrable (discountedPayments r CF t) Q := by
    induction t with
    | zero => simp [discountedPayments, stronglyMeasurable_zero]
    | succ t ih =>
      obtain ⟨hm, hi⟩ := ih (Nat.le_of_succ_le ht)
      rw [discountedPayments, Finset.sum_Ioc_succ_top (Nat.zero_le t)]
      change StronglyMeasurable[F (t+1)]
        (discountedPayments r CF t + (discountDenom r 0 (t+1))⁻¹ • CF (t+1)) ∧
        Integrable
          (discountedPayments r CF t + (discountDenom r 0 (t+1))⁻¹ • CF (t+1)) Q
      exact ⟨(hm.mono (F.mono (Nat.le_succ t))).add
        ((hCFknown t ht).stronglyMeasurable.const_smul _),
        hi.add ((hCF t ht).const_mul _)⟩
  have hGm (t : ℕ) (ht : t ≤ T) :
      StronglyMeasurable[F t] (discountedGains r CF V t) :=
    ((hVknown t ht).stronglyMeasurable.const_smul _).add (hA t ht).1
  have hGi (t : ℕ) (ht : t ≤ T) : Integrable (discountedGains r CF V t) Q :=
    ((hV t ht).const_mul _).add (hA t ht).2
  have hstep (t : ℕ) (ht : t < T) :
      (discountedGains r CF V t =ᵐ[Q] Q[discountedGains r CF V (t+1) | F t]) ↔
      (1+r t) • V t =ᵐ[Q] Q[CF (t+1) + V (t+1) | F t] := by
    have hB := discountDenom_ne_zero (t := 0) (s := t)
      (fun i hi => (hr i hi).ne') ht.le
    have hpay : Integrable ((discountDenom r 0 (t+1))⁻¹ • (CF (t+1) + V (t+1))) Q :=
      ((hCF t ht).add (hV (t+1) ht)).const_mul _
    have heq : discountedGains r CF V (t+1) =
        (discountDenom r 0 (t+1))⁻¹ • (CF (t+1) + V (t+1)) +
          discountedPayments r CF t := by
      funext ω
      simp only [discountedGains, discountedPayments,
        Finset.sum_Ioc_succ_top (Nat.zero_le t), Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hc : Q[discountedGains r CF V (t+1) | F t] =ᵐ[Q]
        (discountDenom r 0 (t+1))⁻¹ • Q[CF (t+1) + V (t+1) | F t] +
          discountedPayments r CF t := by
      rw [heq]
      filter_upwards [condExp_add hpay (hA t ht.le).2 (F t),
        condExp_smul (discountDenom r 0 (t+1))⁻¹ (CF (t+1) + V (t+1)) (F t)
          (μ := Q)] with ω hadd hsmul
      rw [hadd]
      simp only [Pi.add_apply]
      rw [hsmul, condExp_of_stronglyMeasurable (F.le t) (hA t ht.le).1 (hA t ht.le).2]
    apply eventually_congr
    filter_upwards [hc] with ω hω
    rw [hω]
    simp only [discountedGains, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      discountDenom_succ r (Nat.zero_le t)]
    rw [add_right_cancel_iff, inv_mul_eq_div, inv_mul_eq_div,
      div_eq_div_iff hB (mul_ne_zero hB (hr t ht).ne')]
    constructor
    · intro h
      apply mul_right_cancel₀ hB
      convert h using 1 <;> ring
    · intro h
      convert congrArg (fun x : ℝ => x * discountDenom r 0 t) h using 1 <;> ring
  constructor
  · intro h t ht
    exact (hstep t ht).mp (h.condExp_eq (Nat.le_succ t) ht).symm
  · intro h
    exact IsEMM.of_condExp_succ hequiv hGm hGi
      (fun t ht => (hstep t ht).mpr (h t ht))

/-- Treat debt as a traded security with market value `D` and net payments `CF`.
At the next date the old balance is repaid in full with interest `Z`, and the
new balance is raised at its market value. Thus the net payment plus the new
market value equals the old balance plus interest. If the interest is already
known at the borrowing date and discounted gains form a martingale under an
equivalent probability measure, the interest equals `debtInterest D r` almost
surely under `Q`. The interest rate is not assumed in the repayment identity. -/
theorem debtInterest_eq_of_isEMM {P Q : Measure Ω} {F : Filtration ℕ m}
    {CF D Z : Process Ω} {r : ℕ → ℝ} {T t : ℕ}
    (hr : ∀ i < T, 0 < 1+r i)
    (hCF : ∀ i < T, Integrable (CF (i+1)) Q)
    (hD : ∀ i ≤ T, Integrable (D i) Q)
    (hCFknown : ∀ i < T, Measurable[F (i+1)] (CF (i+1)))
    (hDknown : ∀ i ≤ T, Measurable[F i] (D i))
    (hEMM : IsEMM F P (discountedGains r CF D) T Q) (ht : t < T)
    (hpayoff : CF (t+1) + D (t+1) = D t + Z (t+1))
    (hZknown : Measurable[F t] (Z (t+1))) :
    Z (t+1) =ᵐ[Q] debtInterest D r (t+1) := by
  haveI := hEMM.isProb
  have hstep := (isEMM_discountedGains_iff hEMM.toIsEquivProbMeasure
    hr hCF hD hCFknown hDknown).mp hEMM t ht
  have hInt : Integrable (D t + Z (t+1)) Q := by
    rw [← hpayoff]
    exact (hCF t ht).add (hD (t+1) ht)
  have hce : Q[CF (t+1) + D (t+1) | F t] =ᵐ[Q] D t + Z (t+1) := by
    rw [hpayoff, condExp_of_stronglyMeasurable (F.le t)
      ((hDknown t ht.le).add hZknown).stronglyMeasurable hInt]
  filter_upwards [hstep.trans hce] with ω hω
  change (1 + r t) * D t ω = D t ω + Z (t+1) ω at hω
  change Z (t+1) ω = r t * D t ω
  rw [add_mul, one_mul] at hω
  exact (add_left_cancel hω).symm

/-! ## Comparison of an unlevered and a levered firm -/

/-- The unlevered and levered firms have separate tax-base processes `Bu` and
`Bl`. Under a common constant firm income tax tariff, their bases differ only
by the interest `Z` paid by the levered firm. If its debt satisfies the
default-free repayment and pricing hypotheses of `debtInterest_eq_of_isEMM`,
the difference between their tax liabilities is the constant tax rate times
risk-free interest on the preceding debt market value, almost surely under
`Q`. No formula for either tax base in terms of operating cash flows is
required. Adaptedness of the two tax bases is needed for adapted tax liabilities
but not for this payment identity; see `firmIncomeTax_adapted`. -/
theorem firmIncomeTax_difference_of_isEMM {P Q : Measure Ω} {F : Filtration ℕ m}
    {Bu Bl CF D Z : Process Ω} {τ : ℝ → ℝ} {r : ℕ → ℝ} {T : ℕ}
    (hτ : IsConstantTaxTariff τ)
    (hbase : ∀ s ω, Bl s ω = Bu s ω - Z s ω)
    (hr : ∀ i < T, 0 < 1+r i)
    (hCF : ∀ i < T, Integrable (CF (i+1)) Q)
    (hD : ∀ i ≤ T, Integrable (D i) Q)
    (hCFknown : ∀ i < T, Measurable[F (i+1)] (CF (i+1)))
    (hDknown : ∀ i ≤ T, Measurable[F i] (D i))
    (hEMM : IsEMM F P (discountedGains r CF D) T Q)
    (hpayoff : ∀ t < T, CF (t+1) + D (t+1) = D t + Z (t+1))
    (hZknown : ∀ t < T, Measurable[F t] (Z (t+1))) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ (∀ b : ℝ, τ b = τ₀) ∧
      ∀ t < T, ∀ᵐ ω ∂Q, firmIncomeTax τ Bu (t+1) ω - firmIncomeTax τ Bl (t+1) ω =
        τ₀ * (r t * D t ω) := by
  obtain ⟨τ₀, hpos, hlt, hrate, htax⟩ := firmIncomeTax_difference hτ hbase
  refine ⟨τ₀, hpos, hlt, hrate, ?_⟩
  intro t ht
  filter_upwards [debtInterest_eq_of_isEMM hr hCF hD hCFknown hDknown hEMM ht
    (hpayoff t ht) (hZknown t ht)] with ω hω
  change Z (t+1) ω = r t * D t ω at hω
  rw [htax (t+1) ω, hω]

/-- Cash flow to all capital providers after firm income tax, where `X`
denotes cash flow before firm income tax and financing payments. -/
noncomputable def firmCashFlowAfterTax (τ : ℝ → ℝ) (B X : Process Ω) : Process Ω :=
  fun t ω => X t ω - firmIncomeTax τ B t ω

/-- Compare two firms whose pre-tax, pre-financing cash flows are equal.
The levered firm's total after-tax cash flow minus the unlevered firm's
equals the unlevered tax liability minus the levered tax liability. The
equality of the pre-tax cash flows is an explicit assumption, independent
of the relation between the tax bases. -/
theorem firmCashFlowAfterTax_difference {τ : ℝ → ℝ} {Bu Bl Xu Xl : Process Ω}
    (hpre : ∀ s ω, Xu s ω = Xl s ω) (s : ℕ) (ω : Ω) :
    firmCashFlowAfterTax τ Bl Xl s ω - firmCashFlowAfterTax τ Bu Xu s ω =
      firmIncomeTax τ Bu s ω - firmIncomeTax τ Bl s ω := by
  simp only [firmCashFlowAfterTax, hpre]
  ring

/-- Finite-horizon tax shield at date `t`: discounted conditional expectations
of future differences between the unlevered and levered firm's tax liabilities,
through date `T`. Under the risk-neutral probability measure, integrability of
these differences and positive gross risk-free rates, this is their pricing
formula. No continuation value beyond `T` is included. -/
noncomputable def taxShield (Q : Measure Ω) (F : Filtration ℕ m)
    (τ : ℝ → ℝ) (Bu Bl : Process Ω) (r : ℕ → ℝ) (t T : ℕ) : Ω → ℝ :=
  fun ω => ∑ s ∈ Finset.Ioc t T,
    (Q[firmIncomeTax τ Bu s - firmIncomeTax τ Bl s | F t]) ω / discountDenom r t s

/-- When the tax difference at each positive date equals the constant rate
times the risk-free interest on the preceding debt market value, as in
`firmIncomeTax_difference_of_isEMM`, the tax shield equals the discounted
conditional-expectation expression for these interest-related tax differences,
almost surely under `Q`. This substitution does not require the analytic
hypotheses for interpreting the expression as a market value. -/
theorem taxShield_eq_of_taxDifference {Q : Measure Ω} {F : Filtration ℕ m}
    {τ : ℝ → ℝ} {Bu Bl D : Process Ω} {r : ℕ → ℝ} {τ₀ : ℝ} {t T : ℕ}
    (htax : ∀ i < T, ∀ᵐ ω ∂Q, firmIncomeTax τ Bu (i+1) ω -
      firmIncomeTax τ Bl (i+1) ω = τ₀ * (r i * D i ω)) :
    taxShield Q F τ Bu Bl r t T =ᵐ[Q] fun ω =>
      ∑ s ∈ Finset.Ioc t T, (Q[τ₀ • debtInterest D r s | F t]) ω / discountDenom r t s := by
  have hcond : ∀ᵐ ω ∂Q, ∀ s : ℕ, s ∈ Finset.Ioc t T →
      (Q[firmIncomeTax τ Bu s - firmIncomeTax τ Bl s | F t]) ω =
        (Q[τ₀ • debtInterest D r s | F t]) ω := by
    rw [ae_all_iff]
    intro s
    by_cases hs : s ∈ Finset.Ioc t T
    · have hce : Q[firmIncomeTax τ Bu s - firmIncomeTax τ Bl s | F t] =ᵐ[Q]
          Q[τ₀ • debtInterest D r s | F t] := by
        apply condExp_congr_ae
        cases s with
        | zero => exact False.elim (Nat.not_lt_zero t (Finset.mem_Ioc.mp hs).1)
        | succ i =>
          filter_upwards [htax i (Finset.mem_Ioc.mp hs).2] with ω hω
          exact hω
      exact hce.mono fun _ hω _ => hω
    · exact ae_of_all _ fun _ h => (hs h).elim
  filter_upwards [hcond] with ω hω
  unfold taxShield
  apply Finset.sum_congr rfl
  intro s hs
  rw [hω s hs]

/-- Modigliani-Miller theorem with firm income taxes over a finite horizon.
The two firms have identical pre-tax, pre-financing cash flows. Their total
after-tax cash flows and market values satisfy the one-period pricing equations
under the same risk-neutral probability and risk-free rates, and both terminal
ex-payment values vanish. Then the levered firm value equals the unlevered firm
value plus the tax shield, almost surely under the pricing measure. Neither
the precise calculation of the tax bases nor a particular financing policy is
required for this valuation identity. The relation to interest payments is
provided separately by `firmIncomeTax_difference_of_isEMM`. -/
theorem modiglianiMiller_withTaxes {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℕ m} {τ : ℝ → ℝ} {Bu Bl Xu Xl Vu Vl : Process Ω}
    {r : ℕ → ℝ} {t T : ℕ} (hpre : ∀ s ω, Xu s ω = Xl s ω)
    (hCu : ∀ i < T, Integrable (firmCashFlowAfterTax τ Bu Xu (i+1)) Q)
    (hCl : ∀ i < T, Integrable (firmCashFlowAfterTax τ Bl Xl (i+1)) Q)
    (hVu : ∀ i ≤ T, Integrable (Vu i) Q) (hVl : ∀ i ≤ T, Integrable (Vl i) Q)
    (hVuknown : Measurable[F t] (Vu t)) (hVlknown : Measurable[F t] (Vl t))
    (hr : ∀ i < T, 0 < 1+r i)
    (hstepu : ∀ i < T, (1+r i) • Vu i =ᵐ[Q]
      Q[firmCashFlowAfterTax τ Bu Xu (i+1) + Vu (i+1) | F i])
    (hstepl : ∀ i < T, (1+r i) • Vl i =ᵐ[Q]
      Q[firmCashFlowAfterTax τ Bl Xl (i+1) + Vl (i+1) | F i])
    (hterminalu : Vu T =ᵐ[Q] 0) (hterminall : Vl T =ᵐ[Q] 0) (ht : t ≤ T) :
    Vl t =ᵐ[Q] Vu t + taxShield Q F τ Bu Bl r t T := by
  have hcond : ∀ᵐ ω ∂Q, ∀ s : ℕ, s ∈ Finset.Ioc t T →
      (Q[firmCashFlowAfterTax τ Bl Xl s | F t]) ω -
        (Q[firmCashFlowAfterTax τ Bu Xu s | F t]) ω =
      (Q[firmIncomeTax τ Bu s - firmIncomeTax τ Bl s | F t]) ω := by
    rw [ae_all_iff]
    intro s
    by_cases hs : s ∈ Finset.Ioc t T
    · have hdiff : firmCashFlowAfterTax τ Bl Xl s - firmCashFlowAfterTax τ Bu Xu s =
          firmIncomeTax τ Bu s - firmIncomeTax τ Bl s := by
        funext ω
        exact firmCashFlowAfterTax_difference hpre s ω
      have hce : Q[firmCashFlowAfterTax τ Bl Xl s - firmCashFlowAfterTax τ Bu Xu s | F t]
          =ᵐ[Q] Q[firmCashFlowAfterTax τ Bl Xl s | F t] -
            Q[firmCashFlowAfterTax τ Bu Xu s | F t] := by
        cases s with
        | zero => exact False.elim (Nat.not_lt_zero t (Finset.mem_Ioc.mp hs).1)
        | succ i => exact condExp_sub (hCl i (Finset.mem_Ioc.mp hs).2)
            (hCu i (Finset.mem_Ioc.mp hs).2) (F t)
      rw [hdiff] at hce
      exact hce.symm.mono fun _ hω _ => hω
    · exact ae_of_all _ fun _ h => (hs h).elim
  have hvalU := valuation_under_risk_neutral_measure hCu hVu hVuknown
    (fun i hi => (hr i hi).ne') hstepu hterminalu ht
  have hvalL := valuation_under_risk_neutral_measure hCl hVl hVlknown
    (fun i hi => (hr i hi).ne') hstepl hterminall ht
  filter_upwards [hvalU, hvalL, hcond] with ω hu hl hc
  change Vl t ω = Vu t ω + taxShield Q F τ Bu Bl r t T ω
  have hdiff : Vl t ω - Vu t ω = taxShield Q F τ Bu Bl r t T ω := by
    rw [hl, hu, ← Finset.sum_sub_distrib]
    unfold taxShield
    apply Finset.sum_congr rfl
    intro s hs
    rw [← sub_div, hc s hs]
  exact (sub_eq_iff_eq_add.mp hdiff).trans (add_comm _ _)

/-- Discounted interest can be written as the current balance plus discounted
balance changes, less the discounted terminal balance. This is a deterministic
summation identity; the balances need not be positive. -/
private theorem discountedInterest_sum_eq {r : ℕ → ℝ} (x : ℕ → ℝ)
    {t T : ℕ} (ht : t ≤ T) (hr : ∀ i < T, 1 + r i ≠ 0) :
    (∑ s ∈ Finset.Ioc t T, r (s-1) * x (s-1) / discountDenom r t s) =
      x t + (∑ s ∈ Finset.Ioc t T, (x s - x (s-1)) / discountDenom r t s) -
        x T / discountDenom r t T := by
  induction T, ht using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hrate := hr n (Nat.lt_succ_self n)
    have hden := discountDenom_ne_zero (t := t) (s := n) hr (Nat.le_succ n)
    rw [Finset.sum_Ioc_succ_top hn, Finset.sum_Ioc_succ_top hn,
      ih (fun i hi => hr i (hi.trans (Nat.lt_succ_self n)))]
    simp only [Nat.add_sub_cancel, discountDenom_succ r hn]
    field_simp [hden, hrate] <;> ring

/-- Fernández's theorem (Fernández 2004, eq. (12); Fernández 2005, eq. (16a)).
Under the valuation identity from `modiglianiMiller_withTaxes` and the
interest-related tax difference from `firmIncomeTax_difference_of_isEMM`, the
tax shield can be written using current debt market value and the discounted
risk-neutral conditional expectations of future changes in
that market value. The debt process is integrable, the current balance is
known, and the terminal balance vanishes. Deterministic risk-free rates may
vary by date. The differences are changes in balances, not additional issues
of debt. No particular financing policy or separate formula for the tax base
is imposed.

References: P. Fernández (2004), *The Value of Tax Shields and the Risk of the
Net Increase of Debt*, IESE Working Paper 544, SSRN 506005; P. Fernández (2005),
*Reply to ‘comment on the value of tax shields is NOT equal to the present
value of tax shields’*, Quarterly Review of Economics and Finance 45, 188–192. -/
theorem fernandezTheorem {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Filtration ℕ m}
    {τ : ℝ → ℝ} {Bu Bl D Vu Vl : Process Ω} {r : ℕ → ℝ} {τ₀ : ℝ} {t T : ℕ}
    (ht : t ≤ T) (hr : ∀ i < T, 0 < 1 + r i)
    (hD : ∀ i ≤ T, Integrable (D i) Q)
    (hknown : Measurable[F t] (D t)) (hterminal : D T =ᵐ[Q] 0)
    (htax : ∀ i < T, ∀ᵐ ω ∂Q, firmIncomeTax τ Bu (i+1) ω -
      firmIncomeTax τ Bl (i+1) ω = τ₀ * (r i * D i ω))
    (hvalue : Vl t =ᵐ[Q] Vu t + taxShield Q F τ Bu Bl r t T) :
    Vl t =ᵐ[Q] fun ω => Vu t ω + τ₀ * D t ω +
      ∑ s ∈ Finset.Ioc t T,
        τ₀ * (Q[D s - D (s-1) | F t]) ω / discountDenom r t s := by
  have hinterest : ∀ᵐ ω ∂Q, ∀ s : ℕ,
      (Q[τ₀ • debtInterest D r (s+1) | F t]) ω =
        r s * (τ₀ * (Q[D s | F t]) ω) := by
    rw [ae_all_iff]
    intro s
    have heq : τ₀ • debtInterest D r (s+1) = (τ₀ * r s) • D s := by
      funext ω
      change τ₀ * (r s * D s ω) = (τ₀ * r s) * D s ω
      ring
    rw [heq]
    filter_upwards [condExp_smul (τ₀ * r s) (D s) (F t)] with ω hω
    change _ = (τ₀ * r s) * (Q[D s | F t]) ω at hω
    rw [hω]
    ring
  have hchange : ∀ᵐ ω ∂Q, ∀ s : ℕ, s ∈ Finset.Ioc t T →
      (Q[D s - D (s-1) | F t]) ω =
        (Q[D s | F t]) ω - (Q[D (s-1) | F t]) ω := by
    rw [ae_all_iff]
    intro s
    by_cases hs : s ∈ Finset.Ioc t T
    · have hle := (Finset.mem_Ioc.mp hs).2
      exact (condExp_sub (hD s hle) (hD (s-1) ((Nat.sub_le s 1).trans hle))
        (F t)).mono fun _ hω _ => hω
    · exact ae_of_all _ fun _ h => (hs h).elim
  have hzero : Q[D T | F t] =ᵐ[Q] 0 := by
    simpa using condExp_congr_ae (m := F t) hterminal
  have hcurrent : Q[D t | F t] = D t :=
    condExp_of_stronglyMeasurable (F.le t) hknown.stronglyMeasurable (hD t ht)
  filter_upwards [hvalue, taxShield_eq_of_taxDifference (F := F) (t := t) htax,
    hinterest, hchange, hzero] with ω hv hshield hi hc hz
  change Vl t ω = Vu t ω + taxShield Q F τ Bu Bl r t T ω at hv
  change taxShield Q F τ Bu Bl r t T ω = (∑ s ∈ Finset.Ioc t T,
    (Q[τ₀ • debtInterest D r s | F t]) ω / discountDenom r t s) at hshield
  change Vl t ω = Vu t ω + τ₀ * D t ω +
    ∑ s ∈ Finset.Ioc t T,
      τ₀ * (Q[D s - D (s-1) | F t]) ω / discountDenom r t s
  rw [hv, hshield]
  let x : ℕ → ℝ := fun s => τ₀ * (Q[D s | F t]) ω
  have hsum : (∑ s ∈ Finset.Ioc t T,
      (Q[τ₀ • debtInterest D r s | F t]) ω / discountDenom r t s) =
      ∑ s ∈ Finset.Ioc t T, r (s-1) * x (s-1) / discountDenom r t s := by
    apply Finset.sum_congr rfl
    intro s hs
    cases s with
    | zero => exact False.elim (Nat.not_lt_zero t (Finset.mem_Ioc.mp hs).1)
    | succ i => simpa [x] using congrArg (fun z : ℝ => z / discountDenom r t (i+1)) (hi i)
  have hdelta : (∑ s ∈ Finset.Ioc t T, (x s - x (s-1)) / discountDenom r t s) =
      ∑ s ∈ Finset.Ioc t T,
        τ₀ * (Q[D s - D (s-1) | F t]) ω / discountDenom r t s := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [hc s hs]
    simp only [x, mul_sub]
  change (Q[D T | F t]) ω = 0 at hz
  have hxt : x t = τ₀ * D t ω := by simp [x, hcurrent]
  have hxT : x T = 0 := by simp [x, hz]
  rw [hsum, discountedInterest_sum_eq x ht (fun i hi => (hr i hi).ne'),
    hdelta, hxt, hxT, zero_div, sub_zero, add_assoc]

/-- Myers's theorem (adjusted present value, deterministic financing policy).
If the debt market values from the valuation date through the last borrowing
date are deterministic under the pricing probability, the tax shield reduces
to the discounted sum of the corresponding deterministic tax benefits. The
tax-difference hypothesis is supplied by `firmIncomeTax_difference_of_isEMM`.
Combining this formula with `modiglianiMiller_withTaxes` yields APV firm
valuation. No assumption that the debt is constant over time is needed.
The identity itself is algebraic; its valuation interpretation uses the
pricing hypotheses of `modiglianiMiller_withTaxes`.

This is the deterministic-debt specialization of the APV approach of S. C. Myers
(1974), *Interactions of Corporate Financing and Investment Decisions—
Implications for Capital Budgeting*, Journal of Finance 29, 1–25,
doi:10.1111/j.1540-6261.1974.tb00021.x. Myers's general APV rule is broader. -/
theorem myersTheorem {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Filtration ℕ m}
    {τ : ℝ → ℝ} {Bu Bl D : Process Ω} {r d : ℕ → ℝ} {τ₀ : ℝ} {t T : ℕ}
    (hD : ∀ i, t ≤ i → i < T → D i =ᵐ[Q] fun _ => d i)
    (htax : ∀ i < T, ∀ᵐ ω ∂Q, firmIncomeTax τ Bu (i+1) ω -
      firmIncomeTax τ Bl (i+1) ω = τ₀ * (r i * D i ω)) :
    taxShield Q F τ Bu Bl r t T =ᵐ[Q] fun _ =>
      ∑ s ∈ Finset.Ioc t T, τ₀ * (r (s-1) * d (s-1)) / discountDenom r t s := by
  have hcond : ∀ᵐ ω ∂Q, ∀ s : ℕ, s ∈ Finset.Ioc t T →
      (Q[τ₀ • debtInterest D r s | F t]) ω = τ₀ * (r (s-1) * d (s-1)) := by
    rw [ae_all_iff]
    intro s
    by_cases hs : s ∈ Finset.Ioc t T
    · have hce : Q[τ₀ • debtInterest D r s | F t] =ᵐ[Q]
          fun _ => τ₀ * (r (s-1) * d (s-1)) := by
        cases s with
        | zero => exact False.elim (Nat.not_lt_zero t (Finset.mem_Ioc.mp hs).1)
        | succ i =>
          have heq : τ₀ • debtInterest D r (i+1) =ᵐ[Q]
              fun _ => τ₀ * (r i * d i) := by
            filter_upwards [hD i (Nat.lt_succ_iff.mp (Finset.mem_Ioc.mp hs).1)
              (Finset.mem_Ioc.mp hs).2] with ω hω
            change τ₀ * (r i * D i ω) = τ₀ * (r i * d i)
            change D i ω = d i at hω
            rw [hω]
          exact (condExp_congr_ae (m := F t) heq).trans
            (condExp_const (F.le t) (τ₀ * (r i * d i))).eventuallyEq
      exact hce.mono fun _ hω _ => hω
    · exact ae_of_all _ fun _ h => (hs h).elim
  filter_upwards [taxShield_eq_of_taxDifference (F := F) (t := t) htax,
    hcond] with ω hshield hc
  change taxShield Q F τ Bu Bl r t T ω =
    ∑ s ∈ Finset.Ioc t T, τ₀ * (r (s-1) * d (s-1)) / discountDenom r t s
  change taxShield Q F τ Bu Bl r t T ω = (∑ s ∈ Finset.Ioc t T,
    (Q[τ₀ • debtInterest D r s | F t]) ω / discountDenom r t s) at hshield
  rw [hshield]
  exact Finset.sum_congr rfl fun s hs => by rw [hc s hs]

end MathFin.DCF
