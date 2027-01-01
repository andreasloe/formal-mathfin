/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.GordonGrowth
public import MathFinLib.Pricing.DCF.FirmIncomeTax

/-!
# Insolvency triggers at a payment date

The old balance and coupon are fixed at origination. The refinancing decision and
cash flow are observed one period later. First the cash flow is realised, then the
ex-payment business can be traded. The ex ante test includes the current cash
flow and the old obligation. The ex post test compares the remaining business
with the proposed new balance. All three tests precede any intervention.
A shortfall under the proposed refinancing policy determines neither the amount
lenders receive nor whether legal proceedings begin.

## Main definitions

* `Illiquid`: cash and refinancing fall short of contractual service.
* `OverIndebtedExAnte`: assets including cash do not cover the old loan.
* `OverIndebtedExPost`: the remaining business does not cover the new balance.

## Main results

* `measurableSet_illiquid`: adapted cash flows, balances and rates give an observable shortfall.
* `coupon_eq_riskFree_of_full_payment`: conditional par pricing fixes the default-free rate.
* `unlevered_triggers`: Gordon–Shapiro makes all three tests equivalent for signed cash flows.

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

/-- Cash and proposed borrowing fall short of the contractual amount due. -/
def Illiquid (cash newDebt due : ℝ) : Prop := cash + newDebt < due

/-- Immediately before payment the current cash flow still belongs to the firm. -/
def OverIndebtedExAnte (value cash due : ℝ) : Prop := value + cash < due

/-- The ex-payment value falls short of the proposed new loan. -/
def OverIndebtedExPost (value newDebt : ℝ) : Prop := value < newDebt

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {F : Filtration ℕ m} {CF V D c : ℕ → Ω → ℝ} {t : ℕ}

/-- The coupon may vary across nodes but is known one period before maturity. -/
theorem measurableSet_illiquid (hf : Adapted F CF) (hd : Adapted F D) (hc : Adapted F c)
    (t : ℕ) : MeasurableSet[F (t + 1)]
      {ω | Illiquid (CF (t + 1) ω) (D (t + 1) ω) ((1 + c t ω) * D t ω)} := by
  have hm := F.mono (Nat.le_succ t)
  exact measurableSet_lt ((hf _).add (hd _))
    (((measurable_const.add (hc t)).mul (hd t)).mono hm le_rfl)

/-- A positive loan priced at par under Q has the risk-free coupon on full repayment.
The pricing equation concerns actual receipts, which may depend on the next state. -/
theorem coupon_eq_riskFree_of_full_payment [IsProbabilityMeasure Q]
    {r : ℝ} {receipt : Ω → ℝ} (hd : Adapted F D) (hc : Adapted F c)
    (hpos : ∀ᵐ ω ∂Q, 0 < D t ω) (hi : Integrable receipt Q)
    (hpar : (1 + r) • D t =ᵐ[Q] Q[receipt | F t])
    (hfull : receipt =ᵐ[Q] fun ω => (1 + c t ω) * D t ω) :
    c t =ᵐ[Q] fun _ => r := by
  have hm : Measurable[F t] (fun ω => (1 + c t ω) * D t ω) :=
    (measurable_const.add (hc t)).mul (hd t)
  have he := knownPayment_eq_of_par (F := F) (t := t) hi hm hpar hfull
  filter_upwards [he, hpos] with ω hw hp
  change (1 + r) * D t ω = (1 + c t ω) * D t ω at hw
  exact add_left_cancel (mul_right_cancel₀ hp.ne' hw.symm)

/-- With no debt at either date and strictly positive gross growth, all three triggers
are equivalent to a negative current cash flow. No sign hypothesis on cash is used. -/
theorem unlevered_triggers [IsProbabilityMeasure P] {g k : ℝ}
    (hi : ∀ i, Integrable (CF i) P) (hv : ∀ i, Integrable (V i) P)
    (hf : Measurable[F t] (CF t)) (hm : Measurable[F t] (V t))
    (hg : ∀ i, P[CF (i + 1) | F i] =ᵐ[P] (1 + g) • CF i)
    (hpos : 0 < 1 + g) (hlt : g < k)
    (hs : ∀ i, (1 + k) • V i =ᵐ[P] P[CF (i + 1) + V (i + 1) | F i])
    (htv : ∀ᵐ ω ∂P, Tendsto (fun n =>
      (P[V (t + n) | F t]) ω / (1 + k) ^ n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, (Illiquid (CF t ω) 0 0 ↔ CF t ω < 0) ∧
      (OverIndebtedExAnte (V t ω) (CF t ω) 0 ↔ CF t ω < 0) ∧
      (OverIndebtedExPost (V t ω) 0 ↔ CF t ω < 0) := by
  have h := (gordon_growth_iff_transversality hi hv hf hm hg hpos.le
    (by linarith : 0 < 1 + k) hlt hs).mpr htv
  filter_upwards [h] with ω hw
  have hp := div_pos hpos (sub_pos.mpr hlt)
  change V t ω = (1 + g) / (k - g) * CF t ω at hw
  unfold Illiquid OverIndebtedExAnte OverIndebtedExPost
  have neg {x : ℝ} (hx : 0 < x) : x * CF t ω < 0 ↔ CF t ω < 0 := by
    simpa only [mul_zero] using
      (show x * CF t ω < x * 0 ↔ CF t ω < 0 from mul_lt_mul_iff_right₀ hx)
  rw [hw, add_zero, ← add_one_mul]
  exact ⟨Iff.rfl, neg (add_pos hp one_pos), neg hp⟩

end MathFinLib.DCF
