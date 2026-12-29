/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.Insolvency
public import MathFinLib.Pricing.DCF.BoundedPriceDividend

/-!
# Proportional asset sales and risky debt

At a payment date, w denotes the ex-payment value before sale. A sale for s leaves
w − s invested. Borrowing is based on this remaining value. The proportional price
and arbitrary divisibility are assumptions of this example.

## Main definitions

* `available`: cash, proceeds and borrowing after a sale.
* `totalCash`: operating cash plus the proceeds, measured before debt service.

## Main results

* `sale_iff` and `feasible_iff`: the unique proceeds and the full-recovery boundary.
* `risky_coupon`: a strict premium under two-state par pricing with a recovery shortfall.
* `valuation_after_sale`: repeated fair sales preserve the one-period pricing equation
  and a positive operating yield gives conditional transversality and valuation.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  §2.3.

## Tags

insolvency, debt, discounted cash flow, MSC 91G20, JEL G33
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathFinLib.DCF

namespace AssetSale

/-- Cash available to creditors when the firm sells assets worth s. -/
def available (x w l s : ℝ) : ℝ := x + s + l * (w - s)

/-- Each unit sold reduces planned borrowing by l. -/
theorem sale_iff {x w l s b : ℝ} (hl : l < 1) :
    available x w l s = b ↔ s = (b - x - l * w) / (1 - l) := by
  rw [eq_div_iff (sub_pos.mpr hl).ne']
  unfold available
  constructor <;> intro h <;> linarith

/-- A liquidity gap can be closed at a proportional price exactly when pre - payment
equity is nonnegative. At equality the entire business must be sold. -/
theorem feasible_iff {x w l b : ℝ} (hl : l < 1) (hx : Illiquid x (l * w) b) :
    (∃ s ∈ Set.Ioc 0 w, available x w l s = b) ↔ ¬ OverIndebtedExAnte w x b := by
  unfold Illiquid at hx
  unfold OverIndebtedExAnte
  have hp := sub_pos.mpr hl
  simp only [sale_iff hl, exists_eq_right, Set.mem_Ioc, not_lt, div_le_iff₀ hp]
  exact ⟨fun h => by linarith [h.2], fun h =>
    ⟨div_pos (by linarith) hp, by linarith⟩⟩

/-- Conditional on the origination node, q is the risk - neutral probability of full
payment. The lower state pays recovery R. A positive loan has a unique fair coupon. -/
theorem risky_coupon {q r c D R : ℝ} (hq : 0 < q) (hu : q < 1) (hd : 0 < D)
    (hloss : R < (1 + r) * D)
    (hpar : (1 + r) * D = q * ((1 + c) * D) + (1 - q) * R) :
    c = r + (1 - q) * ((1 + r) * D - R) / (q * D) ∧ r < c := by
  have h : c - r = (1 - q) * ((1 + r) * D - R) / (q * D) := by
    rw [eq_div_iff (mul_pos hq hd).ne']
    linarith
  have hpos := div_pos (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hloss)) (mul_pos hq hd)
  exact ⟨by linarith, by linarith⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω}
  [IsProbabilityMeasure Q] {F : Filtration ℕ m}

/-- Operating cash flow plus the difference between pre - sale and retained value. -/
noncomputable def totalCash (CF W V : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  CF i ω + (W i ω - V i ω)

/-- The price equation uses the pre - sale payoff. The DCF sum uses operating cash
plus proceeds and leaves only the retained business as the continuation value. -/
theorem valuation_after_sale {CF W V : ℕ → Ω → ℝ} {k : ℝ} {r : ℕ → ℝ} {t : ℕ}
    (hk : 0 < k) (hr : ∀ i, 0 < 1 + r i)
    (hv : ∀ i, Integrable (V i) Q) (hw : ∀ i, Integrable (W (i + 1)) Q)
    (hm : Measurable[F t] (V t)) (hn : ∀ i, 0 ≤ᵐ[Q] V i)
    (hs : ∀ i, V (i + 1) ≤ᵐ[Q] W (i + 1))
    (hy : ∀ i, CF (i + 1) =ᵐ[Q] k • W (i + 1))
    (hp : ∀ i, (1 + r i) • V i =ᵐ[Q] Q[CF (i + 1) + W (i + 1) | F i]) :
    (∀ᵐ ω ∂Q, Tendsto (fun n =>
      Q[V (t + n) | F t] ω / discountDenom r t (t + n)) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂Q, Tendsto (fun n => ∑ s ∈ Finset.Ioc t (t + n),
      Q[totalCash CF W V s | F t] ω / discountDenom r t s) atTop (𝓝 (V t ω))) := by
  have hi (i : ℕ) : Integrable (totalCash CF W V (i + 1)) Q :=
    (((hw i).const_mul k).congr (hy i).symm).add ((hw i).sub (hv (i + 1)))
  have hb (i : ℕ) : V (i + 1) ≤ᵐ[Q] (1 / k) • totalCash CF W V (i + 1) := by
    filter_upwards [hs i, hy i] with ω hle he
    change CF (i + 1) ω = k * W (i + 1) ω at he
    change V (i + 1) ω ≤ 1 / k * (CF (i + 1) ω + (W (i + 1) ω - V (i + 1) ω))
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hk, he]
    nlinarith
  have hstep (i : ℕ) : (1 + r i) • V i =ᵐ[Q]
      Q[totalCash CF W V (i + 1) + V (i + 1) | F i] := by
    apply (hp i).trans
    apply condExp_congr_ae
    filter_upwards with ω
    simp [totalCash, add_assoc]
  have ha := div_pos one_pos hk
  exact ⟨BoundedRatio.transversality ha hi hv hm hn hb hr hstep,
    BoundedRatio.valuation ha hi hv hm hn hb hr hstep⟩

end AssetSale

end MathFinLib.DCF
