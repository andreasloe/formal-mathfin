/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.AssetSale
public import MathFinLib.Pricing.DCF.DebtCoverage

/-!
# Two loan sizes in one tax-free binomial business

Initial value 100, gross interest factor 1.1, operating yield 0.2. The up and
down ex-payment values before sale are 110 and 70. This is a node calculation,
not a construction of an infinite probability space.

## Main results

* `liquidity_gap`: the lower node separates the three tests.
* `risk_free_boundary`: full repayment at the risk-free rate is feasible up to 42/55.
* `partial_sale`: the firm sells assets worth 12, not 6.
* `state_price`: pricing the business fixes the risk-neutral up probability.
* `loan_coupon`: pricing the larger loan fixes its coupon at 37/260.
* `liquidation`: upper-state feasibility and lower-state default.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  §2.3.4.2 and Problem 2.12 (rescaled).

## Tags

insolvency, debt, discounted cash flow, MSC 91G20, JEL G33
-/

@[expose] public section

namespace MathFinLib.DCF.InsolvencyExample

open AssetSale

/-- Borrowing 50 leaves positive equity under both conventions. -/
theorem liquidity_gap :
    Illiquid 14 35 55 ∧ ¬ OverIndebtedExAnte 70 14 55 ∧
      ¬ OverIndebtedExPost 70 35 ∧ ¬ Illiquid 22 55 55 := by
  norm_num [Illiquid, OverIndebtedExAnte, OverIndebtedExPost]

/-- At the lower node a positive gap opens above 35 percent. -/
theorem risk_free_boundary (l : ℝ) (hl : l < 1) (hg : 7 / 20 < l) :
    (∃ s ∈ Set.Ioc (0 : ℝ) 70, available 14 70 l s = 110 * l) ↔ l ≤ 42 / 55 := by
  have hx : Illiquid 14 (l * 70) (110 * l) := by unfold Illiquid; linarith
  rw [feasible_iff hl hx]
  unfold OverIndebtedExAnte
  constructor <;> intro h <;> linarith

/-- The fair sale reduces borrowing by half the proceeds and preserves equity. -/
theorem partial_sale (s : ℝ) :
    (available 14 70 (1 / 2) s = 55 ↔ s = 12) ∧
      (70 - 12 : ℝ) / 2 = 29 ∧ (70 - 12 : ℝ) - 29 = 70 + 14 - 55 := by
  rw [sale_iff (by norm_num : (1 : ℝ) / 2 < 1)]
  norm_num

/-- Business payoffs include both operating cash and the pre - sale value. -/
theorem state_price (q : ℝ) :
    (110 = q * (22 + 110) + (1 - q) * (14 + 70)) ↔ q = 13 / 24 := by
  constructor <;> intro h <;> linarith

/-- The loan is issued at par. The coupon is strictly above the risk - free rate. -/
theorem loan_coupon {q c : ℝ} (hb : 110 = q * (22 + 110) + (1 - q) * (14 + 70))
    (hp : (1 + 1 / 10) * 80 = q * ((1 + c) * 80) + (1 - q) * 84) :
    c = 37 / 260 ∧ 1 / 10 < c := by
  rw [(state_price q).mp hb] at hp
  obtain ⟨he, ht⟩ := risky_coupon (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp
  exact ⟨by norm_num at he; exact he, ht⟩

/-- In the upper state the promised payment can be made. In the lower state
full liquidation leaves a loss. The firm issues no new debt after liquidation. -/
theorem liquidation :
    let due : ℝ := (1 + 37 / 260) * 80
    ¬ Illiquid 22 88 due ∧ OverIndebtedExAnte 70 14 due ∧
      available 14 70 (4 / 5) 70 = 84 ∧ (84 : ℝ) < due ∧
      ¬ OverIndebtedExPost 0 0 := by
  norm_num [Illiquid, OverIndebtedExAnte, OverIndebtedExPost, available]

end MathFinLib.DCF.InsolvencyExample
