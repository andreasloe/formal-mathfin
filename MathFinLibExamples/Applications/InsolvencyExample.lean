/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib

/-!
# A refinancing shortfall at 50% leverage

A firm initially worth 100 borrows 50 at 10%. In the down state it receives
14 in cash and the remaining business is worth 70. Maintaining a debt ratio
of one half allows the firm to borrow 35. It therefore lacks 6 of the 55 due,
although equity is positive under both timing conventions. To check the
ex ante test, consider borrowing 41 instead. This would cover the payment
exactly and leave positive equity, but would exceed the target debt ratio.

This comparison concerns the proposed policy at one date. It leaves the
lenders' actual receipts and any subsequent proceedings unspecified.
-/

@[expose] public section

open MathFinLib.DCF

namespace MathFinLib.Examples.InsolvencyExample

/-- At the payment date a shortfall implies neither form of over-indebtedness. -/
theorem liquidity_gap :
    Illiquid 14 35 55 ∧ ¬ OverIndebtedExAnte 70 14 55 ∧ ¬ OverIndebtedExPost 70 35 := by
  refine ⟨by norm_num [Illiquid], ?_, by norm_num [OverIndebtedExPost]⟩
  intro h
  rcases illiquid_or_overIndebted (d := 41) h with hgap | hequity
  · norm_num [Illiquid] at hgap
  · norm_num [OverIndebtedExPost] at hequity

end MathFinLib.Examples.InsolvencyExample
