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

open MathFinLib MathFinLib.DCF MeasureTheory

namespace MathFinLib.Examples.InsolvencyExample

/-- At the payment date a shortfall implies neither form of over-indebtedness. -/
theorem liquidity_gap :
    Illiquid 14 35 55 ∧ ¬ OverIndebtedExAnte 70 14 55 ∧ ¬ OverIndebtedExPost 70 35 := by
  refine ⟨by norm_num [Illiquid], ?_, by norm_num [OverIndebtedExPost]⟩
  intro h
  rcases illiquid_or_overIndebted (d := 41) h with hgap | hequity
  · norm_num [Illiquid] at hgap
  · norm_num [OverIndebtedExPost] at hequity

/-- Suppose the firm enters the next period with the proposed balance of 35.
If discounted conditional cash flows through a cutoff are worth less than 35,
avoiding all subsequent shortfalls through that cutoff requires strictly positive
discounted conditional debt there. This does not assume the initial gap was paid. -/
theorem residual_debt_required {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℕ m} {CF D c : ℕ → Ω → ℝ} {r : ℕ → ℝ} {t T : ℕ} {A : Set Ω}
    (h : DebtPolicy Q F D c r) (he : IsEquivProbMeasure P Q)
    (hA : MeasurableSet[F t] A) (hf : ∀ i, Integrable (CF (i + 1)) Q) (ht : t < T)
    (hl : ∀ s ∈ Finset.Ioc t T, P {ω | ω ∈ A ∧ Shortfall CF D c s ω} = 0)
    (hd : ∀ᵐ ω ∂P, ω ∈ A → D t ω = 35)
    (hc : ∀ᵐ ω ∂P, ω ∈ A →
      (∑ s ∈ Finset.Ioc t T, Q[CF s | F t] ω / discountDenom r t s) < 35) :
    ∀ᵐ ω ∂P, ω ∈ A → 0 < Q[D T | F t] ω / discountDenom r t T := by
  filter_upwards [h.coverage he hA hf ht.le hl, hd, hc] with ω hb hd' hc' ha
  have bound := hb ha
  rw [hd' ha] at bound
  exact pos_of_lt_add_right (lt_of_lt_of_le (hc' ha) bound)

end MathFinLib.Examples.InsolvencyExample
