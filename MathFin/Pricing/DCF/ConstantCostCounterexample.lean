/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFin.Pricing.DCF.Transversality
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

/-!
# Constant-cost counterexample to subjective transversality

Set the risk-free rate to zero and initial value to one. In period n, independently
of history, the three outcomes A, B, D have probabilities (p, p², 1-p-p²) under P
and (p², p, 1-p-p²) under Q. Here p = 2 a/(15+a), a = (1/2)^n.
The relative next value is u on A and d otherwise, and the relative cash flow
is 1/(2p) on B and zero otherwise.

Both laws concentrate on the countable set of paths with finitely many A or B
outcomes: the exceptional probabilities are summable. Every such path has positive
mass under both laws (the infinite product of the common D probabilities is positive).
Consequently the laws are equivalent on the entire product sigma algebra.

The conditional moments are obtained by multiplying the certified relative moments
below by the current value. Independence and the tower property give the residual
recursions. The Q residual tends to zero at every valuation date; the P residual
at date zero tends to 15/16, although the gross cost of capital is exactly 2.

This module certifies the transition arithmetic and the scalar residual and partial
sum calculations. The construction of the two infinite product measures and the
identification of their conditional expectations are supplied above as mathematical
arguments, not as Lean theorems yet.
-/

@[expose] public section

open Filter
open scoped Topology

namespace MathFin.DCF.ConstantCostCounterexample

noncomputable def p (n : ℕ) : ℝ := 2 * (1/2 : ℝ)^n / (15 + (1/2 : ℝ)^n)
noncomputable def x (z : ℝ) : ℝ := (3-z)/(2*(1-z))
noncomputable def d (z : ℝ) : ℝ := 1/2-z*x z
noncomputable def u (z : ℝ) : ℝ := d z+x z/z
noncomputable def c (z : ℝ) : ℝ := 1/(2*z)

/-- The two subjective and the two pricing-measure relative moments. -/
theorem transition_moments (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1/8) :
    z * u z + (1-z)*d z = 2-z/2 ∧
    z^2 * c z = z/2 ∧
    z^2 * u z + (1-z^2)*d z = 1/2 ∧
    z * c z = 1/2 := by
  have hn : 1-z ≠ 0 := by linarith
  have hz0 : z ≠ 0 := ne_of_gt hz
  constructor
  · unfold u d x
    field_simp [hz0, hn] <;> ring
  constructor
  · unfold c
    field_simp [hz0] <;> ring
  constructor
  · unfold u d x
    field_simp [hz0, hn] <;> ring
  · unfold c
    field_simp [hz0] <;> ring

/-- All three state probabilities and both value multipliers are positive. -/
theorem transition_positive (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1/8) :
    0 < 1-z-z^2 ∧ 0 < d z ∧ 0 < u z ∧ 0 < c z := by
  have hn : 0 < 1-z := by linarith
  have hzsq : z^2 ≤ z := by nlinarith [mul_nonneg hz.le hn.le]
  have hx : 0 < x z := by
    unfold x
    exact div_pos (by linarith) (by positivity)
  have hd : 0 < d z := by
    unfold d x
    rw [sub_pos]
    rw [mul_div_assoc, lt_div_iff₀ (by positivity : 0 < 2*(1-z))]
    nlinarith [sq_nonneg z]
  exact ⟨by linarith, hd, by unfold u; positivity, by unfold c; positivity⟩

noncomputable def residualP (n : ℕ) : ℝ := (15+(1/2 : ℝ)^n)/16
noncomputable def residualQ (n : ℕ) : ℝ := (1/2 : ℝ)^n
noncomputable def partialP (n : ℕ) : ℝ := 1-residualP n
noncomputable def partialQ (n : ℕ) : ℝ := 1-residualQ n

theorem p_bounds (n : ℕ) : 0 < p n ∧ p n ≤ 1/8 := by
  have ha : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor
  · unfold p; positivity
  · unfold p
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem residualP_zero : residualP 0 = 1 := by norm_num [residualP]
theorem residualQ_zero : residualQ 0 = 1 := by norm_num [residualQ]

/-- The factor 1-p/4 is the subjective value growth divided by gross cost 2. -/
theorem residualP_step (n : ℕ) :
    residualP (n+1) = residualP n * (1-p n/4) := by
  unfold residualP p
  rw [pow_succ]
  have h : (15 : ℝ)+(1/2 : ℝ)^n ≠ 0 := by positivity
  field_simp [h] <;> ring

theorem residualQ_step (n : ℕ) :
    residualQ (n+1) = residualQ n * (1/2) := by
  simp [residualQ, pow_succ]

/-- Chronological subjective cash-flow sums have the correct discounted increments. -/
theorem partialP_step (n : ℕ) :
    partialP (n+1) = partialP n + residualP n * (p n/4) := by
  unfold partialP
  rw [residualP_step]
  ring

theorem partialQ_step (n : ℕ) :
    partialQ (n+1) = partialQ n + residualQ n / 2 := by
  unfold partialQ
  rw [residualQ_step]
  ring

theorem residualQ_limit : Tendsto residualQ atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem residualP_limit : Tendsto residualP atTop (𝓝 (15/16)) := by
  have h : Tendsto (fun n => (15 + residualQ n)/16) atTop (𝓝 ((15 + 0)/16)) :=
    (tendsto_const_nhds.add residualQ_limit).div_const (16 : ℝ)
  convert h using 1 <;> norm_num [residualP, residualQ]

theorem partialP_limit : Tendsto partialP atTop (𝓝 (1/16)) := by
  have h : Tendsto (fun n => (1 : ℝ)-residualP n) atTop (𝓝 (1-15/16)) :=
    tendsto_const_nhds.sub residualP_limit
  convert h using 1 <;> norm_num [partialP]

theorem partialQ_limit : Tendsto partialQ atTop (𝓝 1) := by
  simpa [partialQ] using (tendsto_const_nhds.sub residualQ_limit :
    Tendsto (fun n => (1 : ℝ)-residualQ n) atTop (𝓝 (1-0)))

end MathFin.DCF.ConstantCostCounterexample
