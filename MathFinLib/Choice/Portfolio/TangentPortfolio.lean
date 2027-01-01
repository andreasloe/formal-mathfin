/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring.RingNF

/-!
# Tangent portfolio (two-asset closed form, FOC)

With two risky assets having excess returns `r₁, r₂`, volatilities `σ₁, σ₂`,
and correlation `ρ`, the *tangent portfolio* (the Sharpe-ratio-maximizing
portfolio under the budget constraint `w₁ + w₂ = 1`) has closed-form weight

  `w₁^T = (σ₂² r₁ − ρ σ₁ σ₂ r₂) / D`,
  `D = σ₂² r₁ + σ₁² r₂ − ρ σ₁ σ₂ (r₁ + r₂)`.

The first-order condition for Sharpe maximization is

  `r₂ · (Σ·w)₁ = r₁ · (Σ·w)₂`,

i.e. the marginal variance contributions are proportional to the marginal
excess returns. We verify the closed-form `w^T` satisfies this FOC by direct
algebra.

## Main definitions

* `tangentWeightTwo`: the closed-form two-asset tangent weight
  `(σ₂² r₁ − ρσ₁σ₂ r₂) / (σ₂² r₁ + σ₁² r₂ − ρσ₁σ₂ (r₁ + r₂))` on asset 1.
* `IsTangentPortfolioN`: the `n`-asset cross-product first-order condition, in which the
  marginal-variance vector `Σw` is parallel to the excess-return vector.

## Main results

* `tangentTwo_satisfies_FOC`: the FOC identity at the tangent weight.

## References

* [H. Markowitz, *Portfolio selection*][Markowitz1952]
* [Sharpe, *Capital asset prices*][Sharpe1964]

## Tags

tangent portfolio, maximum Sharpe ratio, two-asset portfolio, first-order condition,
optimal risky portfolio, MSC 91G10, JEL G11
-/

@[expose] public section

namespace MathFinLib

open Matrix

/-- Two-asset tangent portfolio weight on asset 1.

`w₁^T = (σ₂² r₁ − ρ σ₁ σ₂ r₂) / (σ₂² r₁ + σ₁² r₂ − ρ σ₁ σ₂ (r₁ + r₂))`. -/
noncomputable def tangentWeightTwo (r₁ r₂ σ₁ σ₂ ρ : ℝ) : ℝ :=
  (σ₂^2 * r₁ - ρ * σ₁ * σ₂ * r₂) /
    (σ₂^2 * r₁ + σ₁^2 * r₂ - ρ * σ₁ * σ₂ * (r₁ + r₂))

/-- **Tangent portfolio FOC**: at the closed-form weight `w = w₁^T`,
`D · [r₂ · (w σ₁² + (1 − w) ρ σ₁ σ₂)] = D · [r₁ · (w ρ σ₁ σ₂ + (1 − w) σ₂²)]`
i.e. multiplying both sides by `D` we get a polynomial identity. Stated as
the cross-product form `r₂ · D · ((Σw)_1) = r₁ · D · ((Σw)_2)` to avoid the
division. -/
theorem tangentTwo_satisfies_FOC (r₁ r₂ σ₁ σ₂ ρ : ℝ) :
    -- `D` is the common denominator `σ₂² r₁ + σ₁² r₂ − ρ σ₁ σ₂ (r₁ + r₂)` —
    -- not referenced in the statement itself (the FOC is stated in
    -- multiplied-out cross-product form, so the division by `D` cancels).
    let w_num := σ₂^2 * r₁ - ρ * σ₁ * σ₂ * r₂  -- D · w
    let one_sub_w_num := σ₁^2 * r₂ - ρ * σ₁ * σ₂ * r₁  -- D · (1 - w)
    r₂ * (w_num * σ₁^2 + one_sub_w_num * ρ * σ₁ * σ₂) =
      r₁ * (w_num * ρ * σ₁ * σ₂ + one_sub_w_num * σ₂^2) := by
  ring

/-! ## N-asset extension

For `N` risky assets, the tangent portfolio satisfies the cross-product FOC
`μ_excess(j) · (Σw)_i = μ_excess(i) · (Σw)_j` for all `i, j`. The two-asset
case above is the `i = 1, j = 2` instance written out. -/

/-- **N-asset tangent portfolio cross-product FOC**: the marginal-variance
vector `Σw`, with entries `(Σw)_i = ∑_k Σ_{i,k} w_k`, is parallel to the excess-return vector
`μ_excess`. -/
def IsTangentPortfolioN {ι : Type*} [Fintype ι] (μ_excess : ι → ℝ) (Sg : Matrix ι ι ℝ)
    (w : ι → ℝ) : Prop :=
  ∀ i j, μ_excess j * (Sg *ᵥ w) i = μ_excess i * (Sg *ᵥ w) j

/-- **Sufficient condition for tangency**: if `Σw = λ · μ_excess` for some
scalar `λ`, then `w` is a tangent portfolio. Captures the matrix-inverse
characterisation `w ∝ Σ⁻¹ · μ_excess` without requiring a matrix inverse. -/
theorem isTangent_of_proportional {ι : Type*} [Fintype ι] (μ_excess : ι → ℝ)
    (Sg : Matrix ι ι ℝ) (w : ι → ℝ) (lam : ℝ) (h : ∀ i, (Sg *ᵥ w) i = lam * μ_excess i) :
    IsTangentPortfolioN μ_excess Sg w := by
  intro i j
  rw [h i, h j]
  ring

/-- **The two-asset FOC is the `N = 2` instance of `IsTangentPortfolioN`** — the
coherence the module docstring asserts, now proved rather than narrated. Feeding
the excess returns `![r₁, r₂]`, the covariance kernel `!![σ₁², ρσ₁σ₂; ρσ₁σ₂, σ₂²]`,
and the (denominator-scaled, since the predicate is homogeneous in `w`) tangent
weights `![Dw, D(1−w)]` into the general cross-product FOC recovers exactly
`tangentTwo_satisfies_FOC`. So the bespoke two-asset result is not a parallel
tower: it is `IsTangentPortfolioN` written out. -/
theorem tangentTwo_isTangentPortfolioN (r₁ r₂ σ₁ σ₂ ρ : ℝ) :
    IsTangentPortfolioN ![r₁, r₂] !![σ₁ ^ 2, ρ * σ₁ * σ₂; ρ * σ₁ * σ₂, σ₂ ^ 2]
      ![σ₂ ^ 2 * r₁ - ρ * σ₁ * σ₂ * r₂, σ₁ ^ 2 * r₂ - ρ * σ₁ * σ₂ * r₁] := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring

/-- **A tangent portfolio is a scaled solution of `Σ b = μ`.** If `w` satisfies the cross-product
condition and has nonzero variance `w ⬝ᵥ Σ w`, then the rescaled position
`((w ⬝ᵥ μ) / (w ⬝ᵥ Σ w)) • w` solves `Σ b = μ_excess`. The scale is the market premium over the
market variance; the normalised weights of `w` and the position `b` differ by this factor. -/
theorem mulVec_smul_eq_of_isTangentPortfolioN {ι : Type*} [Fintype ι] {μ_excess : ι → ℝ}
    {Sg : Matrix ι ι ℝ} {w : ι → ℝ} (h : IsTangentPortfolioN μ_excess Sg w)
    (hV : w ⬝ᵥ (Sg *ᵥ w) ≠ 0) :
    Sg *ᵥ (((w ⬝ᵥ μ_excess) / (w ⬝ᵥ (Sg *ᵥ w))) • w) = μ_excess := by
  funext i
  have hs : ∑ j, w j * (μ_excess j * (Sg *ᵥ w) i) = ∑ j, w j * (μ_excess i * (Sg *ᵥ w) j) :=
    Finset.sum_congr rfl fun j _ => by rw [h i j]
  have hL : ∑ j, w j * (μ_excess j * (Sg *ᵥ w) i) = (w ⬝ᵥ μ_excess) * (Sg *ᵥ w) i := by
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hR : ∑ j, w j * (μ_excess i * (Sg *ᵥ w) j) = μ_excess i * (w ⬝ᵥ (Sg *ᵥ w)) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hL, hR] at hs
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  field_simp
  linarith

/-- A solution `b` of `Σ b = μ_excess` is a tangent portfolio: `Σ b` is the proportional
vector with factor one. -/
theorem isTangentPortfolioN_of_mulVec_eq {ι : Type*} [Fintype ι] {μ_excess : ι → ℝ}
    {Sg : Matrix ι ι ℝ} {b : ι → ℝ} (h : Sg *ᵥ b = μ_excess) :
    IsTangentPortfolioN μ_excess Sg b :=
  isTangent_of_proportional μ_excess Sg b 1 fun i => by rw [h, one_mul]

end MathFinLib
