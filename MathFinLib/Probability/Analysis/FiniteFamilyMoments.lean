/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Init
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Probability.Moments.Covariance

/-!
# Moments of finite families of random variables

For a finite family of real random variables, linear combinations commute with expectation and
scalar multiplication. Its covariance matrix is symmetric, and covariance does not depend on
the choice of almost-sure representatives. These facts are independent of any pricing model;
the pricing-factor and equilibrium modules use them as mathematical tools.

## Main results

* `integral_portfolio_eq`: expectation of a finite linear combination.
* `isSymm_covariance`: symmetry of the covariance matrix.
* `sum_smul_smul`: scaling the coefficients of a linear combination.
* `covariance_congr_ae`: invariance of covariance under almost-sure equality.

## Tags

expectation, covariance, finite linear combinations, MSC 60E15, MSC 62H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Matrix

variable {ι : Type*} [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The expectation of a finite linear combination is the weighted sum of the expectations. -/
lemma integral_portfolio_eq {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) (w : ι → ℝ) :
    ∫ ω, (∑ i, w i • X i) ω ∂P = ∑ i, w i * ∫ ω, X i ω ∂P := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun i _ => ((hX i).integrable one_le_two).const_mul (w i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

omit [Fintype ι] [IsProbabilityMeasure P] in
/-- The covariance matrix of a family of random variables is symmetric. -/
lemma isSymm_covariance (X : ι → Ω → ℝ) :
    (Matrix.of fun i j ↦ cov[X i, X j; P]).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [Matrix.of_apply]
    exact covariance_comm _ _

omit [IsProbabilityMeasure P] in
/-- Scaling the coefficients scales the linear combination. -/
theorem sum_smul_smul {X : ι → Ω → ℝ} (c : ℝ) (w : ι → ℝ) :
    (∑ j, (c • w) j • X j) = c • ∑ j, w j • X j := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul]

omit [Fintype ι] [IsProbabilityMeasure P] in
/-- Covariance depends only on the almost-sure equivalence classes of both random variables. -/
theorem covariance_congr_ae {U V U' V' : Ω → ℝ}
    (hU : U =ᵐ[P] U') (hV : V =ᵐ[P] V') : cov[U, V; P] = cov[U', V'; P] := by
  unfold covariance
  rw [integral_congr_ae hU, integral_congr_ae hV]
  apply integral_congr_ae
  filter_upwards [hU, hV] with ω hu hv
  rw [hu, hv]

end MathFinLib
