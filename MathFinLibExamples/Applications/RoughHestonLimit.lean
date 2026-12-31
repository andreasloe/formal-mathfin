/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Does a rough Heston pricer return the Heston price when the roughness is switched off?

A desk replaces its Heston model by a rough one. The variance now solves a Volterra equation with
the fractional kernel `K(t) = t ^ (H - 1/2) / Γ(H + 1/2)`, where `0 < H < 1/2`, while the log-price
keeps its equation. Before the new code is used, it is run with `H = 1/2` and its prices are
compared with those of the old Heston code. Must the two agree, or does the Volterra equation have
solutions that the Heston equation does not have?

They must agree (`same_price`), for every contract that pays at fixed dates and reads the asset
only. With `H = 1/2` the kernel is `1`, a solution of the Volterra equation is a solution of the
Heston equation (`isRoughState_one_half_iff`), and that equation has uniqueness in law. So a
difference between the two codes on this test comes from a code, by a mistake or by its numerical
error, and not from the model.

The parameters are those of `HestonTwoDesks`: reversion at speed `2` to the variance `0.04`,
volatility of variance `0.5`, correlation `-0.7`, a rate of 3% and no dividends, the asset at 100
with the variance `0.09`.

For every `H > 0`, and so for the rough model, the kernels are square integrable and the
coefficients of the Volterra equation are path-integrable (`pathIntegrableCoeff_rough`): every
continuous adapted process has admissible integrands, and only the equation has to be checked.

## Scope

Nothing is said about the model with `H < 1/2`: neither that a solution exists nor that it is
unique. Each desk takes the expectation under the measure for which its state solves the equation;
that the discounted asset is a martingale under it is not proved here. A payoff without a finite
mean has the value `0` on both desks.

## What the library supplies

* `MathFinLib.FilteredIto.IsVolterraSolution`: the notion of a solution of a Volterra equation, with
  coefficients that may have another kernel for each component.
* `MathFinLib.FilteredIto.PathIntegrableCoeff.of_kernels`: square-integrable kernels, one for each
  component, give path-integrable coefficients.
* `MathFinLib.FilteredIto.isVolterraSolution_const_iff`: without the first time in the coefficients
  its solutions are those of the stochastic differential equation.
* `MathFinLib.Heston.price_eq_of_solvesSDE`: a contract that pays at fixed dates has one price in two
  markets whose assets follow the Heston equation with the same parameters and the same start.

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]
* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Section 7
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.RoughHestonLimit

open MeasureTheory ProbabilityTheory MathFinLib.Contracts MathFinLib.Heston
open MathFinLib.FilteredIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal

/-- The parameters of the test. -/
def params : Parameters where
  kappa := 2
  theta := 0.04
  xi := 0.5
  rho := -0.7
  r := 0.03
  q := 0

section Kernel

variable {H : ℝ}

/-- **The rough coefficients are admissible** for `H > 0`: for each `t ≤ T` the coefficients of the
Volterra equation read at `t` are path-integrable on `[0, t]`. -/
theorem pathIntegrableCoeff_rough (hH : 0 < H) {t T : ℝ≥0} (ht : t ≤ T) :
    PathIntegrableCoeff (fun s x i ↦ roughHestonKernel H (t - s) i * hestonDrift params x i)
      (fun s x i j ↦ roughHestonKernel H (t - s) i * hestonDiffusion params x i j) t := by
  have hbd (R : ℝ≥0) : ∃ C : ℝ, ∀ t ≤ T, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ R →
      ‖hestonDrift params x‖ ≤ C ∧ ‖hestonDiffusion params x‖ ≤ C := by
    obtain ⟨C₁, h1⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) R).exists_bound_of_continuousOn
      (continuous_hestonDrift params).continuousOn
    obtain ⟨C₂, h2⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) R).exists_bound_of_continuousOn
      (continuous_hestonDiffusion params).continuousOn
    refine ⟨max C₁ C₂, fun _ _ x hx ↦ ?_⟩
    have hx' : x ∈ Metric.closedBall (0 : Fin 2 → ℝ) R := mem_closedBall_zero_iff.2 hx
    exact ⟨(h1 x hx').trans (le_max_left _ _), (h2 x hx').trans (le_max_right _ _)⟩
  exact .of_kernels (b := fun _ ↦ hestonDrift params) (σ := fun _ ↦ hestonDiffusion params)
    (measurable_roughHestonKernel H) (roughHestonKernel_integrableOn_sq hH T)
    ((continuous_hestonDrift params).measurable.comp measurable_snd)
    ((continuous_hestonDiffusion params).measurable.comp measurable_snd) hbd ht

/-- The variance response to a signed impulse `v` is `v * K_H`. At any positive observation
date, convolution with the complementary kernel recovers `v`, even though the response
itself changes with the observation date. No stochastic variance process is assumed. -/
theorem variance_impulse_size_from_deconvolution (hH : 0 < H) (hH₂ : H < 1 / 2)
    {t : ℝ≥0} (ht : 0 < t) (v : ℝ) :
    (∫ s in Set.Ioc 0 t, fractionalKernel (1 / 2 - H) (t - s) *
      (v * roughVarianceKernel H s) ∂timeMeasure) = v := by
  calc
    _ = v * ∫ s in Set.Ioc 0 t, fractionalKernel (1 / 2 - H) (t - s) *
        roughVarianceKernel H s ∂timeMeasure := by
      simp only [← integral_const_mul, mul_left_comm]
    _ = v := by rw [(roughVarianceKernel_resolvent hH hH₂ ht).2, mul_one]

end Kernel

section Limit

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 2 → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ Q}
  {Z : Ω → C(ℝ≥0, Fin 2 → ℝ)}

/-- **With `H = 1/2` the rough model is the Heston model**: the states are the solutions of the
Heston equation from the same start. -/
theorem isRoughState_one_half_iff (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    (∀ T, IsRoughHestonState (1 / 2) params hB T (Real.log 100) 0.09 (fun t ω ↦ Z ω t)) ↔
      SolvesSDE hB (fun _ ↦ hestonDrift params) (fun _ ↦ hestonDiffusion params) Z ∧
        ∀ᵐ ω ∂Q, Z ω 0 = ![Real.log 100, 0.09] := by
  simp only [IsRoughHestonState, roughHestonKernel_one_half, Pi.one_apply, one_mul]
  rw [← forall_isSDESolution_iff hBc]
  exact forall_congr' fun T ↦ isVolterraSolution_const_iff hBc

end Limit

/-- **The test of the desk.** The rough code with `H = 1/2` and the Heston code give one price to
every contract that pays at fixed dates and reads the asset only. -/
theorem same_price {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {Q : Measure Ω} [IsProbabilityMeasure Q] {Q' : Measure Ω'} [IsProbabilityMeasure Q']
    {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'} {B : Fin 2 → ℝ≥0 → Ω → ℝ}
    {B' : Fin 2 → ℝ≥0 → Ω' → ℝ} {hB : IsBrownianFamily B ℱ Q} {hB' : IsBrownianFamily B' ℱ' Q'}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hBc' : ∀ j ω, Continuous fun t ↦ B' j t ω)
    {Z : Ω → C(ℝ≥0, Fin 2 → ℝ)} {Z' : Ω' → C(ℝ≥0, Fin 2 → ℝ)}
    (hZ : ∀ T, IsRoughHestonState (1 / 2) params hB T (Real.log 100) 0.09 (fun t ω ↦ Z ω t))
    (hZ' : SolvesSDE hB' (fun _ ↦ hestonDrift params) (fun _ ↦ hestonDiffusion params) Z')
    (hZ0 : ∀ᵐ ω ∂Q', Z' ω 0 = ![Real.log 100, 0.09])
    {M : Market Unit Ω} {M' : Market Unit Ω'} (hN : M.IsMoneyMarket 0.03)
    (hN' : M'.IsMoneyMarket 0.03) (hS : ∀ t, M.asset () t =ᵐ[Q] fun ω ↦ Real.exp (Z ω t 0))
    (hS' : ∀ t, M'.asset () t =ᵐ[Q'] fun ω ↦ Real.exp (Z' ω t 0)) {c : Contract Unit}
    (hc : c.FixedDated) : M.price Q c = M'.price Q' c :=
  have h := (isRoughState_one_half_iff hBc).1 hZ
  price_eq_of_solvesSDE params hBc hBc' h.1 h.2 hZ' hZ0 hN hN' hS hS' hc

end MathFinLib.Examples.RoughHestonLimit
