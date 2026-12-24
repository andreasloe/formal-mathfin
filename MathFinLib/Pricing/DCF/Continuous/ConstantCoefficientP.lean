/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
import FiniteLiquidation
import MathFinLib.Pricing.FTAP.ContinuousFTAP
import MathFinLib.Pricing.Girsanov
import MathFinLib.Probability.Brownian.Ito.ItoFormulaGBM

/-!
# Constant-coefficient P-side reinvested-wealth martingale

The unlevered cost of capital is the relative drift `μ` of the ex-dividend
value plus the payout yield `d`. This is a definition; whether it is
deterministic is a model assumption.

For the Brownian instance `V_u = V₀ exp(μ u - σ² u / 2 + σ X_u)` with constant
`μ, σ, d`, the reinvested-wealth process used by `discounted_price` and
`finite_liquidation_from_gains` is a true `P`-martingale on `ℝ`, stopped at
the horizon `T`. The stopped process is constant after `T` and equals the
pre-distribution value, not the zero value after the final payment.
-/

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MeasureTheory ProbabilityTheory MathFinLib.ItoIntegralCLM
open scoped NNReal
noncomputable section

namespace MathFinLib.DCF.ContinuousTCF

/-- Unlevered cost of capital: relative drift `μ` of the ex-dividend value
plus payout yield `d`. -/
def unleveredCost (μ d : ℝ → ℝ) : ℝ → ℝ := fun s => μ s + d s

/-- Reinvested wealth normalized by the payout discount equals discounting at
the relative drift. -/
theorem uplift_neg_cost_div {μ d : ℝ → ℝ} {t s : ℝ}
    (hμ : IntervalIntegrable μ volume t s) (hd : IntervalIntegrable d volume t s) :
    uplift (-(unleveredCost μ d)) t s / uplift (-d) t s = uplift (-μ) t s := by
  have h : (∫ u in t..s, (-(unleveredCost μ d)) u) =
      (∫ u in t..s, (-μ) u) + ∫ u in t..s, (-d) u := by
    simp only [Pi.neg_apply, unleveredCost, neg_add, intervalIntegral.integral_neg]
    exact (intervalIntegral.integral_add hμ.neg hd.neg).trans
      (by simp [intervalIntegral.integral_neg])
  rw [uplift, uplift, uplift, h, Real.exp_add]
  have : Real.exp (∫ u in t..s, (-d) u) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

theorem uplift_neg_const (c t s : ℝ) :
    uplift (-(fun _ : ℝ => c)) t s = Real.exp (-c * (s - t)) := by
  simp [uplift, intervalIntegral.integral_const, mul_comm]

/-- Filtration indexed by `ℝ`, constant on negative times. -/
def realFiltration {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) :
    Filtration ℝ m where
  seq u := 𝓕 u.toNNReal
  mono' _ _ h := 𝓕.mono (Real.toNNReal_le_toNNReal h)
  le' _ := 𝓕.le _

/-- Ex-dividend value with constant relative drift `μ`, volatility `σ`.
For `u < 0` it grows deterministically at rate `μ`; this only extends the
`ℝ≥0`-indexed Brownian model to the `ℝ`-indexed DCF interface. -/
def gbmValue {Ω : Type*} (V₀ μ σ : ℝ) (X : ℝ≥0 → Ω → ℝ) (u : ℝ) (ω : Ω) : ℝ :=
  V₀ * Real.exp (μ * u - σ ^ 2 / 2 * (u.toNNReal : ℝ) + σ * X u.toNNReal ω)

theorem gbmValue_coe {Ω : Type*} (V₀ μ σ : ℝ) (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    gbmValue V₀ μ σ X (s : ℝ) ω = V₀ * Real.exp ((μ - σ ^ 2 / 2) * s + σ * X s ω) := by
  simp only [gbmValue, Real.toNNReal_coe]
  congr 2
  ring

theorem gbmValue_zero {Ω : Type*} (V₀ μ σ : ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    gbmValue V₀ μ σ X 0 ω = V₀ * Real.exp (σ * X 0 ω) := by
  simp [gbmValue]

/-- Time change `u ↦ min u T` of a martingale, with the stopped path kept
adapted to the `ℝ`-indexed filtration. -/
theorem martingale_stopped_real {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 m} {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N 𝓕 P) (T : ℝ) :
    Martingale (fun u ω => N (min u T).toNNReal ω) (realFiltration 𝓕) P := by
  refine ⟨fun u => ?_, fun i j hij => ?_⟩
  · exact ((hN.1 _).mono (𝓕.mono (Real.toNNReal_le_toNNReal (min_le_left u T))) :)
  · by_cases hi : i ≤ T
    · have hgi : (min i T).toNNReal = i.toNNReal := by rw [min_eq_left hi]
      have h := hN.2 (min i T).toNNReal (min j T).toNNReal
        (Real.toNNReal_le_toNNReal (min_le_min hij le_rfl))
      change P[N (min j T).toNNReal | 𝓕 i.toNNReal] =ᵐ[P] N (min i T).toNNReal
      rw [hgi] at h ⊢
      exact h
    · have hT : T < i := not_le.mp hi
      have hj : min j T = T := min_eq_right (hT.le.trans hij)
      have hgi : min i T = T := min_eq_right hT.le
      change P[N (min j T).toNNReal | 𝓕 i.toNNReal] =ᵐ[P] N (min i T).toNNReal
      simp only [hj, hgi]
      refine (condExp_of_stronglyMeasurable (𝓕.le _) ?_ (hN.integrable _)).eventuallyEq
      exact (hN.1 _).mono (𝓕.mono (Real.toNNReal_le_toNNReal hT.le))

/-- **P-side reinvested-wealth martingale, constant coefficients.** With
`k = unleveredCost μ d`, the discounted reinvested-wealth process of the
constant-coefficient Brownian value is a true martingale under `P`, for the
horizon-`T` stopped process required by `discounted_price` and
`finite_liquidation_from_gains`. -/
theorem gbmValue_reinvested_martingale {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    [IsFilteredPreBrownian X 𝓕 P] (V₀ μ σ d t T : ℝ) :
    Martingale (fun u =>
      (uplift (-(unleveredCost (fun _ => μ) (fun _ => d))) t (min u T) /
        uplift (-(fun _ : ℝ => d)) t (min u T)) • gbmValue V₀ μ σ X (min u T))
      (realFiltration 𝓕) P := by
  have hs := (martingale_stopped_real (discountedGBM_isMartingale (X := X) (𝓕 := 𝓕)
    (P := P) V₀ μ σ) T).smul (Real.exp (μ * t))
  convert hs using 1
  funext u ω
  rw [uplift_neg_cost_div intervalIntegrable_const intervalIntegrable_const,
    uplift_neg_const]
  simp only [Pi.smul_apply, smul_eq_mul, gbmValue]
  set u' := min u T
  set w : ℝ := (u'.toNNReal : ℝ)
  have h : -μ * (u' - t) + (μ * u' - σ ^ 2 / 2 * w + σ * X u'.toNNReal ω) =
      μ * t + (-μ * w + ((μ - σ ^ 2 / 2) * w + σ * X u'.toNNReal ω)) := by ring
  calc Real.exp (-μ * (u' - t)) * (V₀ * Real.exp (μ * u' - σ ^ 2 / 2 * w + σ * X u'.toNNReal ω))
      = V₀ * Real.exp (-μ * (u' - t) + (μ * u' - σ ^ 2 / 2 * w + σ * X u'.toNNReal ω)) := by
        rw [mul_left_comm, ← Real.exp_add]
    _ = V₀ * Real.exp (μ * t + (-μ * w + ((μ - σ ^ 2 / 2) * w + σ * X u'.toNNReal ω))) := by
        rw [h]
    _ = V₀ * (Real.exp (μ * t) * (Real.exp (-μ * w) *
          Real.exp ((μ - σ ^ 2 / 2) * w + σ * X u'.toNNReal ω))) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ = _ := by ring

/-- **Finite-horizon Q-side result on nonnegative times.** Set `ρ = r - d` and
tilt `P` by the constant Girsanov density with market price of risk
`(μ - ρ) / σ`. On the same probability space, filtration, and ex-dividend
value process as the P-side result, the discounted value is an EMM up to `T`,
and the reinvested wealth stopped at `T` is a true Q-martingale on `ℝ≥0`.

This statement is deliberately indexed by `ℝ≥0`: the existing DCF
`finite_liquidation_from_gains` asks for a martingale indexed by all of `ℝ`.
The shared `gbmValue` extension to negative times uses the P-drift `μ`,
which does not in general give the Q-martingale on negative times when
`μ ≠ r - d`. -/
theorem gbmValue_reinvested_martingale_Q_nonneg
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [SigmaFiniteFiltration P 𝓕]
    {X : ℝ≥0 → Ω → ℝ} [IsFilteredPreBrownian X 𝓕 P]
    (V₀ μ σ d r t : ℝ) (hσ : σ ≠ 0) (T : ℝ≥0) :
    let ρ := r - d
    let Q := P.withDensity fun ω ↦ ENNReal.ofReal
      (Real.exp (-((μ - ρ) / σ) * X T ω - ((μ - ρ) / σ) ^ 2 * (T : ℝ) / 2))
    IsEMM 𝓕 P
        (fun u : ℝ≥0 ↦ fun ω ↦ V₀ * Real.exp
          ((μ - ρ - σ ^ 2 / 2) * (u : ℝ) + σ * X u ω))
        T Q ∧
      Martingale
        (fun u : ℝ≥0 ↦
          (uplift (-(fun _ : ℝ ↦ r)) t (min (u : ℝ) T) /
            uplift (-(fun _ : ℝ ↦ d)) t (min (u : ℝ) T)) •
            gbmValue V₀ μ σ X (min (u : ℝ) T))
        𝓕 Q := by
  let ρ : ℝ := r - d
  let Q : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal
    (Real.exp (-((μ - ρ) / σ) * X T ω - ((μ - ρ) / σ) ^ 2 * (T : ℝ) / 2))
  have hEMM := bs_discounted_isEMM (P := P) (𝓕 := 𝓕) (X := X)
    V₀ ρ μ σ hσ T
  have hQ : Martingale
      (fun u : ℝ≥0 ↦ fun ω ↦ V₀ * Real.exp
        ((μ - ρ - σ ^ 2 / 2) * ((min u T : ℝ≥0) : ℝ) + σ * X (min u T) ω))
      𝓕 Q := hEMM.martingale
  refine ⟨?_, ?_⟩
  · change IsEMM 𝓕 P
      (fun u : ℝ≥0 ↦ fun ω ↦ V₀ * Real.exp
        ((μ - ρ - σ ^ 2 / 2) * (u : ℝ) + σ * X u ω))
      T Q
    exact hEMM
  ·
    have hscaled := hQ.smul (Real.exp (ρ * t))
    convert hscaled using 1
    funext u ω
    rw [uplift_neg_const r t (min (u : ℝ) T),
      uplift_neg_const d t (min (u : ℝ) T)]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show min (u : ℝ) T = ((min u T : ℝ≥0) : ℝ) by simp, gbmValue_coe]
    have hratio : Real.exp (-r * (((min u T : ℝ≥0) : ℝ) - t)) /
        Real.exp (-d * (((min u T : ℝ≥0) : ℝ) - t)) =
        Real.exp (-ρ * (((min u T : ℝ≥0) : ℝ) - t)) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [ρ]
      ring
    rw [hratio]
    calc
      Real.exp (-ρ * (((min u T : ℝ≥0) : ℝ) - t)) *
          (V₀ * Real.exp ((μ - σ ^ 2 / 2) * ((min u T : ℝ≥0) : ℝ) +
            σ * X (min u T) ω))
          = V₀ * Real.exp
            (-ρ * (((min u T : ℝ≥0) : ℝ) - t) +
              ((μ - σ ^ 2 / 2) * ((min u T : ℝ≥0) : ℝ) +
              σ * X (min u T) ω)) := by
              rw [mul_left_comm, ← Real.exp_add]
      _ = V₀ * Real.exp
            (ρ * t + ((μ - ρ - σ ^ 2 / 2) * ((min u T : ℝ≥0) : ℝ) +
              σ * X (min u T) ω)) := by
              congr 2
              ring
      _ = Real.exp (ρ * t) *
            (V₀ * Real.exp ((μ - ρ - σ ^ 2 / 2) * ((min u T : ℝ≥0) : ℝ) +
              σ * X (min u T) ω)) := by
              rw [Real.exp_add]
              ring

/-- `μ` is the relative drift of `gbmValue`: by `ito_formula_gbm`,
`dV = σ V dB + μ V dt` on `[0, T]`, with `V` the ex-dividend value. -/
theorem gbmValue_relative_drift {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P)
    (hXmeas : ∀ t, Measurable (X t)) (hXcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ X s ω)
    (T : ℝ≥0) (V₀ μ σ : ℝ) :
    ∃ gfx : Lp ℝ 2 (trimMeasureT (μ := P) T (natFiltration hXmeas)),
      (⇑gfx =ᵐ[trimMeasureT (μ := P) T (natFiltration hXmeas)] fun z ↦
        σ * gbmValue V₀ μ σ X (z.1 : ℝ) z.2) ∧
      (fun ω ↦ gbmValue V₀ μ σ X (T : ℝ) ω - gbmValue V₀ μ σ X 0 ω) =ᵐ[P]
        (fun ω ↦ (itoIntegralCLM hX T hXmeas gfx) ω +
          ∫ s in Set.Ioc 0 T, μ * gbmValue V₀ μ σ X (s : ℝ) ω
            ∂ItoIntegralL2.timeMeasure) := by
  obtain ⟨gfx, hname, hito⟩ := ito_formula_gbm hX hXmeas hXcont T V₀ μ σ
  refine ⟨gfx, ?_, ?_⟩
  · simpa only [gbmValue_coe] using hname
  · simpa [gbmValue_coe, gbmValue_zero] using hito

/-- Bridge to `discounted_price`: the existing theorem applies to the
constant-coefficient Brownian value, with the martingale premise derived. -/
theorem gbmValue_discounted_price {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    [IsFilteredPreBrownian X 𝓕 P] (V₀ μ σ d : ℝ) {t s T : ℝ} (ht : t ≤ s) (hs : s ≤ T) :
    (uplift (-(unleveredCost (fun _ => μ) (fun _ => d))) t s) •
        P[gbmValue V₀ μ σ X s | realFiltration 𝓕 t] =ᵐ[P]
      (uplift (-(fun _ : ℝ => d)) t s) • gbmValue V₀ μ σ X t := by
  have hm := gbmValue_reinvested_martingale (P := P) (𝓕 := 𝓕) (X := X) V₀ μ σ d t T
  exact discounted_price (M := P) (F := realFiltration 𝓕) (gbmValue V₀ μ σ X)
    (fun _ => d) (unleveredCost (fun _ => μ) (fun _ => d)) ht hs hm

end MathFinLib.DCF.ContinuousTCF

#print axioms MathFinLib.DCF.ContinuousTCF.uplift_neg_cost_div
#print axioms MathFinLib.DCF.ContinuousTCF.martingale_stopped_real
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_reinvested_martingale
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_reinvested_martingale_Q_nonneg
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_relative_drift
#print axioms MathFinLib.DCF.ContinuousTCF.gbmValue_discounted_price
