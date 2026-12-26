/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.Continuous.ContinuousTCF
public import MathFinLib.Pricing.DCF.Continuous.TCFFromGains


/-!
# Finite-horizon liquidation and valuation

## Main definitions

`multiple` is the deterministic finite-horizon value multiplier.

## Main results

`finite_liquidation_from_gains_nnreal` derives finite-horizon valuation from common gains martingales.

## Tags

continuous time, discounted cash flow, JEL G32
-/

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace MathFinLib.DCF.ContinuousTCF

/-- At T the price is the common liquidation payment before distribution.
d is the unlevered yield and b is the tax saving per unit of levered value. -/
def multiple (d b : ℝ → ℝ) (T t : ℝ) : ℝ :=
  (uplift (b - d) 0 T + ∫ s in t..T, uplift (b - d) 0 s * d s) /
    uplift (b - d) 0 t

theorem multiple_end (d b : ℝ → ℝ) (T : ℝ) : multiple d b T T = 1 := by
  simp [multiple, uplift]

theorem multiple_deriv {d b : ℝ → ℝ} (hd : Continuous d) (hb : Continuous b) (T t : ℝ) :
    HasDerivAt (multiple d b T) ((d t - b t) * multiple d b T t - d t) t := by
  have he := uplift_deriv (hb.sub hd) 0
  have hc : Continuous (fun s => uplift (b - d) 0 s * d s) :=
    (continuous_iff_continuousAt.mpr fun s => (he s).continuousAt).mul hd
  have hi := intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable t T)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hn : uplift (b - d) 0 t ≠ 0 := (Real.exp_pos _).ne'
  have h := (hi.const_add (uplift (b - d) 0 T)).div (he t) hn
  unfold multiple
  convert h using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem multiple_formula {d b : ℝ → ℝ} (hd : Continuous d) (hb : Continuous b) (T t : ℝ) :
    multiple d b T t = (∫ s in t..T, uplift (b - d) t s * d s) + uplift (b - d) t T := by
  have h := tcf_cutoff (y := multiple d b T) (t := t) (T := T) (hb.sub hd) hd (by
    intro s _
    rw [Pi.sub_apply, show -(d s + (b s - d s) * multiple d b T s) =
      (d s - b s) * multiple d b T s - d s by ring]
    exact multiple_deriv hd hb T s)
  rwa [multiple_end, mul_one] at h

theorem multiple_pos {d b : ℝ → ℝ} {t T : ℝ} (ht : t ≤ T)
    (hd : ∀ s ∈ Set.Icc t T, 0 ≤ d s) : 0 < multiple d b T t := by
  apply div_pos _ (Real.exp_pos _)
  exact add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (intervalIntegral.integral_nonneg ht fun s hs => mul_nonneg (Real.exp_pos _).le (hd s hs))

/-- The extra value relative to the unlevered firm consists of future tax savings. -/
theorem multiple_shield {d b : ℝ → ℝ} (hd : Continuous d) (hb : Continuous b) (T t : ℝ) :
    multiple d b T t - 1 = ∫ s in t..T, uplift (b - d) t s * b s := by
  have h := tcf_cutoff (y := fun s => multiple d b T s - 1) (t := t) (T := T)
    (hb.sub hd) hb (by
      intro s _
      rw [Pi.sub_apply, show -(b s + (b s - d s) * (multiple d b T s - 1)) =
        (d s - b s) * multiple d b T s - d s by ring]
      exact (multiple_deriv hd hb T s).sub_const 1)
  simpa only [multiple_end, sub_self, mul_zero, add_zero] using h

/-- Discounted value of the running payments together with the final payment. -/
theorem payout_split {d : ℝ → ℝ} (hd : Continuous d) (t T v : ℝ) :
    (∫ s in t..T, d s * (uplift (-d) t s * v)) + uplift (-d) t T * v = v := by
  have hc : Continuous (uplift (-d) t) :=
    continuous_iff_continuousAt.mpr fun s => (uplift_deriv hd.neg t s).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun s => d s * (uplift (-d) t s * v))
    (f := fun s => -(uplift (-d) t s * v)) (a := t) (b := T)
    (fun s _ => by
      have hh := ((uplift_deriv hd.neg t s).mul_const v).neg
      rw [Pi.neg_apply] at hh
      convert hh using 1
      ring)
    ((hd.mul (hc.mul continuous_const)).intervalIntegrable t T)
  rw [h, show uplift (-d) t t = 1 by simp [uplift]]
  ring

/-- A continuous version satisfying the constant-coefficient Volterra
equation is uniquely determined by its value at the initial date. -/
theorem continuous_volterra_const_eq_exp
    {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω}
    {t T d : ℝ} {y : ℝ → Ω → ℝ}
    (hcont : ∀ᵐ ω ∂Q, Continuous (fun s => y s ω))
    (hvolterra : ∀ s ∈ Set.Icc t T, ∀ᵐ ω ∂Q,
      y t ω = y s ω + ∫ u in t..s, d * y u ω) :
    ∀ s ∈ Set.Icc t T, y s =ᵐ[Q]
      fun ω => Real.exp (-d * (s - t)) * y t ω := by
  have hpaths := MathFinLib.DCF.Continuous.conditional_tcf_paths
    (Q := Q) t T (fun _ _ => 0) y (fun _ => d) continuous_const
    (hcont.mono fun _ h => ⟨continuous_const, h⟩)
    (by
      intro s hs
      filter_upwards [hvolterra s hs] with ω hω
      simpa only [zero_add] using hω)
  intro s hs
  filter_upwards [hpaths] with ω hω
  obtain ⟨z, hz, hderiv⟩ := hω
  have hcut := tcf_cutoff (a := fun _ => d) (q := fun _ => (0 : ℝ))
    (y := z) (t := t) (T := s) continuous_const continuous_const
    (by
      intro u hu
      have hu' : u ∈ Set.Icc t s := by
        simpa [Set.uIcc_of_le hs.1] using hu
      exact hderiv u ⟨hu'.1, hu'.2.trans hs.2⟩)
  have hzt : z t = y t ω := hz ⟨le_rfl, hs.1.trans hs.2⟩
  have hzs : z s = y s ω := hz hs
  rw [hzt, hzs] at hcut
  simp only [mul_zero, intervalIntegral.integral_zero, zero_add] at hcut
  have hexp : uplift (fun _ : ℝ => d) t s = Real.exp (d * (s - t)) := by
    unfold uplift
    rw [intervalIntegral.integral_const]
    congr 1
    ring
  rw [hexp] at hcut
  have hsolve : y s ω = Real.exp (-d * (s - t)) * y t ω := by
    have hinv : Real.exp (-d * (s - t)) * Real.exp (d * (s - t)) = 1 := by
      rw [← Real.exp_add]
      rw [show -d * (s - t) + d * (s - t) = 0 by ring, Real.exp_zero]
    have hright := congrArg (fun z => Real.exp (-d * (s - t)) * z) hcut
    calc
      y s ω = (Real.exp (-d * (s - t)) * Real.exp (d * (s - t))) * y s ω := by
        rw [hinv, one_mul]
      _ = Real.exp (-d * (s - t)) * y t ω := by
        calc
          _ = Real.exp (-d * (s - t)) *
              (Real.exp (d * (s - t)) * y s ω) := by ring
          _ = _ := hright.symm
  exact hsolve

/-- A discounted-gains EMM and conditional Fubini give the Volterra equation
for the discounted conditional mean of the value process. `hFubini` is the
conditional-integration regularity premise, not a martingale assumption. -/
theorem discounted_gains_conditional_volterra
    {Ω : Type*} {m : MeasurableSpace Ω} {Q P : Measure Ω}
    [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    (V A : ℝ≥0 → Ω → ℝ) (a d : ℝ) {T : ℝ≥0}
    (hG : IsEMM F P
      (fun u ω => Real.exp (-a * (u : ℝ)) * V u ω + A u ω) T Q)
    (hVadapt : ∀ s ≤ T, StronglyMeasurable[F s] (V s))
    (hVint : ∀ s ≤ T, Integrable
      (fun ω => Real.exp (-a * (s : ℝ)) * V s ω) Q)
    (hAadapt : ∀ s ≤ T, StronglyMeasurable[F s] (A s))
    (hAint : ∀ s ≤ T, Integrable (A s) Q)
    (hAincrement : ∀ s u, s ≤ u → u ≤ T →
      A u =ᵐ[Q] fun ω => A s ω +
        ∫ z in (s : ℝ)..(u : ℝ),
          Real.exp (-a * z) * (d * V z.toNNReal ω))
    (hFlowInt : ∀ s u, s ≤ u → u ≤ T →
      Integrable (fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-a * z) * (d * V z.toNNReal ω)) Q)
    (hFubini : ∀ s u (hsu : s ≤ u) (huT : u ≤ T),
      Q[(fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-a * z) * (d * V z.toNNReal ω)) | F s] =ᵐ[Q]
        fun ω => ∫ z in (s : ℝ)..(u : ℝ),
          d * (condExp (F s) Q
            (fun ω => Real.exp (-a * z) * V z.toNNReal ω) ω)) :
    ∀ s u, s ≤ u → u ≤ T →
      Q[(fun ω => Real.exp (-a * (s : ℝ)) * V s ω) | F s] =ᵐ[Q]
        fun ω => Q[(fun ω => Real.exp (-a * (u : ℝ)) * V u ω) | F s] ω +
          ∫ z in (s : ℝ)..(u : ℝ),
            d * (condExp (F s) Q
              (fun ω => Real.exp (-a * z) * V z.toNNReal ω) ω) := by
  intro s u hsu huT
  have hGcond := hG.condExp_eq hsu huT
  have hUint := hG.integrable huT
  have hVsu := hVint s (hsu.trans huT)
  have hVuu := hVint u huT
  have hAs := hAadapt s (hsu.trans huT)
  have hAsint := hAint s (hsu.trans huT)
  have hAuint := hAint u huT
  have hFlow := hFlowInt s u hsu huT
  have hAinc := hAincrement s u hsu huT
  have hsum :
      (fun ω => Real.exp (-a * (u : ℝ)) * V u ω + A u ω) =ᵐ[Q]
        (fun ω => Real.exp (-a * (u : ℝ)) * V u ω + A s ω +
          ∫ z in (s : ℝ)..(u : ℝ),
            Real.exp (-a * z) * (d * V z.toNNReal ω)) := by
    filter_upwards [hAinc] with ω hω
    rw [hω]
    ring
  have hGcond' :
      Q[(fun ω => Real.exp (-a * (u : ℝ)) * V u ω + A s ω +
        ∫ z in (s : ℝ)..(u : ℝ),
          Real.exp (-a * z) * (d * V z.toNNReal ω)) | F s] =ᵐ[Q]
        fun ω => Real.exp (-a * (s : ℝ)) * V s ω + A s ω := by
    exact (condExp_congr_ae (m := F s) hsum).symm.trans hGcond
  have hleft := condExp_add hVuu hAsint (F s)
  have hright := condExp_add (hVuu.add hAsint) hFlow (F s)
  have hAcond := condExp_of_stronglyMeasurable (F.le s) hAs hAsint
  have hVcond := condExp_of_stronglyMeasurable (F.le s)
    ((hVadapt s (hsu.trans huT)).const_mul _) hVsu
  have hFub := hFubini s u hsu huT
  filter_upwards [hGcond', hright, hleft, hFub] with ω hGω hrω hlω hFω
  rw [hVcond]
  have hGω' :
      Q[((fun ω => Real.exp (-a * (u : ℝ)) * V u ω) + A s) +
        (fun ω => ∫ z in (s : ℝ)..(u : ℝ),
          Real.exp (-a * z) * (d * V z.toNNReal ω)) | F s] ω =
        Real.exp (-a * (s : ℝ)) * V s ω + A s ω := by
    change Q[(fun ω => Real.exp (-a * (u : ℝ)) * V u ω + A s ω +
      ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-a * z) * (d * V z.toNNReal ω)) | F s] ω = _
    exact hGω
  rw [hrω] at hGω'
  simp only [Pi.add_apply] at hGω'
  rw [hlω] at hGω'
  rw [hAcond, hFω] at hGω'
  simp only [Pi.add_apply] at hGω'
  linarith

/-- A stopped discounted-gains EMM implies the corresponding conditional
reinvested-wealth identity when the conditional discounted-value means have
continuous versions. -/
theorem discounted_gains_reinvested_condExp
    {Ω : Type*} {m : MeasurableSpace Ω} {Q P : Measure Ω}
    [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    (V A : ℝ≥0 → Ω → ℝ) (a d : ℝ) {T : ℝ≥0}
    (hG : IsEMM F P
      (fun u ω => Real.exp (-a * (u : ℝ)) * V u ω + A u ω) T Q)
    (hVadapt : ∀ s ≤ T, StronglyMeasurable[F s] (V s))
    (hVint : ∀ s ≤ T, Integrable
      (fun ω => Real.exp (-a * (s : ℝ)) * V s ω) Q)
    (hAadapt : ∀ s ≤ T, StronglyMeasurable[F s] (A s))
    (hAint : ∀ s ≤ T, Integrable (A s) Q)
    (hAincrement : ∀ s u, s ≤ u → u ≤ T →
      A u =ᵐ[Q] fun ω => A s ω +
        ∫ z in (s : ℝ)..(u : ℝ),
          Real.exp (-a * z) * (d * V z.toNNReal ω))
    (hFlowInt : ∀ s u, s ≤ u → u ≤ T →
      Integrable (fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-a * z) * (d * V z.toNNReal ω)) Q)
    (hFubini : ∀ s u (hsu : s ≤ u) (huT : u ≤ T),
      Q[(fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-a * z) * (d * V z.toNNReal ω)) | F s] =ᵐ[Q]
        fun ω => ∫ z in (s : ℝ)..(u : ℝ),
          d * (condExp (F s) Q
            (fun ω => Real.exp (-a * z) * V z.toNNReal ω) ω))
    (hcondCont : ∀ s ≤ T, ∀ᵐ ω ∂Q,
      Continuous (fun z => condExp (F s) Q
        (fun ω => Real.exp (-a * z) * V z.toNNReal ω) ω)) :
    ∀ s u, s ≤ u → u ≤ T →
      Q[(fun ω => Real.exp (-(a - d) * (u : ℝ)) * V u ω) | F s] =ᵐ[Q]
        fun ω => Real.exp (-(a - d) * (s : ℝ)) * V s ω := by
  intro s u hsu huT
  let y : ℝ → Ω → ℝ := fun z ω =>
    condExp (F s) Q (fun ω => Real.exp (-a * z) * V z.toNNReal ω) ω
  have hcut : ∀ z ∈ Set.Icc (s : ℝ) (u : ℝ), ∀ᵐ ω ∂Q,
      y s ω = y z ω + ∫ v in (s : ℝ)..z, d * y v ω := by
    intro z hz
    have hsT : s ≤ T := hsu.trans huT
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := NNReal.coe_nonneg s
    have hz0 : 0 ≤ z := hs0.trans hz.1
    have hsz : s ≤ z.toNNReal := by
      change (s : ℝ) ≤ (z.toNNReal : ℝ)
      rw [Real.coe_toNNReal _ hz0]
      exact hz.1
    have hzu : z.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.mpr hz.2
    have hzt := discounted_gains_conditional_volterra V A a d hG
      hVadapt hVint hAadapt hAint hAincrement hFlowInt hFubini
      s z.toNNReal hsz (hzu.trans huT)
    filter_upwards [hzt] with ω hω
    rw [Real.coe_toNNReal _ hz0] at hω
    simpa [y] using hω
  have hsol := continuous_volterra_const_eq_exp (hcondCont s (hsu.trans huT)) hcut
  have hsolu := hsol u ⟨hsu, le_rfl⟩
  have hy0 : Q[(fun ω => Real.exp (-a * (s : ℝ)) * V s ω) | F s] =
      fun ω => Real.exp (-a * (s : ℝ)) * V s ω :=
    condExp_of_stronglyMeasurable (F.le s)
      ((hVadapt s (hsu.trans huT)).const_mul (Real.exp (-a * (s : ℝ))))
      (hVint s (hsu.trans huT))
  have harg : (fun ω => Real.exp (-(a - d) * (u : ℝ)) * V u ω) =
      Real.exp (d * (u : ℝ)) •
        (fun ω => Real.exp (-a * (u : ℝ)) * V u ω) := by
    funext ω
    change Real.exp (-(a - d) * (u : ℝ)) * V u ω =
      Real.exp (d * (u : ℝ)) *
        (Real.exp (-a * (u : ℝ)) * V u ω)
    calc
      _ = (Real.exp (d * (u : ℝ)) * Real.exp (-a * (u : ℝ))) * V u ω := by
        congr 1
        rw [← Real.exp_add]
        congr 1
        ring
      _ = _ := by ring
  have hce := condExp_smul (μ := Q) (Real.exp (d * (u : ℝ)))
    (fun ω => Real.exp (-a * (u : ℝ)) * V u ω) (F s)
  rw [← harg] at hce
  have hsolu' : Q[(fun ω => Real.exp (-a * (u : ℝ)) * V u ω) | F s] =ᵐ[Q]
      fun ω => Real.exp (-d * ((u : ℝ) - (s : ℝ))) *
        Q[(fun ω => Real.exp (-a * (s : ℝ)) * V s ω) | F s] ω := by
    simpa [y] using hsolu
  filter_upwards [hce, hsolu'] with ω hc hs
  simp only [Pi.smul_apply, smul_eq_mul] at hc
  have hexp : Real.exp (d * (u : ℝ)) *
      Real.exp (-d * ((u : ℝ) - (s : ℝ))) *
      Real.exp (-a * (s : ℝ)) =
        Real.exp (-(a - d) * (s : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    Q[(fun ω => Real.exp (-(a - d) * (u : ℝ)) * V u ω) | F s] ω =
        Real.exp (d * (u : ℝ)) *
          Q[(fun ω => Real.exp (-a * (u : ℝ)) * V u ω) | F s] ω := hc
    _ = Real.exp (-(a - d) * (s : ℝ)) * V s ω := by
      rw [hs, hy0]
      calc
        _ = (Real.exp (d * (u : ℝ)) *
              Real.exp (-d * ((u : ℝ) - (s : ℝ))) *
              Real.exp (-a * (s : ℝ))) * V s ω := by ring
        _ = _ := by rw [hexp]

/-- A stopped discounted-gains EMM yields a stopped reinvested-wealth
martingale under the conditional-Fubini and conditional-mean regularity
conditions above. -/
theorem discounted_gains_reinvested_martingale
    {Ω : Type*} {m : MeasurableSpace Ω} {Q P : Measure Ω}
    [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    (V A : ℝ≥0 → Ω → ℝ) (a d : ℝ) {T : ℝ≥0}
    (hG : IsEMM F P
      (fun u ω => Real.exp (-a * (u : ℝ)) * V u ω + A u ω) T Q)
    (hVadapt : ∀ s ≤ T, StronglyMeasurable[F s] (V s))
    (hVint : ∀ s ≤ T, Integrable
      (fun ω => Real.exp (-a * (s : ℝ)) * V s ω) Q)
    (hAadapt : ∀ s ≤ T, StronglyMeasurable[F s] (A s))
    (hAint : ∀ s ≤ T, Integrable (A s) Q)
    (hAincrement : ∀ s u, s ≤ u → u ≤ T →
      A u =ᵐ[Q] fun ω => A s ω +
        ∫ z in (s : ℝ)..(u : ℝ),
          Real.exp (-a * z) * (d * V z.toNNReal ω))
    (hFlowInt : ∀ s u, s ≤ u → u ≤ T →
      Integrable (fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-a * z) * (d * V z.toNNReal ω)) Q)
    (hFubini : ∀ s u (hsu : s ≤ u) (huT : u ≤ T),
      Q[(fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-a * z) * (d * V z.toNNReal ω)) | F s] =ᵐ[Q]
        fun ω => ∫ z in (s : ℝ)..(u : ℝ),
          d * (condExp (F s) Q
            (fun ω => Real.exp (-a * z) * V z.toNNReal ω) ω))
    (hcondCont : ∀ s ≤ T, ∀ᵐ ω ∂Q,
      Continuous (fun z => condExp (F s) Q
        (fun ω => Real.exp (-a * z) * V z.toNNReal ω) ω)) :
    Martingale
      (fun u : ℝ≥0 =>
        fun ω => Real.exp (-(a - d) * ((min u T : ℝ≥0) : ℝ)) *
          V (min u T) ω) F Q := by
  let M : ℝ≥0 → Ω → ℝ := fun u ω =>
    Real.exp (-(a - d) * (u : ℝ)) * V u ω
  have hM_eq (u : ℝ≥0) :
      M u = Real.exp (d * (u : ℝ)) •
        (fun ω => Real.exp (-a * (u : ℝ)) * V u ω) := by
    funext ω
    change Real.exp (-(a - d) * (u : ℝ)) * V u ω =
      Real.exp (d * (u : ℝ)) *
        (Real.exp (-a * (u : ℝ)) * V u ω)
    calc
      _ = (Real.exp (d * (u : ℝ)) * Real.exp (-a * (u : ℝ))) * V u ω := by
        congr 1
        rw [← Real.exp_add]
        congr 1
        ring
      _ = _ := by ring
  have hMadapt : ∀ u ≤ T, StronglyMeasurable[F u] (M u) := by
    intro u hu
    rw [hM_eq]
    exact ((hVadapt u hu).const_mul (Real.exp (-a * (u : ℝ)))).const_mul
      (Real.exp (d * (u : ℝ)))
  have hMint : ∀ u ≤ T, Integrable (M u) Q := by
    intro u hu
    rw [hM_eq]
    exact (hVint u hu).const_mul (Real.exp (d * (u : ℝ)))
  refine martingale_min_iff.mpr ⟨hMadapt, hMint, ?_⟩
  intro s u hsu huT
  have hcond := discounted_gains_reinvested_condExp
    V A a d hG hVadapt hVint hAadapt hAint hAincrement hFlowInt hFubini
    hcondCont s u hsu huT
  simpa [M] using hcond.symm

/-- A stopped reinvested-wealth martingale yields a discounted-gains EMM
when conditional Fubini is available for the payout flow. -/
theorem reinvested_martingale_discounted_gains_emm
    {Ω : Type*} {m : MeasurableSpace Ω} {Q P : Measure Ω}
    [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    (V A : ℝ≥0 → Ω → ℝ) (a d : ℝ) {T : ℝ≥0}
    (hEquiv : IsEquivProbMeasure P Q)
    (hM : Martingale
      (fun u : ℝ≥0 => fun ω =>
        Real.exp (-(a - d) * ((min u T : ℝ≥0) : ℝ)) * V (min u T) ω) F Q)
    (hVadapt : ∀ s ≤ T, StronglyMeasurable[F s] (V s))
    (hVint : ∀ s ≤ T, Integrable
      (fun ω => Real.exp (-a * (s : ℝ)) * V s ω) Q)
    (hAadapt : ∀ s ≤ T, StronglyMeasurable[F s] (A s))
    (hAint : ∀ s ≤ T, Integrable (A s) Q)
    (hAincrement : ∀ s u, s ≤ u → u ≤ T →
      A u =ᵐ[Q] fun ω => A s ω +
        ∫ z in (s : ℝ)..(u : ℝ),
          Real.exp (-a * z) * (d * V z.toNNReal ω))
    (hFlowInt : ∀ s u, s ≤ u → u ≤ T →
      Integrable (fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-a * z) * (d * V z.toNNReal ω)) Q)
    (hFlowCond : ∀ s u, s ≤ u → u ≤ T →
      Q[(fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-a * z) * (d * V z.toNNReal ω)) | F s] =ᵐ[Q]
        fun ω => ∫ z in (s : ℝ)..(u : ℝ),
          d * (Real.exp (-d * (z - (s : ℝ))) *
            (Real.exp (-a * (s : ℝ)) * V s ω))) :
    IsEMM F P
      (fun u ω => Real.exp (-a * (u : ℝ)) * V u ω + A u ω) T Q := by
  have hGadapt : ∀ s ≤ T,
      StronglyMeasurable[F s]
        (fun ω => Real.exp (-a * (s : ℝ)) * V s ω + A s ω) := by
    intro s hs
    exact ((hVadapt s hs).const_mul (Real.exp (-a * (s : ℝ)))).add (hAadapt s hs)
  have hGint : ∀ s ≤ T,
      Integrable (fun ω => Real.exp (-a * (s : ℝ)) * V s ω + A s ω) Q := by
    intro s hs
    exact (hVint s hs).add (hAint s hs)
  refine ⟨hEquiv, martingale_min_iff.mpr ⟨hGadapt, hGint, ?_⟩⟩
  intro s u hsu huT
  have hMcond :
      Q[(fun ω => Real.exp (-(a - d) * (u : ℝ)) * V u ω) | F s] =ᵐ[Q]
        fun ω => Real.exp (-(a - d) * (s : ℝ)) * V s ω := by
    have h := hM.condExp_ae_eq hsu
    simpa only [min_eq_left huT, min_eq_left (hsu.trans huT)] using h
  have hVarg :
      (fun ω => Real.exp (-a * (u : ℝ)) * V u ω) =
        Real.exp (-d * (u : ℝ)) •
          (fun ω => Real.exp (-(a - d) * (u : ℝ)) * V u ω) := by
    funext ω
    have hexp : Real.exp (-a * (u : ℝ)) =
        Real.exp (-d * (u : ℝ)) * Real.exp (-(a - d) * (u : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hexp]
    ring
  have hVce := condExp_smul (μ := Q) (Real.exp (-d * (u : ℝ)))
    (fun ω => Real.exp (-(a - d) * (u : ℝ)) * V u ω) (F s)
  rw [← hVarg] at hVce
  have hVcond :
      Q[(fun ω => Real.exp (-a * (u : ℝ)) * V u ω) | F s] =ᵐ[Q]
        fun ω => Real.exp (-d * ((u : ℝ) - (s : ℝ))) *
          (Real.exp (-a * (s : ℝ)) * V s ω) := by
    have hexp : Real.exp (-d * (u : ℝ)) *
        Real.exp (-(a - d) * (s : ℝ)) =
          Real.exp (-d * ((u : ℝ) - (s : ℝ))) *
            Real.exp (-a * (s : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    filter_upwards [hVce, hMcond] with ω hce hm
    simp only [Pi.smul_apply, smul_eq_mul] at hce
    calc
      Q[(fun ω => Real.exp (-a * (u : ℝ)) * V u ω) | F s] ω =
          Real.exp (-d * (u : ℝ)) *
            Q[(fun ω => Real.exp (-(a - d) * (u : ℝ)) * V u ω) | F s] ω := hce
      _ = Real.exp (-d * (u : ℝ)) *
          (Real.exp (-(a - d) * (s : ℝ)) * V s ω) := by rw [hm]
      _ = _ := by
        calc
          _ = (Real.exp (-d * (u : ℝ)) *
                Real.exp (-(a - d) * (s : ℝ))) * V s ω := by ring
          _ = (Real.exp (-d * ((u : ℝ) - (s : ℝ))) *
                Real.exp (-a * (s : ℝ))) * V s ω := by rw [hexp]
          _ = _ := by ring
  have hflow := hFlowCond s u hsu huT
  have hAinc := hAincrement s u hsu huT
  have hFlow := hFlowInt s u hsu huT
  have hVintU := hVint u huT
  have hAsAdapt := hAadapt s (hsu.trans huT)
  have hAsInt := hAint s (hsu.trans huT)
  have hAuint := hAint u huT
  have hsum :
      (fun ω => Real.exp (-a * (u : ℝ)) * V u ω + A u ω) =ᵐ[Q]
        (fun ω => Real.exp (-a * (u : ℝ)) * V u ω + A s ω +
          ∫ z in (s : ℝ)..(u : ℝ),
            Real.exp (-a * z) * (d * V z.toNNReal ω)) := by
    filter_upwards [hAinc] with ω hω
    rw [hω]
    ring
  have hleft := condExp_add hVintU hAsInt (F s)
  have hright := condExp_add (hVintU.add hAsInt) hFlow (F s)
  have hAcond := condExp_of_stronglyMeasurable (F.le s) hAsAdapt hAsInt
  have hsumcond :
      Q[(fun ω => Real.exp (-a * (u : ℝ)) * V u ω + A s ω +
        ∫ z in (s : ℝ)..(u : ℝ),
          Real.exp (-a * z) * (d * V z.toNNReal ω)) | F s] =ᵐ[Q]
        fun ω => Real.exp (-a * (s : ℝ)) * V s ω + A s ω := by
    filter_upwards [hright, hleft, hVcond, hflow] with ω hr hl hv hf
    change Q[(fun ω => Real.exp (-a * (u : ℝ)) * V u ω) + A s +
      (fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-a * z) * (d * V z.toNNReal ω)) | F s] ω = _
    have ha := congrArg (fun f => f ω) hAcond
    simp only [Pi.add_apply] at hr hl
    rw [hr, hl, ha, hv, hf]
    have hpayout :
        (∫ z in (s : ℝ)..(u : ℝ),
          d * (Real.exp (-d * (z - (s : ℝ))) *
            (Real.exp (-a * (s : ℝ)) * V s ω))) +
          Real.exp (-d * ((u : ℝ) - (s : ℝ))) *
            (Real.exp (-a * (s : ℝ)) * V s ω) =
          Real.exp (-a * (s : ℝ)) * V s ω := by
      simpa [uplift, intervalIntegral.integral_const, mul_assoc, mul_comm,
        mul_left_comm] using
        payout_split (d := fun _ : ℝ => d) continuous_const (s : ℝ) (u : ℝ)
          (Real.exp (-a * (s : ℝ)) * V s ω)
    linarith
  have hGcond :
      Q[(fun ω => Real.exp (-a * (u : ℝ)) * V u ω + A u ω) | F s] =ᵐ[Q]
        fun ω => Real.exp (-a * (s : ℝ)) * V s ω + A s ω := by
    exact (condExp_congr_ae (m := F s) hsum).trans hsumcond
  exact hGcond.symm

/-- Equivalence of stopped discounted-gains and reinvested-wealth
martingales, with the two conditional-integration requirements stated
explicitly. -/
theorem stopped_discounted_gains_iff_reinvested_wealth
      {Ω : Type*} {m : MeasurableSpace Ω} {Q P : Measure Ω}
      [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
      (V A : ℝ≥0 → Ω → ℝ) (a d : ℝ) {T : ℝ≥0}
      (hEquiv : IsEquivProbMeasure P Q)
      (hVadapt : ∀ s ≤ T, StronglyMeasurable[F s] (V s))
      (hVint : ∀ s ≤ T, Integrable
        (fun ω => Real.exp (-a * (s : ℝ)) * V s ω) Q)
      (hAadapt : ∀ s ≤ T, StronglyMeasurable[F s] (A s))
      (hAint : ∀ s ≤ T, Integrable (A s) Q)
      (hAincrement : ∀ s u, s ≤ u → u ≤ T →
        A u =ᵐ[Q] fun ω => A s ω +
          ∫ z in (s : ℝ)..(u : ℝ),
            Real.exp (-a * z) * (d * V z.toNNReal ω))
      (hFlowInt : ∀ s u, s ≤ u → u ≤ T →
        Integrable (fun ω => ∫ z in (s : ℝ)..(u : ℝ),
          Real.exp (-a * z) * (d * V z.toNNReal ω)) Q)
      (hFubini : ∀ s u (_hsu : s ≤ u) (_huT : u ≤ T),
        Q[(fun ω => ∫ z in (s : ℝ)..(u : ℝ),
          Real.exp (-a * z) * (d * V z.toNNReal ω)) | F s] =ᵐ[Q]
          fun ω => ∫ z in (s : ℝ)..(u : ℝ),
            d * (condExp (F s) Q
              (fun ω => Real.exp (-a * z) * V z.toNNReal ω) ω))
      (hcondCont : ∀ s ≤ T, ∀ᵐ ω ∂Q,
        Continuous (fun z => condExp (F s) Q
          (fun ω => Real.exp (-a * z) * V z.toNNReal ω) ω))
      (hFlowCond : ∀ s u, s ≤ u → u ≤ T →
        Q[(fun ω => ∫ z in (s : ℝ)..(u : ℝ),
          Real.exp (-a * z) * (d * V z.toNNReal ω)) | F s] =ᵐ[Q]
          fun ω => ∫ z in (s : ℝ)..(u : ℝ),
            d * (Real.exp (-d * (z - (s : ℝ))) *
              (Real.exp (-a * (s : ℝ)) * V s ω))) :
      IsEMM F P
        (fun u ω => Real.exp (-a * (u : ℝ)) * V u ω + A u ω) T Q ↔
      Martingale
        (fun u : ℝ≥0 =>
          fun ω => Real.exp (-(a - d) * ((min u T : ℝ≥0) : ℝ)) *
            V (min u T) ω) F Q := by
    constructor
    · intro hG
      exact discounted_gains_reinvested_martingale V A a d hG
        hVadapt hVint hAadapt hAint hAincrement hFlowInt hFubini hcondCont
    · intro hM
      exact reinvested_martingale_discounted_gains_emm V A a d hEquiv hM
        hVadapt hVint hAadapt hAint hAincrement hFlowInt hFlowCond

/-- At any date before the common horizon, a common terminal value fixes the price. -/
theorem finite_unique {a q y z : ℝ → ℝ} {t T : ℝ}
    (ha : Continuous a) (hq : Continuous q)
    (hy : ∀ s ∈ Set.Icc t T, HasDerivAt y (-(q s + a s * y s)) s)
    (hz : ∀ s ∈ Set.Icc t T, HasDerivAt z (-(q s + a s * z s)) s)
    (he : y T = z T) : Set.EqOn y z (Set.Icc t T) := by
  intro u hu
  have hsub : Set.uIcc u T ⊆ Set.Icc t T := by
    rw [Set.uIcc_of_le hu.2]
    exact Set.Icc_subset_Icc hu.1 le_rfl
  rw [tcf_cutoff (y := y) ha hq (fun s hs => hy s (hsub hs)),
      tcf_cutoff (y := z) ha hq (fun s hs => hz s (hsub hs)), he]


/-- Pricing at a fixed information state. p and q include discounting under
the respective measures, and w is the discounted mean of the levered price. -/
theorem finite_wacc {d b p q w : ℝ → ℝ} {v t T : ℝ} (ht : t ≤ T)
    (hd : Continuous d) (hb : Continuous b)
    (hp : ∀ s ∈ Set.Icc t T, p s = uplift (-d) t s * v)
    (hq : ∀ s ∈ Set.Icc t T, q s = uplift (-d) t s * v)
    (hw : ∀ s ∈ Set.Icc t T, HasDerivAt w (-(d s * q s + b s * w s)) s)
    (he : w T = q T) (hc : Continuous p) :
    w t = multiple d b T t * v ∧
    w t = (∫ s in t..T, uplift b t s * (d s * p s)) + uplift b t T * p T := by
  have heq (s : ℝ) (hs : s ∈ Set.Icc t T) : q s = p s := (hq s hs).trans (hp s hs).symm
  have hw' : ∀ s ∈ Set.Icc t T, HasDerivAt w (-(d s * p s + b s * w s)) s := by
    intro s hs
    rw [← heq s hs]
    exact hw s hs
  have hT := Set.right_mem_Icc.mpr ht
  have hend := he.trans (heq T hT)
  constructor
  · let z := fun s => multiple d b T s * (uplift (-d) t s * v)
    have hz : ∀ s ∈ Set.Icc t T, HasDerivAt z (-(d s * p s + b s * z s)) s := by
      intro s hs
      rw [hp s hs]
      have h := (multiple_deriv hd hb T s).mul ((uplift_deriv hd.neg t s).mul_const v)
      rw [Pi.neg_apply] at h
      unfold z
      convert h using 1
      ring
    have hzT : w T = z T := by simp only [z, multiple_end, one_mul, hend, hp T hT]
    have h := finite_unique hb (hd.mul hc) hw' hz hzT (Set.left_mem_Icc.mpr ht)
    simpa [z, uplift] using h
  · rw [tcf_cutoff (y := w) (t := t) (T := T) hb (hd.mul hc)
      (by rw [Set.uIcc_of_le ht]; exact hw'), hend]
    rfl

theorem finite_adjustment {d b : ℝ → ℝ} {T t v : ℝ}
    (hd : Continuous d) (hb : Continuous b) (ht : t ≤ T)
    (hd0 : ∀ s ∈ Set.Icc t T, 0 ≤ d s) (hv : v ≠ 0) (μ : ℝ) :
    let F := multiple d b T t
    let m := μ + deriv (multiple d b T) t / F
    (d t * v + b t * (F * v)) / (F * v) = d t / F + b t ∧
    m + (d t / F + b t) = μ + d t ∧
    wacc m (d t * v) (F * v) = μ + d t - b t := by
  dsimp only [wacc]
  rw [(multiple_deriv hd hb T t).deriv]
  have hn := (multiple_pos (b := b) ht hd0).ne'
  constructor
  · field_simp
  constructor <;> field_simp <;> ring


/-- Discounted expected unlevered price under either measure, including
the pre-distribution terminal value. The martingale is the discounted
wealth of reinvesting payouts, normalized at the valuation date. -/
theorem discounted_price {Ω : Type*} [m : MeasurableSpace Ω]
    {M : Measure Ω} {F : Filtration ℝ m}
    (V : ℝ → Ω → ℝ) (d k : ℝ → ℝ) {t s T : ℝ} (ht : t ≤ s) (hs : s ≤ T)
    (hm : Martingale (fun u => (uplift (-k) t (min u T) / uplift (-d) t (min u T)) •
      V (min u T)) F M) :
    (uplift (-k) t s) • M[V s | F t] =ᵐ[M] (uplift (-d) t s) • V t := by
  have h := hm.2 t s ht
  simp only [min_eq_left hs, min_eq_left (ht.trans hs)] at h
  have hi : uplift (-k) t t / uplift (-d) t t = 1 := by simp [uplift]
  rw [hi, one_smul] at h
  have he := (condExp_smul (μ := M) (uplift (-k) t s / uplift (-d) t s) (V s) (F t)).symm.trans h
  filter_upwards [he] with ω hw
  simp only [Pi.smul_apply, smul_eq_mul] at hw ⊢
  have hn : uplift (-d) t s ≠ 0 := (Real.exp_pos _).ne'
  rw [← hw]
  field_simp

/-- Nonnegative-time version of `discounted_price`. The stochastic value and
filtration are indexed by `ℝ≥0`; only deterministic discounting uses `ℝ`. -/
theorem discounted_price_nnreal {Ω : Type*} [m : MeasurableSpace Ω]
    {M : Measure Ω} {F : Filtration ℝ≥0 m}
    (V : ℝ≥0 → Ω → ℝ) (d k : ℝ → ℝ) {t s T : ℝ≥0}
    (ht : t ≤ s) (hs : s ≤ T)
    (hm : Martingale
      (fun u : ℝ≥0 =>
        (uplift (-k) (t : ℝ) ((min u T : ℝ≥0) : ℝ) /
          uplift (-d) (t : ℝ) ((min u T : ℝ≥0) : ℝ)) • V (min u T))
      F M) :
    (uplift (-k) (t : ℝ) (s : ℝ)) • M[V s | F t] =ᵐ[M]
      (uplift (-d) (t : ℝ) (s : ℝ)) • V t := by
  have h := hm.2 t s ht
  simp only [min_eq_left hs, min_eq_left (ht.trans hs)] at h
  have hi : uplift (-k) (t : ℝ) (t : ℝ) /
      uplift (-d) (t : ℝ) (t : ℝ) = 1 := by simp [uplift]
  rw [hi, one_smul] at h
  have he := (condExp_smul (μ := M)
    (uplift (-k) (t : ℝ) (s : ℝ) / uplift (-d) (t : ℝ) (s : ℝ))
    (V s) (F t)).symm.trans h
  filter_upwards [he] with ω hw
  simp only [Pi.smul_apply, smul_eq_mul] at hw ⊢
  have hn : uplift (-d) (t : ℝ) (s : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  rw [← hw]
  field_simp


/-- The same version prices each unlevered payment under either measure.
Choose c = d s for the rate before T and c = 1 for liquidation at T. -/
theorem payment_version {Ω : Type*} [m : MeasurableSpace Ω]
    {M : Measure Ω} [IsProbabilityMeasure M] {F : Filtration ℝ m}
    (V : ℝ → Ω → ℝ) (d k : ℝ → ℝ) {t s T : ℝ} (ht : t ≤ s) (hs : s ≤ T)
    (hm : Martingale (fun u => (uplift (-k) t (min u T) / uplift (-d) t (min u T)) •
      V (min u T)) F M) (c : ℝ) :
    (uplift (-k) t s) • M[c • V s | F t] =ᵐ[M]
      fun ω => c * (uplift (-d) t s * V t ω) := by
  filter_upwards [discounted_price V d k ht hs hm,
    condExp_smul (μ := M) c (V s) (F t)] with ω h h'
  simp only [Pi.smul_apply, smul_eq_mul] at h h' ⊢
  rw [h', ← h]
  ring

/-- Apply the finite gains cutoff to continuous versions of discounted
conditional means. The measure on paths is Q. Equivalence transfers P-a.e.
equalities to Q. The terminal price is measured before the last payment. -/
theorem liquidation_from_cutoff {Ω : Type*} [m : MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ m} (hQP : Q ≪ P)
    (V : ℝ → Ω → ℝ) (L : Ω → ℝ) (d k r b : ℝ → ℝ) {t T : ℝ} (ht : t ≤ T)
    (hd : Continuous d) (hb : Continuous b)
    (hP : Martingale (fun u => (uplift (-k) t (min u T) / uplift (-d) t (min u T)) •
      V (min u T)) F P)
    (hQ : Martingale (fun u => (uplift (-r) t (min u T) / uplift (-d) t (min u T)) •
      V (min u T)) F Q)
    (p q : ℝ → Ω → ℝ)
    (hp : ∀ s ∈ Set.Icc t T, p s =ᵐ[P] (uplift (-k) t s) • P[V s | F t])
    (hq : ∀ s ∈ Set.Icc t T, q s =ᵐ[Q] (uplift (-r) t s) • Q[V s | F t])
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s => p s ω) ∧ Continuous (fun s => q s ω))
    (hcut : ∀ᵐ ω ∂Q, L ω = (∫ s in t..T, uplift b t s * (d s * q s ω)) +
        uplift b t T * q T ω) :
    ∀ᵐ ω ∂Q, L ω = multiple d b T t * V t ω ∧
      L ω = (∫ s in t..T, uplift b t s * (d s * p s ω)) + uplift b t T * p T ω := by
  obtain ⟨D, hD, hsub, hdense⟩ := TopologicalSpace.exists_countable_dense_subset (Set.Icc t T)
  have hall : ∀ᵐ ω ∂Q, ∀ s ∈ D, p s ω = q s ω ∧ q s ω = uplift (-d) t s * V t ω := by
    refine (ae_ball_iff hD).2 ?_
    intro s hs
    have hu := hsub hs
    have h₁ := (hp s hu).trans (discounted_price V d k hu.1 hu.2 hP)
    have h₂ := (hq s hu).trans (discounted_price V d r hu.1 hu.2 hQ)
    filter_upwards [hQP.ae_le h₁, h₂] with ω h₃ h₄
    exact ⟨h₃.trans h₄.symm, h₄⟩
  filter_upwards [hall, hc, hcut] with ω h hw hl
  have he : Set.EqOn (fun s => p s ω) (fun s => q s ω) D := fun s hs => (h s hs).1
  have he' := (he.closure hw.1 hw.2).mono hdense
  have hv : Set.EqOn (fun s => q s ω) (fun s => uplift (-d) t s * V t ω) D :=
    fun s hs => (h s hs).2
  have hu : Continuous (uplift (-d) t) :=
    continuous_iff_continuousAt.mpr fun s => (uplift_deriv hd.neg t s).continuousAt
  have hv' := (hv.closure hw.2 (hu.mul continuous_const)).mono hdense
  have hT := Set.right_mem_Icc.mpr ht
  have EQ (s : ℝ) (hs : s ∈ Set.Icc t T) : p s ω = q s ω := he' hs
  have EV (s : ℝ) (hs : s ∈ Set.Icc t T) : q s ω = uplift (-d) t s * V t ω := hv' hs
  constructor
  · rw [hl, multiple_formula hd hb, add_mul, ← intervalIntegral.integral_mul_const, EV T hT]
    have hm (s : ℝ) : uplift (b - d) t s = uplift b t s * uplift (-d) t s := by
      simp only [uplift, Pi.sub_apply, Pi.neg_apply, ← Real.exp_add,
        intervalIntegral.integral_sub (hb.intervalIntegrable t s) (hd.intervalIntegrable t s),
        intervalIntegral.integral_neg]
      rw [sub_eq_add_neg]
    rw [hm T, mul_assoc (uplift b t T)]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    dsimp only
    rw [EV s hs, hm s]
    ring
  · rw [hl, EQ T hT]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    dsimp only
    rw [EQ s hs]

/-- Nonnegative-time counterpart of `liquidation_from_cutoff`. The value
process and filtration use `ℝ≥0`; conditional-price versions and interval
integrals retain their natural real-time arguments. -/
theorem liquidation_from_cutoff_nnreal {Ω : Type*} [m : MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} (hQP : Q ≪ P)
    (V : ℝ≥0 → Ω → ℝ) (L : Ω → ℝ) (d k r b : ℝ → ℝ)
    {t T : ℝ≥0} (ht : t ≤ T) (hd : Continuous d) (hb : Continuous b)
    (hP : Martingale
      (fun u : ℝ≥0 =>
        (uplift (-k) (t : ℝ) ((min u T : ℝ≥0) : ℝ) /
          uplift (-d) (t : ℝ) ((min u T : ℝ≥0) : ℝ)) • V (min u T)) F P)
    (hQ : Martingale
      (fun u : ℝ≥0 =>
        (uplift (-r) (t : ℝ) ((min u T : ℝ≥0) : ℝ) /
          uplift (-d) (t : ℝ) ((min u T : ℝ≥0) : ℝ)) • V (min u T)) F Q)
    (p q : ℝ → Ω → ℝ)
    (hp : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ),
      p s =ᵐ[P] (uplift (-k) (t : ℝ) s) • P[V s.toNNReal | F t])
    (hq : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ),
      q s =ᵐ[Q] (uplift (-r) (t : ℝ) s) • Q[V s.toNNReal | F t])
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s => p s ω) ∧ Continuous (fun s => q s ω))
    (hcut : ∀ᵐ ω ∂Q, L ω =
      (∫ s in (t : ℝ)..(T : ℝ), uplift b (t : ℝ) s * (d s * q s ω)) +
        uplift b (t : ℝ) (T : ℝ) * q T ω) :
    ∀ᵐ ω ∂Q, L ω = multiple d b (T : ℝ) (t : ℝ) * V t ω ∧
      L ω =
        (∫ s in (t : ℝ)..(T : ℝ), uplift b (t : ℝ) s * (d s * p s ω)) +
          uplift b (t : ℝ) (T : ℝ) * p T ω := by
  obtain ⟨D, hD, hsub, hdense⟩ :=
    TopologicalSpace.exists_countable_dense_subset (Set.Icc (t : ℝ) (T : ℝ))
  have hall : ∀ᵐ ω ∂Q, ∀ s ∈ D,
      p s ω = q s ω ∧ q s ω = uplift (-d) (t : ℝ) s * V t ω := by
    refine (ae_ball_iff hD).2 ?_
    intro s hs
    have hu := hsub hs
    have hs0 : 0 ≤ s := t.coe_nonneg.trans hu.1
    have hts : t ≤ s.toNNReal := by
      change (t : ℝ) ≤ (s.toNNReal : ℝ)
      rw [Real.coe_toNNReal _ hs0]
      exact hu.1
    have hsT : s.toNNReal ≤ T :=
      Real.toNNReal_le_iff_le_coe.mpr hu.2
    have hp' : p s =ᵐ[P]
        (uplift (-k) (t : ℝ) (s.toNNReal : ℝ)) • P[V s.toNNReal | F t] := by
      simpa only [Real.coe_toNNReal _ hs0] using hp s hu
    have hq' : q s =ᵐ[Q]
        (uplift (-r) (t : ℝ) (s.toNNReal : ℝ)) • Q[V s.toNNReal | F t] := by
      simpa only [Real.coe_toNNReal _ hs0] using hq s hu
    have h₁ := hp'.trans
      (discounted_price_nnreal (M := P) (F := F) V d k hts hsT hP)
    have h₂ := hq'.trans
      (discounted_price_nnreal (M := Q) (F := F) V d r hts hsT hQ)
    filter_upwards [hQP.ae_le h₁, h₂] with ω h₃ h₄
    have h₄' : q s ω = uplift (-d) (t : ℝ) s * V t ω := by
      simpa only [Pi.smul_apply, smul_eq_mul, Real.coe_toNNReal _ hs0] using h₄
    exact ⟨h₃.trans h₄.symm, h₄'⟩
  filter_upwards [hall, hc, hcut] with ω h hw hl
  have he : Set.EqOn (fun s => p s ω) (fun s => q s ω) D :=
    fun s hs => (h s hs).1
  have he' := (he.closure hw.1 hw.2).mono hdense
  have hv : Set.EqOn (fun s => q s ω)
      (fun s => uplift (-d) (t : ℝ) s * V t ω) D :=
    fun s hs => (h s hs).2
  have hu : Continuous (uplift (-d) (t : ℝ)) :=
    continuous_iff_continuousAt.mpr fun s =>
      (uplift_deriv hd.neg (t : ℝ) s).continuousAt
  have hv' := (hv.closure hw.2 (hu.mul continuous_const)).mono hdense
  have hT : (T : ℝ) ∈ Set.Icc (t : ℝ) (T : ℝ) :=
    Set.right_mem_Icc.mpr (show (t : ℝ) ≤ (T : ℝ) from ht)
  have EQ (s : ℝ) (hs : s ∈ Set.Icc (t : ℝ) (T : ℝ)) :
      p s ω = q s ω := he' hs
  have EV (s : ℝ) (hs : s ∈ Set.Icc (t : ℝ) (T : ℝ)) :
      q s ω = uplift (-d) (t : ℝ) s * V t ω := hv' hs
  constructor
  · rw [hl, multiple_formula hd hb, add_mul, ← intervalIntegral.integral_mul_const,
      EV (T : ℝ) hT]
    have hm (s : ℝ) :
        uplift (b - d) (t : ℝ) s =
          uplift b (t : ℝ) s * uplift (-d) (t : ℝ) s := by
      simp only [uplift, Pi.sub_apply, Pi.neg_apply, ← Real.exp_add,
        intervalIntegral.integral_sub (hb.intervalIntegrable _ _)
          (hd.intervalIntegrable _ _), intervalIntegral.integral_neg]
      rw [sub_eq_add_neg]
    rw [hm (T : ℝ), mul_assoc (uplift b (t : ℝ) (T : ℝ))]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (show (t : ℝ) ≤ (T : ℝ) from ht)] at hs
    dsimp only
    rw [EV s hs, hm s]
    ring
  · rw [hl, EQ (T : ℝ) hT]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (show (t : ℝ) ≤ (T : ℝ) from ht)] at hs
    dsimp only
    rw [EQ s hs]


/-- Conditional corollary of `liquidation_from_cutoff` for the same unlevered
value process under P and Q. In particular, `hcut` is the adjusted Q-cutoff
valuation identity supplied as a hypothesis; this theorem does not derive it
from an EMM for discounted gains or primitive price dynamics. -/
theorem finite_liquidation_common_market
    {Ω : Type*} [m : MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ m} (hQP : Q ≪ P)
    (V : ℝ → Ω → ℝ) (L : Ω → ℝ) (d k r b : ℝ → ℝ) {t T : ℝ} (ht : t ≤ T)
    (hd : Continuous d) (hb : Continuous b)
    (hP : Martingale (fun u => (uplift (-k) t (min u T) / uplift (-d) t (min u T)) •
      V (min u T)) F P)
    (hQ : Martingale (fun u => (uplift (-r) t (min u T) / uplift (-d) t (min u T)) •
      V (min u T)) F Q)
    (p q : ℝ → Ω → ℝ)
    (hp : ∀ s ∈ Set.Icc t T, p s =ᵐ[P] (uplift (-k) t s) • P[V s | F t])
    (hq : ∀ s ∈ Set.Icc t T, q s =ᵐ[Q] (uplift (-r) t s) • Q[V s | F t])
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s => p s ω) ∧ Continuous (fun s => q s ω))
    (hcut : ∀ᵐ ω ∂Q, L ω = (∫ s in t..T, uplift b t s * (d s * q s ω)) +
      uplift b t T * q T ω) :
    ∀ᵐ ω ∂Q, L ω = multiple d b T t * V t ω ∧
      L ω = (∫ s in t..T, uplift b t s * (d s * p s ω)) + uplift b t T * p T ω :=
  liquidation_from_cutoff hQP V L d k r b ht hd hb hP hQ p q hp hq hc hcut

/-- Derive the adjusted Q-cutoff from an EMM for date-zero discounted gains,
then apply the finite-liquidation result. `hA` says cumulative discounted
payments are the integral of the unlevered payout plus the interest tax
saving on the discounted levered value. The common pre-distribution terminal
payment is `hterminal`. All identities are for one fixed `t`; no process-level
proportionality is asserted. -/
theorem finite_liquidation_from_gains
    {Ω : Type*} [m : MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ m}
    (V L A : ℝ → Ω → ℝ) (d k r b : ℝ → ℝ) {t T : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ T)
    (hd : Continuous d) (hb : Continuous b) (hr : Continuous r)
    (hQgain : IsEMM F P
      (fun s => uplift (-r) 0 s • L s + A s) T Q)
    (ha : StronglyMeasurable[F t] (A t)) (hi : Integrable (A t) Q)
    (hA : ∀ s ω, A s ω = ∫ z in (0 : ℝ)..s,
      uplift (-r) 0 z * (d z * V z ω) +
        b z * (uplift (-r) 0 z * L z ω))
    (hpath : ∀ ω, IntervalIntegrable
      (fun z => uplift (-r) 0 z * (d z * V z ω) +
        b z * (uplift (-r) 0 z * L z ω)) volume 0 T)
    (hintegrable : ∀ s ∈ Set.Icc t T,
      Integrable (fun ω => uplift (-r) 0 s * (d s * V s ω)) Q ∧
      Integrable (fun ω => uplift (-r) 0 s * L s ω) Q)
    (y : ℝ → Ω → ℝ)
    (hy : ∀ s ∈ Set.Icc t T,
      y s =ᵐ[Q] Q[uplift (-r) 0 s • L s | F t])
    (hcy : ∀ᵐ ω ∂Q, Continuous (fun s => y s ω))
    (p q : ℝ → Ω → ℝ)
    (hp : ∀ s ∈ Set.Icc t T,
      p s =ᵐ[P] (uplift (-k) t s) • P[V s | F t])
    (hq : ∀ s ∈ Set.Icc t T,
      q s =ᵐ[Q] (uplift (-r) t s) • Q[V s | F t])
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s => p s ω) ∧ Continuous (fun s => q s ω))
    (hterminal : L T =ᵐ[Q] V T)
    (hf : ∀ u ∈ Set.Icc t T,
      let ν := volume.restrict (Set.Ioc t u)
      Integrable (fun ω => ∫ s,
        uplift (-r) 0 s * (d s * V s ω) +
          b s * (uplift (-r) 0 s * L s ω) ∂ν) Q ∧
      Integrable (fun ω => ∫ s,
        uplift (-r) 0 t * (d s * q s ω) + b s * y s ω ∂ν) Q ∧
      AEStronglyMeasurable[F t] (fun ω => ∫ s,
        uplift (-r) 0 t * (d s * q s ω) + b s * y s ω ∂ν) Q ∧
      ∀ B, MeasurableSet[F t] B →
        Integrable (fun z : Ω × ℝ =>
          uplift (-r) 0 z.2 * (d z.2 * V z.2 z.1) +
            b z.2 * (uplift (-r) 0 z.2 * L z.2 z.1))
          ((Q.restrict B).prod ν) ∧
        Integrable (fun z : Ω × ℝ =>
          uplift (-r) 0 t * (d z.2 * q z.2 z.1) + b z.2 * y z.2 z.1)
          ((Q.restrict B).prod ν))
    (hP : Martingale (fun u =>
      (uplift (-k) t (min u T) / uplift (-d) t (min u T)) •
        V (min u T)) F P)
    (hQwealth : Martingale (fun u =>
      (uplift (-r) t (min u T) / uplift (-d) t (min u T)) •
        V (min u T)) F Q)
    : ∀ᵐ ω ∂Q, L t ω = multiple d b T t * V t ω ∧
      L t ω =
        (∫ s in t..T, uplift b t s * (d s * p s ω)) +
          uplift b t T * p T ω := by
  let x : ℝ → Ω → ℝ := fun s ω =>
    uplift (-r) 0 s * (d s * V s ω)
  let v : ℝ → Ω → ℝ := fun s ω => uplift (-r) 0 s * L s ω
  let qx : ℝ → Ω → ℝ := fun s ω =>
    uplift (-r) 0 t * (d s * q s ω)
  have hsplit (s : ℝ) :
      uplift (-r) 0 s = uplift (-r) 0 t * uplift (-r) t s := by
    unfold uplift
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hr.neg).intervalIntegrable 0 t) ((hr.neg).intervalIntegrable t s),
      Real.exp_add]
  have hqflow (s : ℝ) (hs : s ∈ Set.Icc t T) :
      qx s =ᵐ[Q] Q[x s | F t] := by
    have hx : x s = (uplift (-r) 0 s * d s) • V s := by
      funext ω
      simp only [x, Pi.smul_apply, smul_eq_mul]
      ring
    have hce :
        Q[x s | F t] =ᵐ[Q]
          fun ω => (uplift (-r) 0 s * d s) • Q[V s | F t] ω := by
      rw [hx]
      exact condExp_smul (μ := Q) (uplift (-r) 0 s * d s) (V s) (F t)
    filter_upwards [hce, hq s hs] with ω hceω hqω
    have hqω' : q s ω = uplift (-r) t s • Q[V s | F t] ω := hqω
    change uplift (-r) 0 t * (d s * q s ω) = Q[x s | F t] ω
    rw [hceω, hqω', hsplit s]
    simp only [smul_eq_mul]
    ring
  have hcontqx : ∀ᵐ ω ∂Q, Continuous (fun s => qx s ω) := by
    filter_upwards [hc] with ω hω
    exact continuous_const.mul (hd.mul hω.2)
  have hcont : ∀ᵐ ω ∂Q,
      Continuous (fun s => qx s ω) ∧ Continuous (fun s => y s ω) :=
    hcontqx.and hcy
  have hA' : ∀ s ω, A s ω = ∫ z in (0 : ℝ)..s, x z ω + b z * v z ω := by
    intro s ω
    simpa [x, v] using hA s ω
  have hpath' : ∀ ω, IntervalIntegrable
      (fun z => x z ω + b z * v z ω) volume 0 T := by
    intro ω
    simpa [x, v] using hpath ω
  have hs : ∀ s ∈ Set.Icc t T,
      Integrable (x s) Q ∧ Integrable (v s) Q ∧
        qx s =ᵐ[Q] Q[x s | F t] ∧ y s =ᵐ[Q] Q[v s | F t] := by
    intro s hs
    exact ⟨(hintegrable s hs).1, (hintegrable s hs).2, hqflow s hs, hy s hs⟩
  have hcut₀ := MathFinLib.DCF.Continuous.tcf_from_gains_real ht0 ht
    (by convert hQgain using 1)
    ha hi x qx y b hb hcont hA' hpath' hs hf
  have hterminalCond :
      Q[v T | F t] =ᵐ[Q]
        fun ω => uplift (-r) 0 T • Q[V T | F t] ω := by
    have hprice : v T =ᵐ[Q] fun ω => uplift (-r) 0 T * V T ω := by
      filter_upwards [hterminal] with ω hω
      simp only [v, hω]
    exact (condExp_congr_ae (m := F t) hprice).trans
      (condExp_smul (μ := Q) (uplift (-r) 0 T) (V T) (F t))
  have hterminalQ :
      Q[v T | F t] =ᵐ[Q] fun ω => uplift (-r) 0 t * q T ω := by
    filter_upwards [hterminalCond, hq T ⟨ht, le_rfl⟩] with ω hce hqT
    rw [hce, hqT, hsplit T]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hIntegral (ω : Ω) :
      (∫ s in t..T, uplift b t s * qx s ω) =
        uplift (-r) 0 t *
          (∫ s in t..T, uplift b t s * (d s * q s ω)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [qx]
    ring
  have hcut : ∀ᵐ ω ∂Q, L t ω =
      (∫ s in t..T, uplift b t s * (d s * q s ω)) +
        uplift b t T * q T ω := by
    have hDne : uplift (-r) 0 t ≠ 0 := (Real.exp_pos _).ne'
    filter_upwards [hcut₀, hterminalQ] with ω hcutω htermω
    have hcutω' := hcutω
    rw [hIntegral ω, htermω] at hcutω'
    have hscaled :
        uplift (-r) 0 t * L t ω =
          uplift (-r) 0 t *
            ((∫ s in t..T, uplift b t s * (d s * q s ω)) +
              uplift b t T * q T ω) := by
      calc
        uplift (-r) 0 t * L t ω =
            uplift (-r) 0 t * (∫ s in t..T, uplift b t s * (d s * q s ω)) +
              uplift b t T * (uplift (-r) 0 t * q T ω) := hcutω'
        _ = _ := by ring
    exact mul_left_cancel₀ hDne hscaled
  exact finite_liquidation_common_market hQgain.ac V (L t) d k r b ht hd hb
    hP hQwealth p q hp hq hc hcut

set_option maxHeartbeats 1000000 in
/-- Nonnegative-time gains-to-liquidation theorem. The same Q is assumed to
be an equivalent martingale measure for the discounted gains of both firms.
The remaining P/Q reinvested-wealth martingales are explicit hypotheses; in
the constant-coefficient Brownian unlevered model, the P-side and Q-side
results in `ConstantCoefficientP.lean` discharge the unlevered instances.
Real-valued conditional versions and time integrals are retained. -/
theorem finite_liquidation_from_gains_nnreal
    {Ω : Type*} [m : MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m}
    (V L A_U A_L : ℝ≥0 → Ω → ℝ) (μ d r τ l : ℝ)
    {t T : ℝ≥0} (ht : t ≤ T)
    (hQmarket :
      IsEMM F P
        (MathFinLib.DCF.Continuous.gains
          (fun s => uplift (-(fun _ : ℝ => r)) 0 (s : ℝ) • V s) A_U) T Q ∧
      IsEMM F P
        (MathFinLib.DCF.Continuous.gains
          (fun s => uplift (-(fun _ : ℝ => r)) 0 (s : ℝ) • L s) A_L) T Q)
    (hA_U : ∀ s ω, A_U s ω =
      ∫ z in (0 : ℝ)..(s : ℝ),
        uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) *
          (d * V z.toNNReal ω))
    (hQvalueAdapt : ∀ s ≤ T, StronglyMeasurable[F s] (V s))
    (hQvalueInt : ∀ s ≤ T, Integrable
      (fun ω => Real.exp (-r * (s : ℝ)) * V s ω) Q)
    (hQpaymentsAdapt : ∀ s ≤ T, StronglyMeasurable[F s] (A_U s))
    (hQpaymentsInt : ∀ s ≤ T, Integrable (A_U s) Q)
    (hQflowPath : ∀ s u, s ≤ u → u ≤ T → ∀ ω,
      IntervalIntegrable
        (fun z => Real.exp (-r * z) * (d * V z.toNNReal ω))
        volume (s : ℝ) (u : ℝ))
    (hQflowInt : ∀ s u, s ≤ u → u ≤ T →
      Integrable (fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-r * z) * (d * V z.toNNReal ω)) Q)
    (hQconditionalFubini : ∀ s u (hsu : s ≤ u) (huT : u ≤ T),
      Q[(fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-r * z) * (d * V z.toNNReal ω)) | F s] =ᵐ[Q]
        fun ω => ∫ z in (s : ℝ)..(u : ℝ),
          d * (condExp (F s) Q
            (fun ω => Real.exp (-r * z) * V z.toNNReal ω) ω))
    (hQconditionalMeanContinuous : ∀ s ≤ T, ∀ᵐ ω ∂Q,
      Continuous (fun z => condExp (F s) Q
        (fun ω => Real.exp (-r * z) * V z.toNNReal ω) ω))
    (ha : StronglyMeasurable[F t] (A_L t)) (hi : Integrable (A_L t) Q)
    (hA : ∀ s ω, A_L s ω =
      ∫ z in (0 : ℝ)..(s : ℝ),
        uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) *
            (d * V z.toNNReal ω) +
          τ * r * l *
            (uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) *
              L z.toNNReal ω))
    (hpath : ∀ ω, IntervalIntegrable
      (fun z => uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) *
          (d * V z.toNNReal ω) +
        τ * r * l *
          (uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) *
            L z.toNNReal ω))
      volume 0 (T : ℝ))
    (hintegrable : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ),
      Integrable (fun ω =>
        uplift (-(fun _ : ℝ => r)) 0 (s.toNNReal : ℝ) *
          (d * V s.toNNReal ω)) Q ∧
      Integrable (fun ω =>
        uplift (-(fun _ : ℝ => r)) 0 (s.toNNReal : ℝ) *
          L s.toNNReal ω) Q)
    (y : ℝ → Ω → ℝ)
    (hy : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ),
      y s =ᵐ[Q] Q[uplift (-(fun _ : ℝ => r)) 0 s • L s.toNNReal | F t])
    (hcy : ∀ᵐ ω ∂Q, Continuous (fun s => y s ω))
    (p q : ℝ → Ω → ℝ)
    (hp : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ),
      p s =ᵐ[P] P[V s.toNNReal | F t])
    (hq : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ),
      q s =ᵐ[Q] (uplift (-(fun _ : ℝ => r)) (t : ℝ) s) •
        Q[V s.toNNReal | F t])
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s => p s ω) ∧ Continuous (fun s => q s ω))
    (hterminal : L T =ᵐ[Q] V T)
    (hf : ∀ u ∈ Set.Icc (t : ℝ) (T : ℝ),
      let ν := volume.restrict (Set.Ioc (t : ℝ) u)
      Integrable (fun ω => ∫ s,
        uplift (-(fun _ : ℝ => r)) 0 (s.toNNReal : ℝ) *
            (d * V s.toNNReal ω) +
          τ * r * l *
            (uplift (-(fun _ : ℝ => r)) 0 (s.toNNReal : ℝ) *
              L s.toNNReal ω) ∂ν) Q ∧
      Integrable (fun ω => ∫ s,
        uplift (-(fun _ : ℝ => r)) 0 (t : ℝ) * (d * q s ω) +
          τ * r * l * y s ω ∂ν) Q ∧
      AEStronglyMeasurable[F t] (fun ω => ∫ s,
        uplift (-(fun _ : ℝ => r)) 0 (t : ℝ) * (d * q s ω) +
          τ * r * l * y s ω ∂ν) Q ∧
      ∀ B, MeasurableSet[F t] B →
        Integrable (fun z : Ω × ℝ =>
          uplift (-(fun _ : ℝ => r)) 0 (z.2.toNNReal : ℝ) *
              (d * V z.2.toNNReal z.1) +
            τ * r * l * (uplift (-(fun _ : ℝ => r)) 0
              (z.2.toNNReal : ℝ) * L z.2.toNNReal z.1))
          ((Q.restrict B).prod ν) ∧
        Integrable (fun z : Ω × ℝ =>
          uplift (-(fun _ : ℝ => r)) 0 (t : ℝ) * (d * q z.2 z.1) +
            τ * r * l * y z.2 z.1)
          ((Q.restrict B).prod ν))
    (hP : Martingale
      (fun u : ℝ≥0 =>
        (uplift (-(unleveredCost (fun _ : ℝ => μ) (fun _ : ℝ => d)))
            (t : ℝ) ((min u T : ℝ≥0) : ℝ) /
          uplift (-(fun _ : ℝ => d)) (t : ℝ) ((min u T : ℝ≥0) : ℝ)) •
          V (min u T)) F P)
    :
    ∀ᵐ ω ∂Q,
      L t ω = multiple (fun _ : ℝ => d) (fun _ : ℝ => τ * r * l)
        (T : ℝ) (t : ℝ) * V t ω ∧
      L t ω =
        (∫ s in (t : ℝ)..(T : ℝ),
          Real.exp (-((μ + d) - τ * r * l) * (s - (t : ℝ))) *
            (d * p s ω)) +
          Real.exp (-((μ + d) - τ * r * l) * ((T : ℝ) - (t : ℝ))) *
            p (T : ℝ) ω := by
  let rfun : ℝ → ℝ := fun _ => r
  let dfun : ℝ → ℝ := fun _ => d
  let kfun : ℝ → ℝ :=
    unleveredCost (fun _ : ℝ => μ) (fun _ : ℝ => d)
  let bfun : ℝ → ℝ := fun _ => τ * r * l
  let pdisc : ℝ → Ω → ℝ := fun s ω => uplift (-kfun) (t : ℝ) s * p s ω
  let x : ℝ → Ω → ℝ := fun s ω =>
    uplift (-rfun) 0 (s.toNNReal : ℝ) * (d * V s.toNNReal ω)
  let v : ℝ≥0 → Ω → ℝ := fun s ω => uplift (-rfun) 0 (s : ℝ) * L s ω
  let qx : ℝ → Ω → ℝ := fun s ω =>
    uplift (-rfun) 0 (t : ℝ) * (d * q s ω)
  have hconstExp (c t s : ℝ) :
      uplift (-(fun _ : ℝ => c)) t s = Real.exp (-c * (s - t)) := by
    unfold uplift
    simp only [Pi.neg_apply]
    rw [intervalIntegral.integral_const]
    congr 1
    ring
  have hA_U_form (s : ℝ≥0) (ω : Ω) :
      A_U s ω = ∫ z in (0 : ℝ)..(s : ℝ),
        Real.exp (-r * z) * (d * V z.toNNReal ω) := by
    rw [hA_U s ω]
    apply intervalIntegral.integral_congr
    intro z hz
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := NNReal.coe_nonneg s
    have hz0 : 0 ≤ z := by
      rw [Set.uIcc_of_le hs0] at hz
      exact hz.1
    change uplift (-(fun _ : ℝ => r)) 0 (z.toNNReal : ℝ) *
        (d * V z.toNNReal ω) =
      Real.exp (-r * z) * (d * V z.toNNReal ω)
    rw [Real.coe_toNNReal _ hz0]
    have hExp : uplift (-(fun _ : ℝ => r)) 0 z = Real.exp (-r * z) := by
      simpa only [sub_zero] using hconstExp r 0 z
    rw [hExp]
  have hQpaymentsIncrement : ∀ s u, s ≤ u → u ≤ T →
      A_U u =ᵐ[Q] fun ω => A_U s ω +
        ∫ z in (s : ℝ)..(u : ℝ),
          Real.exp (-r * z) * (d * V z.toNNReal ω) := by
    intro s u hsu huT
    apply Filter.Eventually.of_forall
    intro ω
    have h0s := hQflowPath 0 s bot_le (hsu.trans huT) ω
    have hsuPath := hQflowPath s u hsu huT ω
    change A_U u ω = A_U s ω +
      ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-r * z) * (d * V z.toNNReal ω)
    rw [hA_U_form u ω, hA_U_form s ω]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h0s hsuPath
    simpa using hsplit.symm
  have hGeq (u : ℝ≥0) :
      MathFinLib.DCF.Continuous.gains
          (fun s => uplift (-(fun _ : ℝ => r)) 0 (s : ℝ) • V s) A_U
          (min u T) =
        (fun ω => Real.exp (-r * ((min u T : ℝ≥0) : ℝ)) * V (min u T) ω +
            A_U (min u T) ω) := by
    funext ω
    change uplift (-(fun _ : ℝ => r)) 0 ((min u T : ℝ≥0) : ℝ) *
        V (min u T) ω + A_U (min u T) ω =
      Real.exp (-r * ((min u T : ℝ≥0) : ℝ)) *
        V (min u T) ω + A_U (min u T) ω
    rw [hconstExp r 0 ((min u T : ℝ≥0) : ℝ)]
    congr 1
    ring
  have hGadapt : ∀ u,
      StronglyMeasurable[F u]
        (fun ω => Real.exp (-r * ((min u T : ℝ≥0) : ℝ)) *
          V (min u T) ω + A_U (min u T) ω) := by
    intro u
    rw [← hGeq u]
    exact hQmarket.1.martingale.stronglyMeasurable u
  have hQmarketExp : IsEMM F P
      (fun u ω => Real.exp (-r * (u : ℝ)) * V u ω + A_U u ω) T Q := by
    refine ⟨hQmarket.1.toIsEquivProbMeasure, ?_⟩
    have hmart := hQmarket.1.martingale.congr hGadapt
      (fun u => Filter.Eventually.of_forall fun ω =>
        congrArg (fun f => f ω) (hGeq u))
    exact hmart
  have hQwealthGlobal := discounted_gains_reinvested_martingale
    V A_U r d hQmarketExp hQvalueAdapt hQvalueInt hQpaymentsAdapt hQpaymentsInt
    hQpaymentsIncrement hQflowInt hQconditionalFubini hQconditionalMeanContinuous
  have hQwealth : Martingale
      (fun u : ℝ≥0 =>
        (uplift (-(fun _ : ℝ => r)) (t : ℝ) ((min u T : ℝ≥0) : ℝ) /
          uplift (-(fun _ : ℝ => d)) (t : ℝ) ((min u T : ℝ≥0) : ℝ)) •
          V (min u T)) F Q := by
    have hscale := hQwealthGlobal.smul (Real.exp ((r - d) * (t : ℝ)))
    convert hscale using 1
    funext u ω
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hconstExp r (t : ℝ) ((min u T : ℝ≥0) : ℝ),
      hconstExp d (t : ℝ) ((min u T : ℝ≥0) : ℝ)]
    have hratio :
        Real.exp (-r * (((min u T : ℝ≥0) : ℝ) - (t : ℝ))) /
          Real.exp (-d * (((min u T : ℝ≥0) : ℝ) - (t : ℝ))) =
        Real.exp ((r - d) * (t : ℝ)) *
          Real.exp (-(r - d) * ((min u T : ℝ≥0) : ℝ)) := by
      rw [← Real.exp_sub, ← Real.exp_add]
      congr 1
      ring
    rw [hratio]
    ring
  have hsplit (s : ℝ) :
      uplift (-rfun) 0 s =
        uplift (-rfun) 0 (t : ℝ) * uplift (-rfun) (t : ℝ) s := by
    unfold uplift
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_const.neg : Continuous (-rfun)).intervalIntegrable 0 (t : ℝ))
      ((continuous_const.neg : Continuous (-rfun)).intervalIntegrable (t : ℝ) s),
      Real.exp_add]
  have hqflow (s : ℝ) (hs : s ∈ Set.Icc (t : ℝ) (T : ℝ)) :
      qx s =ᵐ[Q] Q[x s | F t] := by
    have hs0 : 0 ≤ s := t.coe_nonneg.trans hs.1
    have hx : x s = (uplift (-rfun) 0 s * d) • V s.toNNReal := by
      funext ω
      simp only [x, Pi.smul_apply, smul_eq_mul]
      rw [Real.coe_toNNReal _ hs0]
      ring
    have hce : Q[x s | F t] =ᵐ[Q]
        fun ω => (uplift (-rfun) 0 s * d) • Q[V s.toNNReal | F t] ω := by
      rw [hx]
      exact condExp_smul (μ := Q) (uplift (-rfun) 0 s * d)
        (V s.toNNReal) (F t)
    filter_upwards [hce, hq s hs] with ω hceω hqω
    change uplift (-rfun) 0 (t : ℝ) * (d * q s ω) =
      Q[x s | F t] ω
    rw [hceω, hqω, hsplit s]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have huK : Continuous (uplift (-kfun) (t : ℝ)) :=
    continuous_iff_continuousAt.mpr fun s =>
      (uplift_deriv (continuous_const.neg : Continuous (-kfun)) (t : ℝ) s).continuousAt
  have hcontqx : ∀ᵐ ω ∂Q, Continuous (fun s => qx s ω) := by
    filter_upwards [hc] with ω hω
    exact continuous_const.mul (continuous_const.mul hω.2)
  have hcont : ∀ᵐ ω ∂Q,
      Continuous (fun s => qx s ω) ∧ Continuous (fun s => y s ω) :=
    hcontqx.and hcy
  have hA' : ∀ s : ℝ≥0, ∀ ω,
      A_L s ω = ∫ z in (0 : ℝ)..(s : ℝ),
        x z ω + bfun z * v z.toNNReal ω := by
    intro s ω
    exact hA s ω
  have hpath' : ∀ ω, IntervalIntegrable
      (fun z => x z ω + bfun z * v z.toNNReal ω) volume 0 (T : ℝ) := by
    intro ω
    exact hpath ω
  have hs : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ),
      Integrable (x s) Q ∧ Integrable (v s.toNNReal) Q ∧
        qx s =ᵐ[Q] Q[x s | F t] ∧
        y s =ᵐ[Q] Q[v s.toNNReal | F t] := by
    intro s hs
    have hs0 : 0 ≤ s := t.coe_nonneg.trans hs.1
    have hxs : Integrable (x s) Q := by
      exact (hintegrable s hs).1
    have hvs : Integrable (v s.toNNReal) Q := by
      simpa only [v, rfun, Real.coe_toNNReal _ hs0] using
        (hintegrable s hs).2
    have hys : y s =ᵐ[Q] Q[v s.toNNReal | F t] := by
      have hv : v s.toNNReal = uplift (-rfun) 0 s • L s.toNNReal := by
        funext ω
        simp only [v, rfun, Pi.smul_apply, smul_eq_mul]
        rw [Real.coe_toNNReal _ hs0]
      rw [hv]
      exact hy s hs
    exact ⟨hxs, hvs, hqflow s hs, hys⟩
  have hcut₀ : ∀ᵐ ω ∂Q,
      v t ω = (∫ s in (t : ℝ)..(T : ℝ), uplift bfun (t : ℝ) s * qx s ω) +
        uplift bfun (t : ℝ) (T : ℝ) * Q[v T | F t] ω :=
    MathFinLib.DCF.Continuous.tcf_from_gains
      (v := v) (A := A_L) (P := P) (Q := Q) (F := F)
      (t := t) (T := T) ht hQmarket.2 ha hi x qx y bfun continuous_const
      hcont hA' hpath' hs hf
  have hterminalCond :
      Q[v T | F t] =ᵐ[Q]
        fun ω => uplift (-rfun) 0 (T : ℝ) • Q[V T | F t] ω := by
    have hprice : v T =ᵐ[Q] fun ω => uplift (-rfun) 0 (T : ℝ) * V T ω := by
      filter_upwards [hterminal] with ω hω
      simp only [v, hω]
    exact (condExp_congr_ae (m := F t) hprice).trans
      (condExp_smul (μ := Q) (uplift (-rfun) 0 (T : ℝ)) (V T) (F t))
  have hterminalQ :
      Q[v T | F t] =ᵐ[Q]
        fun ω => uplift (-rfun) 0 (t : ℝ) * q (T : ℝ) ω := by
    have hTto : (T : ℝ).toNNReal = T := by simp
    filter_upwards [hterminalCond, hq (T : ℝ)
      (Set.right_mem_Icc.mpr (show (t : ℝ) ≤ (T : ℝ) from ht))] with
      ω hce hqT
    rw [hTto] at hqT
    rw [hce, hqT, hsplit (T : ℝ)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hIntegral (ω : Ω) :
      (∫ s in (t : ℝ)..(T : ℝ), uplift bfun (t : ℝ) s * qx s ω) =
        uplift (-rfun) 0 (t : ℝ) *
          (∫ s in (t : ℝ)..(T : ℝ),
            uplift bfun (t : ℝ) s * (d * q s ω)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [qx]
    ring
  have hcut : ∀ᵐ ω ∂Q,
      L t ω =
        (∫ s in (t : ℝ)..(T : ℝ),
          uplift bfun (t : ℝ) s * (d * q s ω)) +
          uplift bfun (t : ℝ) (T : ℝ) * q (T : ℝ) ω := by
    have hDne : uplift (-rfun) 0 (t : ℝ) ≠ 0 := (Real.exp_pos _).ne'
    filter_upwards [hcut₀, hterminalQ] with ω hcutω htermω
    have hcutω' := hcutω
    rw [hIntegral ω, htermω] at hcutω'
    have hscaled :
        uplift (-rfun) 0 (t : ℝ) * L t ω =
          uplift (-rfun) 0 (t : ℝ) *
            ((∫ s in (t : ℝ)..(T : ℝ),
              uplift bfun (t : ℝ) s * (d * q s ω)) +
              uplift bfun (t : ℝ) (T : ℝ) * q (T : ℝ) ω) := by
      calc
        uplift (-rfun) 0 (t : ℝ) * L t ω =
            uplift (-rfun) 0 (t : ℝ) *
              (∫ s in (t : ℝ)..(T : ℝ),
                uplift bfun (t : ℝ) s * (d * q s ω)) +
              uplift bfun (t : ℝ) (T : ℝ) *
                (uplift (-rfun) 0 (t : ℝ) * q (T : ℝ) ω) := hcutω'
        _ = _ := by ring
    exact mul_left_cancel₀ hDne hscaled
  have hpdisc : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ),
      pdisc s =ᵐ[P] (uplift (-kfun) (t : ℝ) s) • P[V s.toNNReal | F t] := by
    intro s hs
    filter_upwards [hp s hs] with ω hω
    simp only [pdisc, Pi.smul_apply, smul_eq_mul, hω]
  have hcdisc : ∀ᵐ ω ∂Q,
      Continuous (fun s => pdisc s ω) ∧ Continuous (fun s => q s ω) := by
    filter_upwards [hc] with ω hω
    exact ⟨huK.mul hω.1, hω.2⟩
  have hout := liquidation_from_cutoff_nnreal hQmarket.1.ac V (L t)
    dfun kfun rfun bfun ht continuous_const continuous_const hP hQwealth
    pdisc q hpdisc hq hcdisc hcut
  have hprod (s : ℝ) :
      uplift bfun (t : ℝ) s * uplift (-kfun) (t : ℝ) s =
        Real.exp (-((μ + d) - τ * r * l) * (s - (t : ℝ))) := by
    simp only [uplift, bfun, kfun, unleveredCost, Pi.neg_apply,
      intervalIntegral.integral_const, smul_eq_mul, ← Real.exp_add]
    congr 1
    ring
  filter_upwards [hout] with ω ⟨hvalue, hpayout⟩
  refine ⟨hvalue, ?_⟩
  rw [hpayout]
  congr 1
  · apply intervalIntegral.integral_congr
    intro s _
    calc
      uplift bfun (t : ℝ) s * (dfun s * pdisc s ω) =
          (uplift bfun (t : ℝ) s * uplift (-kfun) (t : ℝ) s) *
            (d * p s ω) := by
              simp only [dfun, pdisc]
              ring
      _ = Real.exp (-((μ + d) - τ * r * l) * (s - (t : ℝ))) *
          (d * p s ω) := by rw [hprod s]
  · calc
      uplift bfun (t : ℝ) (T : ℝ) * pdisc (T : ℝ) ω =
          (uplift bfun (t : ℝ) (T : ℝ) *
            uplift (-kfun) (t : ℝ) (T : ℝ)) * p (T : ℝ) ω := by
              simp only [pdisc]
              ring
      _ = Real.exp (-((μ + d) - τ * r * l) * ((T : ℝ) - (t : ℝ))) *
          p (T : ℝ) ω := by
            rw [hprod (T : ℝ)]

#print axioms MathFinLib.DCF.ContinuousTCF.finite_liquidation_from_gains
#print axioms MathFinLib.DCF.ContinuousTCF.discounted_price_nnreal
#print axioms MathFinLib.DCF.ContinuousTCF.liquidation_from_cutoff_nnreal
#print axioms MathFinLib.DCF.ContinuousTCF.finite_liquidation_from_gains_nnreal

end MathFinLib.DCF.ContinuousTCF

#print axioms MathFinLib.DCF.ContinuousTCF.continuous_volterra_const_eq_exp
#print axioms MathFinLib.DCF.ContinuousTCF.discounted_gains_conditional_volterra
#print axioms MathFinLib.DCF.ContinuousTCF.discounted_gains_reinvested_condExp
#print axioms MathFinLib.DCF.ContinuousTCF.discounted_gains_reinvested_martingale
#print axioms MathFinLib.DCF.ContinuousTCF.reinvested_martingale_discounted_gains_emm
#print axioms MathFinLib.DCF.ContinuousTCF.stopped_discounted_gains_iff_reinvested_wealth
#print axioms MathFinLib.DCF.ContinuousTCF.multiple_end
#print axioms MathFinLib.DCF.ContinuousTCF.multiple_deriv
#print axioms MathFinLib.DCF.ContinuousTCF.multiple_formula
#print axioms MathFinLib.DCF.ContinuousTCF.multiple_pos
#print axioms MathFinLib.DCF.ContinuousTCF.multiple_shield
#print axioms MathFinLib.DCF.ContinuousTCF.payout_split
#print axioms MathFinLib.DCF.ContinuousTCF.finite_unique
#print axioms MathFinLib.DCF.ContinuousTCF.finite_wacc
#print axioms MathFinLib.DCF.ContinuousTCF.finite_adjustment
#print axioms MathFinLib.DCF.ContinuousTCF.discounted_price
#print axioms MathFinLib.DCF.ContinuousTCF.payment_version
#print axioms MathFinLib.DCF.ContinuousTCF.liquidation_from_cutoff
#print axioms MathFinLib.DCF.ContinuousTCF.finite_liquidation_common_market

