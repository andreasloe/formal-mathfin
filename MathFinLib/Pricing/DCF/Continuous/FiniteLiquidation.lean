/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
import ContinuousTCF
import TCFFromGains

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
    {M : Measure Ω} [IsProbabilityMeasure M] {F : Filtration ℝ m}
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
    {M : Measure Ω} [IsProbabilityMeasure M] {F : Filtration ℝ≥0 m}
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

/-- Nonnegative-time gains-to-liquidation theorem. The same Q is assumed to
be an equivalent martingale measure for the discounted gains of both firms.
The remaining P/Q reinvested-wealth martingales are explicit hypotheses; in
the constant-coefficient Brownian unlevered model, the P-side and Q-side
results in `ConstantCoefficientP.lean` discharge the unlevered instances.
Real-valued conditional versions and time integrals are retained. -/
set_option maxHeartbeats 1000000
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
    (hQwealth : Martingale
      (fun u : ℝ≥0 =>
        (uplift (-(fun _ : ℝ => r)) (t : ℝ) ((min u T : ℝ≥0) : ℝ) /
          uplift (-(fun _ : ℝ => d)) (t : ℝ) ((min u T : ℝ≥0) : ℝ)) •
          V (min u T)) F Q) :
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
    uplift (-rfun) 0 s * (d * V s.toNNReal ω)
  let v : ℝ≥0 → Ω → ℝ := fun s ω => uplift (-rfun) 0 (s : ℝ) * L s ω
  let qx : ℝ → Ω → ℝ := fun s ω =>
    uplift (-rfun) 0 (t : ℝ) * (d * q s ω)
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
    have hx : x s = (uplift (-rfun) 0 s * d) • V s.toNNReal := by
      funext ω
      simp only [x, Pi.smul_apply, smul_eq_mul]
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
    rw [hA s ω]
    apply intervalIntegral.integral_congr
    intro z hz
    simp only [x, v, bfun, rfun]
    rw [Set.uIcc_of_le s.coe_nonneg] at hz
    rw [Real.coe_toNNReal _ hz.1]
  have hpath' : ∀ ω, IntervalIntegrable
      (fun z => x z ω + bfun z * v z.toNNReal ω) volume 0 (T : ℝ) := by
    intro ω
    apply IntervalIntegrable.congr_ae (hpath ω)
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with z hz
    rw [Set.uIoc_of_le T.coe_nonneg] at hz
    simp only [x, v, bfun, rfun]
    rw [Real.coe_toNNReal _ hz.1.le]
  have hs : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ),
      Integrable (x s) Q ∧ Integrable (v s.toNNReal) Q ∧
        qx s =ᵐ[Q] Q[x s | F t] ∧
        y s =ᵐ[Q] Q[v s.toNNReal | F t] := by
    intro s hs
    have hs0 : 0 ≤ s := t.coe_nonneg.trans hs.1
    have hxs : Integrable (x s) Q := by
      simpa only [x, rfun, Real.coe_toNNReal _ hs0] using
        (hintegrable s hs).1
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
  have hcut₀ := MathFinLib.DCF.Continuous.tcf_from_gains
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
    simp [uplift, intervalIntegral.integral_const, bfun, kfun]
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
      uplift bfun (t : ℝ) (T : ℝ) * (dfun (T : ℝ) * pdisc (T : ℝ) ω) =
          (uplift bfun (t : ℝ) (T : ℝ) *
            uplift (-kfun) (t : ℝ) (T : ℝ)) * (d * p (T : ℝ) ω) := by
              simp only [dfun, pdisc]
              ring
      _ = Real.exp (-((μ + d) - τ * r * l) * ((T : ℝ) - (t : ℝ))) *
          p (T : ℝ) ω := by
            rw [hprod (T : ℝ)]
            ring

set_option maxHeartbeats 200000

#print axioms MathFinLib.DCF.ContinuousTCF.finite_liquidation_from_gains
#print axioms MathFinLib.DCF.ContinuousTCF.discounted_price_nnreal
#print axioms MathFinLib.DCF.ContinuousTCF.liquidation_from_cutoff_nnreal
#print axioms MathFinLib.DCF.ContinuousTCF.finite_liquidation_from_gains_nnreal

end MathFinLib.DCF.ContinuousTCF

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

