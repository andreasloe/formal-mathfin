/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
import ContinuousTCF

open MeasureTheory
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

