/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
import ContinuousGains
import ConditionalPayments
import ContinuousTCF

open MeasureTheory
open scoped NNReal
open MathFinLib.DCF.ContinuousTCF

namespace MathFinLib.DCF.Continuous

/-- All values and flows are discounted to date zero. At fixed t, q and y
are continuous versions of the conditional means of x and v. The coefficient b
is the deterministic tax saving per unit of levered value. -/
theorem tcf_from_gains
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P Q : Measure Ω} {v A : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0}
    (ht : t ≤ T) (hQ : IsEMM F P (gains v A) T Q)
    (ha : StronglyMeasurable[F t] (A t)) (hi : Integrable (A t) Q)
    (x q y : ℝ → Ω → ℝ) (b : ℝ → ℝ) (hb : Continuous b)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s => q s ω) ∧ Continuous (fun s => y s ω))
    (hA : ∀ s : ℝ≥0, ∀ ω, A s ω =
      ∫ z in (0 : ℝ)..(s : ℝ), x z ω + b z * v z.toNNReal ω)
    (hpath : ∀ ω, IntervalIntegrable
      (fun z : ℝ => x z ω + b z * v z.toNNReal ω) volume 0 (T : ℝ))
    (hs : ∀ s ∈ Set.Icc (t : ℝ) (T : ℝ), Integrable (x s) Q ∧
      Integrable (v s.toNNReal) Q ∧ q s =ᵐ[Q] Q[x s | F t] ∧
      y s =ᵐ[Q] Q[v s.toNNReal | F t])
    (hf : ∀ u ∈ Set.Icc (t : ℝ) (T : ℝ),
      let ν := volume.restrict (Set.Ioc (t : ℝ) u)
      Integrable (fun ω => ∫ s, x s ω + b s * v s.toNNReal ω ∂ν) Q ∧
      Integrable (fun ω => ∫ s, q s ω + b s * y s ω ∂ν) Q ∧
      AEStronglyMeasurable[F t] (fun ω => ∫ s, q s ω + b s * y s ω ∂ν) Q ∧
      ∀ B, MeasurableSet[F t] B →
        Integrable (fun z : Ω × ℝ => x z.2 z.1 + b z.2 * v z.2.toNNReal z.1)
          ((Q.restrict B).prod ν) ∧
        Integrable (fun z : Ω × ℝ => q z.2 z.1 + b z.2 * y z.2 z.1)
          ((Q.restrict B).prod ν)) :
    ∀ᵐ ω ∂Q, v t ω = (∫ s in (t : ℝ)..(T : ℝ), uplift b t s * q s ω) +
      uplift b t T * Q[v T | F t] ω := by
  have := hQ.isProb
  have htT : (t : ℝ) ≤ T := ht
  have hcut (u : ℝ) (hu : u ∈ Set.Icc (t : ℝ) (T : ℝ)) :
      ∀ᵐ ω ∂Q, v t ω = y u ω + ∫ s in (t : ℝ)..u, q s ω + b s * y s ω := by
    have hu0 := t.coe_nonneg.trans hu.1
    have htu : t ≤ u.toNNReal := by
      change (t : ℝ) ≤ (u.toNNReal : ℝ)
      rw [Real.coe_toNNReal _ hu0]
      exact hu.1
    have huT : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hu.2
    have hflow := value_of_flow (fun s ω => x s ω + b s * v s.toNNReal ω)
      htu huT hQ ha hi hA
      (fun ω => (hpath ω).mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le t.coe_nonneg htT)))
      (fun ω => (hpath ω).mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc_of_le t.coe_nonneg htT)
        (Set.mem_uIcc_of_le u.toNNReal.coe_nonneg (show (u.toNNReal : ℝ) ≤ T from huT))))
    rw [Real.coe_toNNReal _ hu0] at hflow
    simp only [intervalIntegral.integral_of_le hu.1] at hflow ⊢
    obtain ⟨hx, hp, hm, hprod⟩ := hf u hu
    have he := conditional_tcf_cutoff (ν := volume.restrict (Set.Ioc (t : ℝ) u))
      (F.le t) x (fun s => v s.toNNReal) q y b (v t) (v u.toNNReal)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
        exact hs s ⟨h.1.le, h.2.trans hu.2⟩)
      (hs u hu).2.1 hx hp hm hprod hflow
    exact he.trans ((hs u hu).2.2.2.symm.add .rfl)
  have hnow := hcut t ⟨le_rfl, htT⟩
  simp only [intervalIntegral.integral_same, add_zero] at hnow
  have hpaths := conditional_tcf_paths (Q := Q) t T q y b hb hc (by
    intro u hu
    filter_upwards [hnow, hcut u hu] with ω h₁ h₂
    exact h₁.symm.trans h₂)
  have hend := (hs T ⟨htT, le_rfl⟩).2.2.2
  rw [Real.toNNReal_coe] at hend
  filter_upwards [hpaths, hnow, hend, hc] with ω hp h₀ hT hw
  obtain ⟨z, heq, hz⟩ := hp
  have h := tcf_cutoff (t := (t : ℝ)) (T := (T : ℝ)) (y := z) hb hw.1
    (by rw [Set.uIcc_of_le htT]; exact hz)
  rw [heq (Set.left_mem_Icc.mpr htT), heq (Set.right_mem_Icc.mpr htT)] at h
  rw [h₀, ← hT]
  exact h

end MathFinLib.DCF.Continuous

#print axioms MathFinLib.DCF.Continuous.tcf_from_gains
