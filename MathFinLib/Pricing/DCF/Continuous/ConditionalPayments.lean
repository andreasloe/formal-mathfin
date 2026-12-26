/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Init
public import Mathlib

/-!
# Conditional integration of discounted payment rates

Fix the information available at the valuation date. Use a finite time
measure, for instance Lebesgue measure restricted to a bounded payment
interval. The conditional means must be chosen compatibly in time.

## Main definitions

No new definitions.

## Main results

`conditional_payment_integral` identifies the conditional integral under restricted-product integrability.

## Tags

continuous time, discounted cash flow, JEL G32
-/

@[expose] public section


open MeasureTheory

namespace MathFinLib.DCF.Continuous

/-- Compare the two proposed values on every observable event. The hypotheses
on the restricted products allow Fubini on each such event. Measurability
of the integrated version is assumed, not inferred from pointwise versions. -/
theorem conditional_payment_integral
    {Ω : Type*} {I : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hI : I ≤ m)
    (x p : ℝ → Ω → ℝ)
    (hs : ∀ᵐ s ∂ν, Integrable (x s) Q ∧ p s =ᵐ[Q] Q[x s | I])
    (hx : Integrable (fun ω => ∫ s, x s ω ∂ν) Q)
    (hp : Integrable (fun ω => ∫ s, p s ω ∂ν) Q)
    (hm : AEStronglyMeasurable[I] (fun ω => ∫ s, p s ω ∂ν) Q)
    (hprod : ∀ A, MeasurableSet[I] A →
      Integrable (fun z : Ω × ℝ => x z.2 z.1) ((Q.restrict A).prod ν) ∧
      Integrable (fun z : Ω × ℝ => p z.2 z.1) ((Q.restrict A).prod ν)) :
    Q[(fun ω => ∫ s, x s ω ∂ν) | I] =ᵐ[Q] fun ω => ∫ s, p s ω ∂ν := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hI hx
    (fun _ _ _ => hp.integrableOn) ?_ hm
  intro A hA _
  obtain ⟨hxa, hpa⟩ := hprod A hA
  rw [integral_integral_swap (f := fun ω s => p s ω) hpa,
      integral_integral_swap (f := fun ω s => x s ω) hxa]
  refine integral_congr_ae ?_
  filter_upwards [hs] with s h
  exact (integral_congr_ae (ae_restrict_of_ae h.2)).trans (setIntegral_condExp hI h.1 hA)

/-- Discounted payments consist of the unlevered flow x and a deterministic
multiple b of the discounted price v. The cutoff identity is supplied by
value_of_flow after rewriting the time integral with the restricted measure.
The assertion holds for one fixed valuation date and cutoff. -/
theorem conditional_tcf_cutoff
    {Ω : Type*} {I : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hI : I ≤ m)
    (x v q y : ℝ → Ω → ℝ) (b : ℝ → ℝ) (now last : Ω → ℝ)
    (hs : ∀ᵐ s ∂ν, Integrable (x s) Q ∧ Integrable (v s) Q ∧
      q s =ᵐ[Q] Q[x s | I] ∧ y s =ᵐ[Q] Q[v s | I])
    (hlast : Integrable last Q)
    (hx : Integrable (fun ω => ∫ s, x s ω + b s * v s ω ∂ν) Q)
    (hp : Integrable (fun ω => ∫ s, q s ω + b s * y s ω ∂ν) Q)
    (hm : AEStronglyMeasurable[I] (fun ω => ∫ s, q s ω + b s * y s ω ∂ν) Q)
    (hprod : ∀ A, MeasurableSet[I] A →
      Integrable (fun z : Ω × ℝ => x z.2 z.1 + b z.2 * v z.2 z.1) ((Q.restrict A).prod ν) ∧
      Integrable (fun z : Ω × ℝ => q z.2 z.1 + b z.2 * y z.2 z.1) ((Q.restrict A).prod ν))
    (hcut : Q[last + (fun ω => ∫ s, x s ω + b s * v s ω ∂ν) | I] =ᵐ[Q] now) :
    now =ᵐ[Q] Q[last | I] + (fun ω => ∫ s, q s ω + b s * y s ω ∂ν) := by
  refine hcut.symm.trans ((condExp_add hlast hx I).trans ?_)
  refine Filter.EventuallyEq.add .rfl (conditional_payment_integral hI
    (fun s => x s + b s • v s) (fun s => q s + b s • y s) ?_ hx hp hm hprod)
  filter_upwards [hs] with s h
  obtain ⟨hxs, hvs, hq, hy⟩ := h
  have hb : Integrable (b s • v s) Q := hvs.const_mul (b s)
  refine ⟨hxs.add hb, ?_⟩
  refine Filter.EventuallyEq.trans ?_ (condExp_add hxs hb I).symm
  filter_upwards [hq, hy, condExp_smul (μ := Q) (b s) (v s) I] with ω hqω hyω hbω
  simp only [Pi.add_apply, hbω, Pi.smul_apply, hqω, hyω]

/-- For continuous versions a countable dense set of cutoffs suffices.
The integral defines an extension with two-sided derivatives at the endpoints. -/
theorem conditional_tcf_paths
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    (t T : ℝ) (q y : ℝ → Ω → ℝ) (b : ℝ → ℝ) (hb : Continuous b)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s => q s ω) ∧ Continuous (fun s => y s ω))
    (hcut : ∀ u ∈ Set.Icc t T, ∀ᵐ ω ∂Q,
      y t ω = y u ω + ∫ s in t..u, q s ω + b s * y s ω) :
    ∀ᵐ ω ∂Q, ∃ z : ℝ → ℝ, Set.EqOn z (fun s => y s ω) (Set.Icc t T) ∧
      ∀ u ∈ Set.Icc t T, HasDerivAt z (-(q u ω + b u * z u)) u := by
  obtain ⟨D, hD, hsub, hdense⟩ := TopologicalSpace.exists_countable_dense_subset (Set.Icc t T)
  have hall : ∀ᵐ ω ∂Q, ∀ u ∈ D,
      y t ω = y u ω + ∫ s in t..u, q s ω + b s * y s ω :=
    (ae_ball_iff hD).2 fun u hu => hcut u (hsub hu)
  filter_upwards [hc, hall] with ω hw he
  let f := fun s => q s ω + b s * y s ω
  let z := fun u => y t ω - ∫ s in t..u, f s
  have hf : Continuous f := hw.1.add (hb.mul hw.2)
  have hz (u : ℝ) : HasDerivAt z (-(f u)) u :=
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable t u)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_sub (y t ω)
  have hd : Set.EqOn z (fun s => y s ω) D :=
    fun u hu => sub_eq_iff_eq_add.mpr (he u hu)
  have heq : Set.EqOn z (fun s => y s ω) (Set.Icc t T) :=
    (hd.closure (continuous_iff_continuousAt.mpr fun s => (hz s).continuousAt) hw.2).mono hdense
  refine ⟨z, heq, fun u hu => ?_⟩
  rw [heq hu]
  exact hz u

end MathFinLib.DCF.Continuous

#print axioms MathFinLib.DCF.Continuous.conditional_payment_integral
#print axioms MathFinLib.DCF.Continuous.conditional_tcf_cutoff
#print axioms MathFinLib.DCF.Continuous.conditional_tcf_paths
