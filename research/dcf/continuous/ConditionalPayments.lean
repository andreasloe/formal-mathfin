/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
import Mathlib

/-!
# Conditional integration of discounted payment rates

Fix the information available at the valuation date. Use a finite time
measure, for instance Lebesgue measure restricted to a bounded payment
interval. The conditional means must be chosen compatibly in time.
-/

open MeasureTheory

namespace MathFinLib.DCF.Continuous

/-- Compare the two proposed values on every observable event. The hypotheses
on the restricted products allow Fubini on each such event. Measurability
of the integrated version is assumed, not inferred from pointwise versions. -/
theorem conditional_payment_integral
    {Ω : Type*} {m : MeasurableSpace Ω} {I : MeasurableSpace Ω}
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
  refine (ae_eq_condExp_of_forall_setIntegral_eq hI hx
    (fun _ _ _ => hp.integrableOn) ?_ hm).symm
  intro A hA _
  obtain ⟨hxa, hpa⟩ := hprod A hA
  rw [integral_integral_swap (f := fun ω s => p s ω) hpa,
      integral_integral_swap (f := fun ω s => x s ω) hxa]
  refine integral_congr_ae ?_
  filter_upwards [hs] with s h
  exact (integral_congr_ae (ae_restrict_of_ae h.2)).trans (setIntegral_condExp hI h.1 hA)

end MathFinLib.DCF.Continuous

#print axioms MathFinLib.DCF.Continuous.conditional_payment_integral
