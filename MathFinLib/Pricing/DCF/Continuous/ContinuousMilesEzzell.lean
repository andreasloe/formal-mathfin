/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

/-!
# Continuous-time Miles–Ezzell: tax-shield integral

Research draft of the deterministic integration step of the WACC equation
in continuous time. The cumulative risk-free rate and payout rate are
R and Δ. The conditional mean m of the levered value is assumed to have
the form v exp(R - Δ), as obtained from the risk-neutral SDE under
appropriate martingale conditions. Conditional Fubini, the SDE and
Girsanov's theorem are not proved here.

## References

A. Löffler, *Zwei Anmerkungen zu WACC*, Zeitschrift für Betriebswirtschaft
74 (2004), 933–942, Section C.

## Tags

discounted cash flow, tax shield, continuous time, MSC 91G50, JEL G32

## Main definitions

No new definitions.

## Main results

Deterministic tax-shield integration under a prescribed conditional mean.
-/

@[expose] public section

open MeasureTheory

namespace MathFinLib.DCF

/-- After conditional Fubini, a deterministic debt ratio and the
risk-neutral conditional mean yield the proportional tax-shield formula. -/
theorem continuousTaxShield_integral
    (t T τ v : ℝ) (r l R Δ m : ℝ → ℝ)
    (hmean : ∀ s, m s = v * Real.exp (R s - Δ s)) :
    (∫ s in t..T, τ*r s*l s*Real.exp (-R s)*m s) =
      v * (∫ s in t..T, τ*r s*l s*Real.exp (-Δ s)) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [hmean s]
  have h : Real.exp (-R s)*Real.exp (R s-Δ s) = Real.exp (-Δ s) := by
    rw [← Real.exp_add, show -R s+(R s-Δ s) = -Δ s by ring]
  calc
    _ = v * (τ*r s*l s) * (Real.exp (-R s)*Real.exp (R s-Δ s)) := by ring
    _ = _ := by rw [h]; ring

/-- With the proportional tax shield, APV determines the levered value
provided the unlevered-value fraction does not vanish. -/
theorem continuousTaxShield_value (VL VU shield L : ℝ)
    (hAPV : VL = VU+shield) (hshield : shield = VL*L)
    (hL : 1-L ≠ 0) : VL = VU/(1-L) := by
  apply (eq_div_iff hL).2
  rw [hshield] at hAPV
  linarith

/-- In the constant-rate infinite-horizon specialization, once the
exponential integral has been evaluated, APV gives the perpetual formula. -/
theorem continuousMilesEzzell_perpetual (VL VU shield τ r l δ : ℝ)
    (hAPV : VL = VU+shield)
    (hshield : shield = VL*(τ*r*l/δ))
    (hL : 1-τ*r*l/δ ≠ 0) : VL = VU/(1-τ*r*l/δ) :=
  continuousTaxShield_value VL VU shield (τ*r*l/δ) hAPV hshield hL

/-- Drift plus actual payout yield differs from drift plus the same
levered payout yield. Under the stated tax-cash-flow convention,
the unlevered total return rate equals the levered total return rate. -/
theorem continuousMilesEzzell_totalReturn (kL δ L L' taxYield : ℝ)
    (hL : 1-L ≠ 0) (hderiv : L' = δ*L-taxYield) :
    (kL-δ-L'/(1-L)) + (δ-taxYield)/(1-L) = kL := by
  rw [hderiv]
  field_simp [hL]
  ring

end MathFinLib.DCF
