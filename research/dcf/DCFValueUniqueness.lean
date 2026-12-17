/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFin.Pricing.DCF.Transversality
public import MathFin.Pricing.DCF.AdjustmentFormulas

/-!
# Uniqueness of infinite-horizon DCF values under transversality

For fixed cash flows and a fixed pricing measure, transversality selects
at most one value process satisfying the one-period pricing equations.
If a transversal reference value exists, another solution agrees with
it at all dates almost surely exactly when it also satisfies transversality.
Neither result assumes nonnegative cash flows or martingale-like growth.

## Main results

* `valuation_eq_iff_conditional_transversality`: characterization relative
  to a transversal reference value.
* `valuation_unique_of_conditional_transversality`: uniqueness of two
  transversal solutions.
* `milesEzzell_values_eq_iff_adjusted_transversality`: the same
  characterization for the adjusted market-value financing recursion.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027],
  Problem 1.8 and Theorem 2.13.

## Tags

discounted cash flow, transversality, uniqueness, market-value financing, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathFin.DCF

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {M : Measure Ω} [IsProbabilityMeasure M]
  {F : Filtration ℕ m} {CF V W : ℕ → Ω → ℝ} {k : ℕ → ℝ}

/-- Fix the cash-flow process, probability measure and deterministic discount
rates. A solution of the one-period pricing recursion equals a given
transversal solution at every date if and only if it is itself transversal.
Existence of the reference solution is assumed, not concluded. -/
theorem valuation_eq_iff_conditional_transversality
    (hCF : ∀ i, Integrable (CF (i+1)) M)
    (hV : ∀ i, Integrable (V i) M) (hW : ∀ i, Integrable (W i) M)
    (hknownV : ∀ i, Measurable[F i] (V i))
    (hknownW : ∀ i, Measurable[F i] (W i))
    (hgross : ∀ i, 1+k i ≠ 0)
    (hstepV : ∀ i, (1+k i) • V i =ᵐ[M] M[CF (i+1) + V (i+1) | F i])
    (hstepW : ∀ i, (1+k i) • W i =ᵐ[M] M[CF (i+1) + W (i+1) | F i])
    (htvW : ∀ t, ∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[W (t+n) | F t]) ω / discountDenom k t (t+n)) atTop (𝓝 0)) :
    (∀ t, V t =ᵐ[M] W t) ↔
      (∀ t, ∀ᵐ ω ∂M, Tendsto (fun n =>
        (M[V (t+n) | F t]) ω / discountDenom k t (t+n)) atTop (𝓝 0)) := by
  constructor
  · intro heq t
    have hw := (infinite_valuation_iff_conditional_transversality
      hCF hW (hknownW t) hgross hstepW).mpr (htvW t)
    apply (infinite_valuation_iff_conditional_transversality
      hCF hV (hknownV t) hgross hstepV).mp
    filter_upwards [hw, heq t] with ω hwω heqω
    rw [heqω]
    exact hwω
  · intro htvV t
    have hv := (infinite_valuation_iff_conditional_transversality
      hCF hV (hknownV t) hgross hstepV).mpr (htvV t)
    have hw := (infinite_valuation_iff_conditional_transversality
      hCF hW (hknownW t) hgross hstepW).mpr (htvW t)
    filter_upwards [hv, hw] with ω hvω hwω
    exact tendsto_nhds_unique hvω hwω

/-- Two transversal solutions for the same cash flows and pricing recursion
agree almost surely at every date. No sign restriction is required. -/
theorem valuation_unique_of_conditional_transversality
    (hCF : ∀ i, Integrable (CF (i+1)) M)
    (hV : ∀ i, Integrable (V i) M) (hW : ∀ i, Integrable (W i) M)
    (hknownV : ∀ i, Measurable[F i] (V i))
    (hknownW : ∀ i, Measurable[F i] (W i))
    (hgross : ∀ i, 1+k i ≠ 0)
    (hstepV : ∀ i, (1+k i) • V i =ᵐ[M] M[CF (i+1) + V (i+1) | F i])
    (hstepW : ∀ i, (1+k i) • W i =ᵐ[M] M[CF (i+1) + W (i+1) | F i])
    (htvV : ∀ t, ∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[V (t+n) | F t]) ω / discountDenom k t (t+n)) atTop (𝓝 0))
    (htvW : ∀ t, ∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[W (t+n) | F t]) ω / discountDenom k t (t+n)) atTop (𝓝 0)) :
    ∀ t, V t =ᵐ[M] W t :=
  (valuation_eq_iff_conditional_transversality hCF hV hW hknownV hknownW
    hgross hstepV hstepW htvW).mpr htvV

/-- Under a prescribed market-value debt ratio, the ordinary pricing
recursion with the levered after-tax cash flows implies the adjusted
recursion with unlevered cash flows (marketValueFinancing_pricingStep).
This theorem concerns uniqueness for that adjusted recursion, not a change
to the fundamental theorem of asset pricing. Ordinary risk-neutral
transversality with the risk-free denominator does not suffice in general. -/
theorem milesEzzell_values_eq_iff_adjusted_transversality
    {τ : ℝ → ℝ} {τ₀ : ℝ} {Bu Xu : ℕ → Ω → ℝ} {r l : ℕ → ℝ}
    (hCF : ∀ i, Integrable (firmCashFlowAfterTax τ Bu Xu (i+1)) M)
    (hV : ∀ i, Integrable (V i) M) (hW : ∀ i, Integrable (W i) M)
    (hknownV : ∀ i, Measurable[F i] (V i))
    (hknownW : ∀ i, Measurable[F i] (W i))
    (hgross : ∀ i, 1+(r i-τ₀*r i*l i) ≠ 0)
    (hstepV : ∀ i, (1+(r i-τ₀*r i*l i)) • V i =ᵐ[M]
      M[firmCashFlowAfterTax τ Bu Xu (i+1) + V (i+1) | F i])
    (hstepW : ∀ i, (1+(r i-τ₀*r i*l i)) • W i =ᵐ[M]
      M[firmCashFlowAfterTax τ Bu Xu (i+1) + W (i+1) | F i])
    (htvW : ∀ t, ∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[W (t+n) | F t]) ω /
        discountDenom (fun j => r j-τ₀*r j*l j) t (t+n)) atTop (𝓝 0)) :
    (∀ t, V t =ᵐ[M] W t) ↔
      (∀ t, ∀ᵐ ω ∂M, Tendsto (fun n =>
        (M[V (t+n) | F t]) ω /
          discountDenom (fun j => r j-τ₀*r j*l j) t (t+n)) atTop (𝓝 0)) :=
  valuation_eq_iff_conditional_transversality
    hCF hV hW hknownV hknownW hgross hstepV hstepW htvW

end MathFin.DCF
