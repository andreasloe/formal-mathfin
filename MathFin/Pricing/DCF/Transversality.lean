/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFin.Pricing.DCF.RiskNeutralValuation
public import MathFin.Probability.Martingales.EquivMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Transversality and infinite-horizon DCF

Transversality is almost sure convergence to zero of the conditional expectation of the
deflated future firm value, at every fixed valuation date. It selects a unique firm value
for a given pricing measure and cash flows. Global equivalence transfers the same sequence
of conditional expectations between null sets, not between different expectation operators.
No growth assumption on cash flows is made.

The infinite sum is expressed as the limit of chronological partial sums, so absolute
summability is not silently required.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027]
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathFin

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}

/-- Global equivalence transfers almost sure convergence of the same sequence of random
variables. Equivalence of the restrictions to each finite date is not sufficient. -/
theorem ae_tendsto_iff_of_equiv (h : IsEquivProbMeasure P Q)
    (X : ℕ → Ω → ℝ) (L : Ω → ℝ) :
    (∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))) ↔
      (∀ᵐ ω ∂Q, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))) :=
  ⟨fun hp => h.ac.ae_le hp, fun hq => h.ac'.ae_le hq⟩

namespace DCF

/-- The transversality condition at every fixed valuation date: the risk-neutral
conditional expectation of the future firm value deflated by the money-market account
converges almost surely to zero. No pathwise or L¹ convergence is assumed. -/
def RiskNeutralTransversality (Q : Measure Ω) (F : Filtration ℕ m)
    (B V : Process Ω) : Prop :=
  ∀ t : ℕ, ∀ᵐ ω ∂Q, Tendsto (fun n =>
    (Q[(fun x => V (t + n) x / B (t + n) x) | F t]) ω) atTop (𝓝 0)

/-- Global equivalence changes only the null sets, not the conditional expectation law. -/
theorem riskNeutralTransversality_iff_ae_under_subjective
    (h : IsEquivProbMeasure P Q) (F : Filtration ℕ m) (B V : Process Ω) :
    RiskNeutralTransversality Q F B V ↔
      ∀ t : ℕ, ∀ᵐ ω ∂P, Tendsto (fun n =>
        (Q[(fun x => V (t + n) x / B (t + n) x) | F t]) ω) atTop (𝓝 0) := by
  constructor
  · intro ht t
    exact h.ac'.ae_le (ht t)
  · intro ht t
    exact h.ac.ae_le (ht t)

/-- Almost sure convergence of the firm value divided by the money-market account.
The account is intended to be strictly positive; this definition imposes only the
limit, not integrability or convergence of expectations. -/
def PathwiseDeflatedValueVanishes (Q : Measure Ω) (B V : Process Ω) : Prop :=
  ∀ᵐ ω ∂Q, Tendsto (fun n => V n ω / B n ω) atTop (𝓝 0)

/-- The pathwise transversality condition is unchanged under global equivalence. -/
theorem pathwiseDeflatedValueVanishes_iff_of_equiv (h : IsEquivProbMeasure P Q)
    (B V : Process Ω) :
    PathwiseDeflatedValueVanishes P B V ↔ PathwiseDeflatedValueVanishes Q B V :=
  ae_tendsto_iff_of_equiv h (fun n ω => V n ω / B n ω) (fun _ => 0)

/-- A finite limiting ratio of the two discount denominators suffices for transferring
pathwise convergence to the subjective denominator. This is a separate hypothesis;
measure equivalence by itself does not control discount denominators. -/
theorem subjective_pathwise_of_riskNeutral
    (h : IsEquivProbMeasure P Q) {B K V : Process Ω} {L : Ω → ℝ}
    (htrans : PathwiseDeflatedValueVanishes Q B V)
    (hB : ∀ᵐ ω ∂P, ∀ n, B n ω ≠ 0)
    (hK : ∀ᵐ ω ∂P, ∀ n, K n ω ≠ 0)
    (hratio : ∀ᵐ ω ∂P, Tendsto (fun n => B n ω / K n ω) atTop (𝓝 (L ω))) :
    PathwiseDeflatedValueVanishes P K V := by
  have hp := (pathwiseDeflatedValueVanishes_iff_of_equiv h B V).mpr htrans
  unfold PathwiseDeflatedValueVanishes at hp ⊢
  filter_upwards [hp, hB, hK, hratio] with ω hv hb hk hr
  have heq : (fun n => V n ω / K n ω) =
      fun n => (V n ω / B n ω) * (B n ω / K n ω) := by
    funext n
    field_simp [hb n, hk n] <;> ring
  rw [heq]
  simpa only [zero_mul] using hv.mul hr

/-- At a fixed date, transversality of the conditional continuation value is equivalent
to convergence of the chronological partial sums to the current firm value, whenever
the finite-cutoff valuation identities hold. -/
theorem partialSums_tendsto_iff_continuation
    (M : Measure Ω) (S R : Process Ω) (v : Ω → ℝ)
    (hfinite : ∀ᵐ ω ∂M, ∀ n, v ω = S n ω + R n ω) :
    (∀ᵐ ω ∂M, Tendsto (fun n => S n ω) atTop (𝓝 (v ω))) ↔
      (∀ᵐ ω ∂M, Tendsto (fun n => R n ω) atTop (𝓝 0)) := by
  constructor
  · intro hs
    filter_upwards [hfinite, hs] with ω hf hl
    have heq : (fun n => R n ω) = fun n => v ω - S n ω := by
      funext n
      linarith [hf n]
    rw [heq]
    simpa only [sub_self] using tendsto_const_nhds.sub hl
  · intro hr
    filter_upwards [hfinite, hr] with ω hf hl
    have heq : (fun n => S n ω) = fun n => v ω - R n ω := by
      funext n
      linarith [hf n]
    rw [heq]
    simpa only [sub_zero] using tendsto_const_nhds.sub hl

section DeterministicRates

variable {M : Measure Ω} [IsProbabilityMeasure M]
  {F : Filtration ℕ m} {CF V : Process Ω} {k : ℕ → ℝ} {t : ℕ}

/-- Infinite-horizon valuation under any probability law with deterministic gross rates.
Cutoffs are indexed by `t + n`. The conditional continuation limit is necessary and
sufficient, given the one-period pricing equations. It does not follow from pathwise
transversality alone. -/
theorem infinite_valuation_iff_conditional_transversality
    (hCF : ∀ i, Integrable (CF (i + 1)) M)
    (hV : ∀ i, Integrable (V i) M)
    (hknown : Measurable[F t] (V t))
    (hgross : ∀ i, 1 + k i ≠ 0)
    (hstep : ∀ i, (1 + k i) • V i =ᵐ[M] M[CF (i + 1) + V (i + 1) | F i]) :
    (∀ᵐ ω ∂M, Tendsto (fun n => ∑ s ∈ Finset.Ioc t (t + n),
      (M[CF s | F t]) ω / discountDenom k t s) atTop (𝓝 (V t ω))) ↔
    (∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[V (t + n) | F t]) ω / discountDenom k t (t + n)) atTop (𝓝 0)) := by
  apply partialSums_tendsto_iff_continuation
  rw [ae_all_iff]
  intro n
  exact valuationWithContinuation (T := t + n)
    (fun i _ => hCF i) (fun i _ => hV i) hknown
    (fun i _ => hgross i) (fun i _ => hstep i) (Nat.le_add_right t n) le_rfl

/-- With a stochastic money-market account, discount each payoff before taking its
conditional expectation. The pricing recursion is imposed on the deflated value
process; no deterministic-rate assumption is used. -/
theorem infinite_deflated_valuation_iff_conditional_transversality
    {B : Process Ω}
    (hCF : ∀ i, Integrable (fun ω => CF (i + 1) ω / B (i + 1) ω) M)
    (hV : ∀ i, Integrable (fun ω => V i ω / B i ω) M)
    (hknown : Measurable[F t] (fun ω => V t ω / B t ω))
    (hstep : ∀ i, (fun ω => V i ω / B i ω) =ᵐ[M]
      M[(fun ω => CF (i + 1) ω / B (i + 1) ω) +
        (fun ω => V (i + 1) ω / B (i + 1) ω) | F i]) :
    (∀ᵐ ω ∂M, Tendsto (fun n => ∑ s ∈ Finset.Ioc t (t + n),
      (M[(fun x => CF s x / B s x) | F t]) ω) atTop (𝓝 (V t ω / B t ω))) ↔
    (∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[(fun x => V (t + n) x / B (t + n) x) | F t]) ω) atTop (𝓝 0)) := by
  have h := infinite_valuation_iff_conditional_transversality
    (CF := fun i ω => CF i ω / B i ω) (V := fun i ω => V i ω / B i ω)
    (k := fun _ => 0) hCF hV hknown (by simp) (by simpa using hstep)
  simpa [discountDenom] using h

/-- For a fixed pricing measure and cash-flow process, two transversal firm values
 satisfying the deflated one-period pricing identity coincide at every date. -/
theorem riskNeutral_value_unique
    {B W : Process Ω}
    (hB : ∀ i, ∀ᵐ ω ∂M, B i ω ≠ 0)
    (hCF : ∀ i, Integrable (fun ω => CF (i + 1) ω / B (i + 1) ω) M)
    (hV : ∀ i, Integrable (fun ω => V i ω / B i ω) M)
    (hW : ∀ i, Integrable (fun ω => W i ω / B i ω) M)
    (hknownV : ∀ i, Measurable[F i] (fun ω => V i ω / B i ω))
    (hknownW : ∀ i, Measurable[F i] (fun ω => W i ω / B i ω))
    (hstepV : ∀ i, (fun ω => V i ω / B i ω) =ᵐ[M]
      M[(fun ω => CF (i + 1) ω / B (i + 1) ω) +
        (fun ω => V (i + 1) ω / B (i + 1) ω) | F i])
    (hstepW : ∀ i, (fun ω => W i ω / B i ω) =ᵐ[M]
      M[(fun ω => CF (i + 1) ω / B (i + 1) ω) +
        (fun ω => W (i + 1) ω / B (i + 1) ω) | F i])
    (htransV : RiskNeutralTransversality M F B V)
    (htransW : RiskNeutralTransversality M F B W) :
    ∀ i, V i =ᵐ[M] W i := by
  intro i
  have hv := (infinite_deflated_valuation_iff_conditional_transversality
    hCF hV (hknownV i) hstepV).mpr (htransV i)
  have hw := (infinite_deflated_valuation_iff_conditional_transversality
    hCF hW (hknownW i) hstepW).mpr (htransW i)
  filter_upwards [hv, hw, hB i] with ω hvl hwl hb
  have heq := tendsto_nhds_unique hvl hwl
  exact (mul_right_cancel₀ hb) ((div_eq_div_iff hb hb).mp heq)

end DeterministicRates

end DCF
end MathFin
