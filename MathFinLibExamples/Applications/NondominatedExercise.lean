/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Nondominated digital pricing and exercise

The state space is `{-1,0,1} × [0,1]`, with all probability laws as priors. The stock starts at
zero and ends at the first coordinate. One terminal digital, paying one on the middle branch,
is quoted at `1/2`. The least cost of covering the digital is `1/2` with the quote and `1` using
only the stock. The noise coordinate is not priced, but no probability law dominates the priors
on the state space.

With a zero price increment before the exercise decision, early exercise paying `1/2` and late
exercise paying the digital both have calibrated value `1/2` on the native filtration. A signal
revealing whether the stock will be zero gives value `3/4` without breaking the stock martingale.
Its stopping graph attains the greatest calibrated value on the state/date space. The same `3/4`
is the least capital to hedge all exercise dates with one initial static portfolio.

## Main definitions

* `State`, `priors`, `move`, `digital`, `bookedReturns`: the one-step market and its static option.
* `nativeInformation`, `signalInformation`, `reward`: the two exercise information structures.

## Main results

* `no_dominating_probability`, `calibrated_family_covers_priors`: genuine nondomination and the FTAP.
* `calibrated_digital_value`, `digital_replication`, `least_digital_capital`,
  `least_dynamic_digital_capital`: exact prices and the attaining static trade.
* `native_exercise_value`, `signal_market_calibrated`, `signal_exercise_value`:
  the exercise information gap.
* `greatest_calibrated_augmented_exercise_value`, `least_augmented_exercise_capital`:
  the attained value and least hedge capital in this augmented market.

## References

* [B. Bouchard and M. Nutz, *Arbitrage and duality in nondominated
  discrete-time models*][BouchardNutz2015], §3.
* [A. Aksamit, S. Deng, J. Obłój and X. Tan, *Robust pricing–hedging duality for American options
  in discrete time financial markets*][AksamitDengOblojTan2019], Example 0.1.

## Tags

nondominated priors, exercise information, semistatic hedging, digital option, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.NondominatedExercise

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

/-- Labels `0, 1, 2` represent the down, flat and up moves; the interval is untraded noise. -/
abbrev State := Fin 3 × unitInterval

/-- All probability laws, not only laws on a finite subset of the sample space. -/
def priors : Set (ProbabilityMeasure State) := univ

/-- Discounted stock increment from zero to the down, flat or up level. -/
noncomputable def move (ω : State) : ℝ := if ω.1 = 0 then -1 else if ω.1 = 1 then 0 else 1

/-- The digital pays only when the stock finishes at zero. -/
noncomputable def digital (ω : State) : ℝ := if ω.1 = 1 then 1 else 0

/-- The joint stock and zero-cost option gains; the quote is `1/2`. -/
noncomputable def bookedReturns (ω : State) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (move ω, digital ω - 1 / 2)

private theorem measurable_move : Measurable move :=
  (measurable_of_finite (fun s : Fin 3 ↦ if s = 0 then (-1 : ℝ) else if s = 1 then 0 else 1)).comp
    measurable_fst

private theorem measurable_digital : Measurable digital :=
  (measurable_of_finite (fun s : Fin 3 ↦ if s = 1 then (1 : ℝ) else 0)).comp measurable_fst

private theorem measurable_bookedReturns : Measurable bookedReturns :=
  (measurable_of_finite (fun s : Fin 3 ↦ WithLp.toLp 2
    (move (s, 0), digital (s, 0) - 1 / 2))).comp measurable_fst

private theorem gain_eq (θ : WithLp 2 (ℝ × ℝ)) (ω : State) :
    inner ℝ θ (bookedReturns ω) = θ.fst * move ω + θ.snd * (digital ω - 1 / 2) := by
  simp [bookedReturns, WithLp.ofLp_toLp, Real.inner_apply, mul_comm]

private noncomputable def pointLaw (ω : State) : ProbabilityMeasure State :=
  ⟨Measure.dirac ω, inferInstance⟩

private theorem priorDirected : DirectedOn (fun P R : ProbabilityMeasure State ↦
    (P : Measure State) ≪ (R : Measure State)) priors := by
  refine Nondominated.directedOn_of_convex (convex_iff_add_mem.2 ?_)
  rintro _ ⟨P, -, rfl⟩ _ ⟨R, -, rfl⟩ a b _ _ hab
  refine ⟨⟨a • (P : Measure State) + b • (R : Measure State), ⟨?_⟩⟩, mem_univ _, rfl⟩
  simpa only [Measure.add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one] using hab

private theorem qs_iff_forall {p : State → Prop} :
    (∀ P ∈ priors, ∀ᵐ ω ∂(P : Measure State), p ω) ↔ ∀ ω, p ω := by
  refine ⟨fun h ω ↦ ?_, fun h P _ ↦ ae_of_all (P : Measure State) h⟩
  have ho := h (pointLaw ω) (mem_univ _)
  change ∀ᵐ x ∂Measure.dirac ω, p x at ho
  simpa only [ae_dirac_eq, Filter.eventually_pure] using ho

/-- No probability measure dominates all the priors, even if the proposed law need not price the
stock or the option. The uncountable middle branch alone rules out domination. -/
theorem no_dominating_probability (R : ProbabilityMeasure State) :
    ¬ ∀ P ∈ priors, (P : Measure State) ≪ (R : Measure State) := by
  intro h
  let A : Set State := {ω | (R : Measure State) {ω} ≠ 0}
  have hA : A.Countable := countable_setOf_measure_singleton_ne_zero (R : Measure State)
  have hall (u : unitInterval) : ((1 : Fin 3), u) ∈ A := by
    intro hzero
    have hw := h (pointLaw (1, u)) (mem_univ _) hzero
    change Measure.dirac ((1 : Fin 3), u) {((1 : Fin 3), u)} = 0 at hw
    rw [Measure.dirac_apply_of_mem (mem_singleton _)] at hw
    exact one_ne_zero hw
  have hc : (Set.Icc (0 : ℝ) 1).Countable := by
    apply (hA.image (fun ω : State ↦ (ω.2 : ℝ))).mono
    intro u hu
    let v : unitInterval := ⟨u, hu⟩
    exact ⟨(1, v), hall v, rfl⟩
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real zero_lt_one] at hc
  exact Cardinal.aleph0_lt_continuum.not_ge hc

private theorem noArbitrage_booked : Nondominated.NoArbitrage priors bookedReturns := by
  intro θ hθ
  have hp := qs_iff_forall.1 hθ
  have hn := hp (0, 0)
  have h0 := hp (1, 0)
  have h1 := hp (2, 0)
  simp only [gain_eq] at hn h0 h1
  norm_num [move, digital] at hn h0 h1
  have hb : θ.snd = 0 := by linarith only [hn, h0, h1]
  have ha : θ.fst = 0 := by linarith only [hn, h1, hb]
  exact qs_iff_forall.2 fun ω ↦ by rw [gain_eq, ha, hb, zero_mul, zero_mul, add_zero]

/-- Every prior is covered by a stock martingale law which prices the digital at `1/2`. -/
theorem calibrated_family_covers_priors :
    ∀ P ∈ priors, ∃ Q ∈ Nondominated.pricingMeasures priors bookedReturns,
      (P : Measure State) ≪ (Q : Measure State) :=
  (Nondominated.noArbitrage_iff measurable_bookedReturns priorDirected).1 noArbitrage_booked

private theorem integrable_digital (Q : ProbabilityMeasure State) :
    Integrable digital (Q : Measure State) :=
  .of_bound measurable_digital.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
    by_cases h : ω.1 = 1 <;> simp [digital, h])

/-- Every calibrated law values the digital at its quote. -/
theorem calibrated_digital_value {Q : ProbabilityMeasure State}
    (hQ : Q ∈ Nondominated.pricingMeasures priors bookedReturns) :
    (∫ ω, digital ω ∂(Q : Measure State)) = 1 / 2 := by
  have hz := integral_inner (𝕜 := ℝ) hQ.1 (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))
  simp only [hQ.2.1, inner_zero_right, gain_eq, WithLp.toLp_fst, WithLp.toLp_snd,
    Prod.fst, Prod.snd, zero_mul, one_mul, zero_add] at hz
  rw [integral_sub (integrable_digital Q) (integrable_const _), integral_const, probReal_univ,
    one_smul] at hz
  exact sub_eq_zero.mp hz

/-- Cash equal to the quote and one booked digital position replicate the digital on every path. -/
theorem digital_replication (ω : State) :
    (1 / 2 : ℝ) + inner ℝ (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))) (bookedReturns ω) = digital ω := by
  rw [gain_eq]
  change 1 / 2 + (0 * move ω + 1 * (digital ω - 1 / 2)) = digital ω
  ring

/-- The calibrated supremum is a maximum, and its level is the least quasi-sure semistatic
superhedging capital. Buying the one digital attains the hedge. -/
theorem least_digital_capital :
    IsGreatest ((fun Q : ProbabilityMeasure State ↦ ∫ ω, digital ω ∂(Q : Measure State)) ''
      Nondominated.pricingMeasures priors bookedReturns) (1 / 2) ∧
    IsLeast {x | Nondominated.Superhedges priors bookedReturns digital x} (1 / 2) := by
  let P := pointLaw (1, 0)
  obtain ⟨Q, hQ, -⟩ := calibrated_family_covers_priors P (mem_univ _)
  have hdual (x : ℝ) := Nondominated.superhedges_iff_forall_integral_le (x := x)
    ⟨P, mem_univ _⟩ measurable_bookedReturns priorDirected noArbitrage_booked measurable_digital
  refine ⟨⟨⟨Q, hQ, calibrated_digital_value hQ⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro _ ⟨R, hR, rfl⟩
    exact (calibrated_digital_value hR).le
  · exact (hdual _).2 fun R hR _ ↦ (calibrated_digital_value hR).le
  · intro x hx
    exact (calibrated_digital_value hQ).ge.trans ((hdual x).1 hx Q hQ (integrable_digital Q))

/-- Without the static quote the middle branch requires the full unit of initial cash. -/
theorem least_dynamic_digital_capital :
    IsLeast {x | Nondominated.Superhedges priors move digital x} 1 := by
  refine ⟨⟨0, qs_iff_forall.2 fun ω ↦ ?_⟩, fun x ⟨θ, hθ⟩ ↦ ?_⟩
  · by_cases h : ω.1 = 1 <;> simp [digital, h]
  · simpa [move, digital] using qs_iff_forall.1 hθ (1, 0)

section Exercise

/-- The intermediate information is revealed at date one, and the full state at date two. -/
def information (m M : MeasurableSpace State) (hM : M ≤ m) : Filtration ℕ m where
  seq n := if n = 0 then ⊥ else if n = 1 then M else m
  mono' i j hij := by
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by omega
      by_cases hj' : j = 1
      · have hi' : i = 1 := by omega
        simp [hi, hj, hi', hj']
      · by_cases hi' : i = 1 <;> simp [hi, hj, hi', hj', hM]
  le' n := by by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [h0, h1, hM]

/-- There is no native information before the terminal stock move. -/
def nativeInformation : Filtration ℕ (inferInstance : MeasurableSpace State) :=
  information Prod.instMeasurableSpace ⊥ bot_le

private theorem nativeInformation_one : nativeInformation 1 = ⊥ := rfl

/-- Whether the state lies on the zero stock-increment branch. -/
def flat (ω : State) : Bool := decide (ω.1 = 1)

/-- Date-one information is the middle-branch signal, not the up/down sign. -/
def signalInformation : Filtration ℕ (inferInstance : MeasurableSpace State) :=
  information Prod.instMeasurableSpace (MeasurableSpace.comap flat inferInstance) (by
    have hm : Measurable flat :=
      (measurable_of_finite (fun s : Fin 3 ↦ decide (s = 1))).comp measurable_fst
    exact hm.comap_le)

private theorem signalInformation_one :
    signalInformation 1 = MeasurableSpace.comap flat inferInstance := rfl

private theorem nativeInformation_le_signalInformation : nativeInformation ≤ signalInformation := by
  intro n
  by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;>
    simp [nativeInformation, signalInformation, information, h0, h1]

/-- Early exercise pays `1/2`; at the terminal date it pays the digital. -/
noncomputable def reward (n : ℕ) (ω : State) : ℝ := if n = 1 then 1 / 2 else digital ω

/-- The stock stays at zero until date two. -/
noncomputable def stock (n : ℕ) (ω : State) : ℝ := if n < 2 then 0 else move ω

private theorem stock_zero (n : ℕ) (hn : n < 2) : stock n = 0 :=
  funext fun _ ↦ by simp [stock, hn]

private theorem stock_terminal (n : ℕ) (hn : ¬ n < 2) : stock n = move :=
  funext fun _ ↦ by simp [stock, hn]

private theorem stock_native_adapted (n : ℕ) : StronglyMeasurable[nativeInformation n] (stock n) := by
  by_cases hn : n < 2
  · rw [stock_zero n hn]
    exact stronglyMeasurable_zero
  · have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have hspace : nativeInformation n = (Prod.instMeasurableSpace : MeasurableSpace State) := by
      change (if n = 0 then ⊥ else if n = 1 then ⊥ else Prod.instMeasurableSpace) = _
      rw [if_neg h0, if_neg h1]
    rw [stock_terminal n hn, hspace]
    exact measurable_move.stronglyMeasurable

private theorem stock_transform (φ : ℕ → State → ℝ) (ω : State) :
    martingaleTransform φ stock 2 ω = φ 2 ω * move ω := by
  simp [martingaleTransform_real, Finset.sum_range_succ, stock]

private theorem integrable_move (Q : ProbabilityMeasure State) : Integrable move (Q : Measure State) :=
  .of_bound measurable_move.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
    by_cases h0 : ω.1 = 0 <;> by_cases h1 : ω.1 = 1 <;> simp [move, h0, h1])

/-- The signal is martingale-compatible: on its flat branch the increment is zero and on the
other branch its total integral is already zero. The same laws still calibrate the quote. -/
theorem signal_market_calibrated {Q : ProbabilityMeasure State}
    (hQ : Q ∈ Nondominated.pricingMeasures priors bookedReturns) :
    (Q : Measure State) ∈ quoteCalibratedMartingaleMeasures signalInformation (Q : Measure State)
      stock 2 (fun _ : Unit ↦ digital) (fun _ ↦ 1 / 2) := by
  have hmove : ∫ ω, move ω ∂(Q : Measure State) = 0 := by
    have hz := integral_inner (𝕜 := ℝ) hQ.1 (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))
    simpa only [hQ.2.1, inner_zero_right, gain_eq, WithLp.toLp_fst, WithLp.toLp_snd,
      Prod.fst, Prod.snd, zero_mul, one_mul, add_zero] using hz
  refine ⟨⟨⟨inferInstance, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩, ?_⟩,
    fun _ ↦ ⟨integrable_digital Q, calibrated_digital_value hQ⟩⟩
  apply martingale_min_of_integral_tradedGainsSubmodule_eq_zero_of_integrable
    (𝓕 := signalInformation) (S := stock) (T := 2) (Q := (Q : Measure State))
  · exact fun n _ ↦ (stock_native_adapted n).mono (nativeInformation_le_signalInformation n)
  · intro n _
    by_cases hn : n < 2
    · rw [stock_zero n hn]
      exact integrable_const 0
    · rw [stock_terminal n hn]
      exact integrable_move Q
  · rintro g ⟨φ, hφ, -, rfl⟩
    let b : State := (0, 0)
    have hsec := (hφ 1 (by omega)).measurable
    rw [signalInformation_one] at hsec
    have hB := hsec (measurableSet_singleton (φ 2 b))
    obtain ⟨A, -, hA⟩ := MeasurableSpace.measurableSet_comap.mp hB
    have hb : b ∈ φ 2 ⁻¹' {φ 2 b} := mem_singleton _
    rw [← hA] at hb
    have heq (ω : State) : martingaleTransform φ stock 2 ω = φ 2 b * move ω := by
      rw [stock_transform]
      by_cases h : ω.1 = 1
      · simp [move, h]
      · have hm : ω ∈ φ 2 ⁻¹' {φ 2 b} := by
          rw [← hA]
          change flat ω ∈ A
          have hh : flat ω = flat b := by simp [flat, b, h]
          rw [hh]
          exact hb
        rw [show φ 2 ω = φ 2 b from hm]
    simp_rw [heq]
    rw [integral_const_mul, hmove, mul_zero]

private theorem early_iff (ω : State) (d : Fin 2) :
    Exercise.exerciseTime (ω, d) ≤ ((1 : ℕ) : WithTop ℕ) ↔ d = 0 := by
  rw [Exercise.exerciseTime_le]
  change d.val + 1 ≤ 1 ↔ d = 0
  fin_cases d <;> decide

/-- Every native stopping rule has calibrated exercise value `1/2`: its date-one exercise event
is trivial, so it cannot switch depending on the terminal digital. -/
theorem native_exercise_value {Q : ProbabilityMeasure State}
    (hQ : Q ∈ Nondominated.pricingMeasures priors bookedReturns) {τ : State → Fin 2}
    (hτ : IsStoppingTime nativeInformation (fun ω ↦ Exercise.exerciseTime (ω, τ ω))) :
    (∫ ω, Exercise.terminalPayoff reward (ω, τ ω) ∂(Q : Measure State)) = 1 / 2 := by
  have hset : MeasurableSet[⊥] {ω : State | τ ω = 0} := by
    have h := hτ 1
    rw [nativeInformation_one] at h
    have he : {ω : State | Exercise.exerciseTime (ω, τ ω) ≤ ((1 : ℕ) : WithTop ℕ)} =
        {ω : State | τ ω = 0} :=
      Set.ext fun ω ↦ early_iff ω (τ ω)
    exact he ▸ h
  rw [MeasurableSpace.measurableSet_bot_iff] at hset
  rcases hset with h | h
  · have ht (ω : State) : τ ω = 1 := by
      have hn : τ ω ≠ 0 := by
        intro he
        have hm : ω ∈ {z | τ z = 0} := he
        rw [h] at hm
        exact hm
      have hfin (d : Fin 2) : d ≠ 0 → d = 1 := by fin_cases d <;> decide
      exact hfin _ hn
    simpa [Exercise.terminalPayoff, ht, reward] using calibrated_digital_value hQ
  · have ht (ω : State) : τ ω = 0 := by
      change ω ∈ {z | τ z = 0}
      rw [h]
      exact mem_univ ω
    simp [Exercise.terminalPayoff, ht, reward, integral_const, probReal_univ]

private def signalRule (ω : State) : Fin 2 := if flat ω then 1 else 0

private theorem signalRule_stopping :
    IsStoppingTime signalInformation (fun ω ↦ Exercise.exerciseTime (ω, signalRule ω)) := by
  intro n
  let A (k : ℕ) : Set State := {ω | Exercise.exerciseTime (ω, signalRule ω) ≤ (k : WithTop ℕ)}
  change MeasurableSet[signalInformation n] (A n)
  by_cases h0 : n = 0
  · subst n
    have he : A 0 = ∅ := by
      ext ω
      change Exercise.exerciseTime (ω, signalRule ω) ≤ ((0 : ℕ) : WithTop ℕ) ↔ False
      exact (Exercise.exerciseTime_le (ω, signalRule ω) 0).trans
        (iff_false_intro (Nat.not_succ_le_zero (signalRule ω).val))
    rw [he]
    exact @MeasurableSet.empty State (signalInformation 0)
  · by_cases h1 : n = 1
    · subst n
      rw [signalInformation_one]
      refine MeasurableSpace.measurableSet_comap.mpr ⟨{false}, measurableSet_singleton _, ?_⟩
      ext ω
      change flat ω ∈ ({false} : Set Bool) ↔
        Exercise.exerciseTime (ω, signalRule ω) ≤ ((1 : ℕ) : WithTop ℕ)
      rw [early_iff]
      cases hf : flat ω <;> simp [signalRule, hf]
    · have hn : 2 ≤ n := by omega
      have he : A n = univ := by
        ext ω
        refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ?_⟩
        exact (Exercise.exerciseTime_le (ω, signalRule ω) n).mpr
          ((Nat.succ_le_of_lt (signalRule ω).isLt).trans hn)
      rw [he]
      exact @MeasurableSet.univ State (signalInformation n)

private theorem signal_payoff (ω : State) :
    Exercise.terminalPayoff reward (ω, signalRule ω) = 1 / 2 + (1 / 2 : ℝ) * digital ω := by
  by_cases h : ω.1 = 1 <;> norm_num [Exercise.terminalPayoff, reward, signalRule, flat, h, digital]

private theorem integral_signal_payoff {Q : ProbabilityMeasure State}
    (hQ : Q ∈ Nondominated.pricingMeasures priors bookedReturns) :
    (∫ ω, Exercise.terminalPayoff reward (ω, signalRule ω) ∂(Q : Measure State)) = 3 / 4 := by
  simp_rw [signal_payoff]
  rw [integral_add (integrable_const _) ((integrable_digital Q).const_mul _), integral_const_mul,
    calibrated_digital_value hQ, integral_const, probReal_univ, one_smul]
  norm_num

/-- The signal permits the holder to wait only on the flat branch. The payoff has value `3/4`
under every law calibrated to the digital, as opposed to `1/2` for native stopping rules. -/
theorem signal_exercise_value {Q : ProbabilityMeasure State}
    (hQ : Q ∈ Nondominated.pricingMeasures priors bookedReturns) :
    ∃ τ : State → Fin 2,
      IsStoppingTime signalInformation (fun ω ↦ Exercise.exerciseTime (ω, τ ω)) ∧
        (∫ ω, Exercise.terminalPayoff reward (ω, τ ω) ∂(Q : Measure State)) = 3 / 4 :=
  ⟨signalRule, signalRule_stopping, integral_signal_payoff hQ⟩

private theorem reward_le_envelope (z : State × Fin 2) :
    Exercise.terminalPayoff reward z ≤ 1 / 2 + (1 / 2 : ℝ) * Exercise.lift digital z := by
  by_cases he : z.2 = 0 <;> by_cases hf : z.1.1 = 1 <;>
    norm_num [Exercise.terminalPayoff, Exercise.lift, reward, digital, he, hf]

/-- A single static position of one half of a digital superhedges every exercise date from `3/4`.
No lower capital can cover all dates: the middle branch requires the late reward, and the
opposite stock moves force the average cash-side cost of early exercise. -/
theorem least_exercise_capital :
    IsLeast {x | Exercise.IsSuperhedge 2 nativeInformation stock (fun _ : Unit ↦ digital)
      (fun _ ↦ 1 / 2) reward x} (3 / 4) := by
  classical
  refine ⟨⟨0, Finsupp.single () (1 / 2), fun _ _ _ ↦ stronglyMeasurable_const,
    fun _ _ _ _ _ _ _ ↦ rfl, ⟨0, fun _ _ _ _ ↦ by simp⟩, ?_⟩, ?_⟩
  · intro d ω
    rw [stock_transform, Finsupp.support_single () (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Finset.sum_singleton, Finsupp.single_eq_same]
    change reward (d.val + 1) ω ≤ (3 / 4 : ℝ) +
      (0 * move ω + (1 / 2) * (digital ω - 1 / 2))
    have h := reward_le_envelope (ω, d)
    change reward (d.val + 1) ω ≤ 1 / 2 + (1 / 2 : ℝ) * digital ω at h
    linarith only [h]
  · rintro x ⟨φ, θ, hφ, -, -, hpay⟩
    have hmeas : StronglyMeasurable[nativeInformation 1] (φ 0 2) := hφ 0 1 (by omega)
    rw [nativeInformation_one] at hmeas
    obtain ⟨a, ha⟩ := stronglyMeasurable_bot_iff.mp hmeas
    have hdown := hpay (0 : Fin 2) (0, 0)
    have hup := hpay (0 : Fin 2) (2, 0)
    have hflat := hpay (1 : Fin 2) (1, 0)
    have he (z : State) : (∑ k ∈ θ.support, θ k * (digital z - (1 / 2 : ℝ))) =
        θ () * (digital z - 1 / 2) := by
      by_cases hu : () ∈ θ.support
      · exact Finset.sum_eq_single_of_mem () hu (fun k _ hk ↦ (hk (Subsingleton.elim _ _)).elim)
      · have ht : θ () = 0 := Finsupp.notMem_support_iff.mp hu
        have hs : θ.support = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun k ↦ by
          rw [show k = () from Subsingleton.elim _ _]
          exact hu
        simp [ht, hs]
    simp only [stock_transform, ha, he] at hdown hup hflat
    norm_num [move, reward, digital] at hdown hup hflat
    linarith

/-- The same least exercise capital prices the booked terminal reward on the canonical
state/date space. This uses the nonanticipating exercise-to-European strategy reduction;
it does not use a finite-state duality on the underlying state space. -/
theorem least_augmented_exercise_capital :
    IsLeast {x | ∃ g ∈ quotedGainsSubmodule (Exercise.filtration 2 nativeInformation)
        (fun n ↦ Exercise.lift (stock n)) 2 (fun _ : Unit ↦ Exercise.lift digital) (fun _ ↦ 1 / 2),
        ∀ z, Exercise.terminalPayoff reward z ≤ x + g z} (3 / 4) := by
  have h : {x | Exercise.IsSuperhedge 2 nativeInformation stock (fun _ : Unit ↦ digital)
      (fun _ ↦ 1 / 2) reward x} = {x | ∃ g ∈ quotedGainsSubmodule
      (Exercise.filtration 2 nativeInformation) (fun n ↦ Exercise.lift (stock n)) 2
      (fun _ : Unit ↦ Exercise.lift digital) (fun _ ↦ 1 / 2),
      ∀ z, Exercise.terminalPayoff reward z ≤ x + g z} :=
    ext fun _ ↦ Exercise.isSuperhedge_iff
  rw [← h]
  exact least_exercise_capital

/-- The same `3/4` capital is least when the augmented hedge is required only quasi-surely under
the projected family. In this particular market every state-date pair is tested by some prior. -/
theorem least_quasiSure_augmented_exercise_capital :
    IsLeast {x | ∃ g ∈ quotedGainsSubmodule (Exercise.filtration 2 nativeInformation)
        (fun n ↦ Exercise.lift (stock n)) 2 (fun _ : Unit ↦ Exercise.lift digital) (fun _ ↦ 1 / 2),
        ∀ Q ∈ Exercise.liftedPriors 2 priors,
          ∀ᵐ z ∂(Q : Measure (State × Fin 2)), Exercise.terminalPayoff reward z ≤ x + g z}
        (3 / 4) := by
  have hs (x : ℝ) :
      Exercise.IsQuasiSureSuperhedge 2 nativeInformation stock (fun _ : Unit ↦ digital)
        (fun _ ↦ 1 / 2) reward priors x ↔
      Exercise.IsSuperhedge 2 nativeInformation stock (fun _ : Unit ↦ digital)
        (fun _ ↦ 1 / 2) reward x := by
    constructor
    · rintro ⟨φ, θ, hφ, hp, hK, hpay⟩
      exact ⟨φ, θ, hφ, hp, hK, fun d ↦ qs_iff_forall.1 fun P hP ↦ hpay P hP d⟩
    · rintro ⟨φ, θ, hφ, hp, hK, hpay⟩
      exact ⟨φ, θ, hφ, hp, hK, fun P _ d ↦ ae_of_all (P : Measure State) (hpay d)⟩
  convert least_exercise_capital using 1
  ext x
  exact (Exercise.isQuasiSureSuperhedge_iff priors).symm.trans (hs x)

/-- Pushing a calibrated state law through the signal stopping rule attains `3/4` in the
canonical augmented market. The pushforward belongs to the lifted family and really prices
the stock and the digital at the augmented filtration. -/
theorem exists_calibrated_graph_attaining {Q : ProbabilityMeasure State}
    (hQ : Q ∈ Nondominated.pricingMeasures priors bookedReturns) :
    ∃ τ : State → Fin 2,
      IsStoppingTime signalInformation (fun ω ↦ Exercise.exerciseTime (ω, τ ω)) ∧
      let R := Q.map (fun ω ↦ (ω, τ ω))
      R ∈ Exercise.liftedPriors 2 priors ∧
        (R : Measure (State × Fin 2)) ∈ quoteCalibratedMartingaleMeasures
          (Exercise.filtration 2 nativeInformation) (R : Measure (State × Fin 2))
          (fun n ↦ Exercise.lift (stock n)) 2 (fun _ : Unit ↦ Exercise.lift digital) (fun _ ↦ 1 / 2) ∧
        (∫ z, Exercise.terminalPayoff reward z ∂(R : Measure (State × Fin 2))) = 3 / 4 := by
  refine ⟨signalRule, signalRule_stopping, Exercise.map_stoppingGraph_mem_liftedPriors
    (mem_univ Q) signalRule_stopping, Exercise.map_stoppingGraph_quoteCalibrated
    nativeInformation_le_signalInformation (fun n _ ↦ stock_native_adapted n)
    (signal_market_calibrated hQ) signalRule_stopping, ?_⟩
  change (∫ z, Exercise.terminalPayoff reward z
      ∂Measure.map (fun ω ↦ (ω, signalRule ω)) (Q : Measure State)) = 3 / 4
  rw [(Exercise.measurableEmbedding_stoppingGraph signalRule_stopping).integral_map]
  exact integral_signal_payoff hQ

/-- Among the lifted priors that keep the stock a martingale in the augmented filtration and
price the digital at its quote, the greatest exercise value is `3/4`. Each candidate is
compared with itself for equivalence; no common dominating prior is required. -/
theorem greatest_calibrated_augmented_exercise_value :
    IsGreatest ((fun R : ProbabilityMeasure (State × Fin 2) ↦
      ∫ z, Exercise.terminalPayoff reward z ∂(R : Measure (State × Fin 2))) ''
      {R ∈ Exercise.liftedPriors 2 priors |
        (R : Measure (State × Fin 2)) ∈ quoteCalibratedMartingaleMeasures
          (Exercise.filtration 2 nativeInformation) (R : Measure (State × Fin 2))
          (fun n ↦ Exercise.lift (stock n)) 2 (fun _ : Unit ↦ Exercise.lift digital)
          (fun _ ↦ 1 / 2)}) (3 / 4) := by
  obtain ⟨Q, hQ, -⟩ := calibrated_family_covers_priors (pointLaw (1, 0)) (mem_univ _)
  obtain ⟨τ, -, hRprior, hRcal, hprice⟩ := exists_calibrated_graph_attaining hQ
  refine ⟨⟨Q.map (fun ω ↦ (ω, τ ω)), ⟨hRprior, hRcal⟩, hprice⟩, ?_⟩
  rintro _ ⟨R, ⟨-, hR⟩, rfl⟩
  have hd := hR.2 ()
  have hm : Measurable (Exercise.terminalPayoff reward : State × Fin 2 → ℝ) := by
    change Measurable (fun z : State × Fin 2 ↦
      if z.2.val + 1 = 1 then (1 / 2 : ℝ) else digital z.1)
    have hdate := (measurable_of_finite (fun d : Fin 2 ↦ d.val + 1)).comp
      (measurable_snd : Measurable (Prod.snd : State × Fin 2 → Fin 2))
    exact Measurable.ite (hdate (measurableSet_singleton 1)) measurable_const
      (measurable_digital.comp measurable_fst)
  have hi : Integrable (Exercise.terminalPayoff reward) (R : Measure (State × Fin 2)) :=
    .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      by_cases he : z.2 = 0 <;> by_cases hf : z.1.1 = 1 <;>
        norm_num [Exercise.terminalPayoff, reward, digital, he, hf])
  calc
    _ ≤ ∫ z, (1 / 2 : ℝ) + (1 / 2 : ℝ) * Exercise.lift digital z
        ∂(R : Measure (State × Fin 2)) :=
      integral_mono hi ((integrable_const _).add (hd.1.const_mul _)) reward_le_envelope
    _ = 3 / 4 := by
      rw [integral_add (integrable_const _) (hd.1.const_mul _), integral_const_mul,
        hd.2, integral_const, probReal_univ, one_smul]
      norm_num

end Exercise

end MathFinLib.Examples.NondominatedExercise
