/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Init
public import MathFinLib.Choice.Portfolio.MarketSharpeFrontier
public import MathFinLib.Choice.Portfolio.PricingFactor
public import MathFinLib.Choice.Portfolio.PricingFactorEquivalence
public import MathFinLib.Choice.Portfolio.PricingFactorSDF
public import MathFinLib.Pricing.Market

/-!
# The pricing factor of a market with a pricing measure

`Choice.Portfolio.PricingFactor` derives a single pricing factor from `ExcessArbitrageFree`, a
statement about the reference measure `P` alone. This module connects it to the market
definitions.

* A pricing measure `Q` (`Market.IsPricingMeasure`) with a deterministic numéraire and constant
  nonzero initial quotes makes the excess gross returns `grossReturn i T - Rf`, with
  `Rf = f T / f 0`, arbitrage-free for `P` (`Market.IsPricingMeasure.excessArbitrageFree`). The
  proof uses only the mutual absolute continuity of `Q` and `P` on `𝓕 T` and the martingale
  property of the deflated assets: no density process, square integrability of a density or
  positivity of a stochastic discount factor is assumed. A portfolio that is nonnegative and
  costs nothing has `Q`-mean zero, hence is zero `Q`-almost surely, hence `P`-almost surely.
* With square-integrable returns the two steps give pricing weights
  (`Market.IsPricingMeasure.exists_isPricingWeights`).
* **Hansen–Jagannathan as a special case.** `Market.exists_hansenJagannathanFrontier` assumes a
  finite state space, a signed SDF and a nonzero premium, and delivers a tangent portfolio `w`.
  On a finite probability space with measurable singletons, a market signed SDF is square
  integrable and induces `IsExcessSDF` for the excess gross returns
  (`Market.IsSignedSDF.isExcessSDF`). The market definition also requires constant nonzero
  initial quotes. If `rf ≠ 0`, `Market.exists_isPricingWeights_of_signedSDF` yields pricing
  weights without the nonzero-premium assumption. Conversely, pricing weights give the
  signed discount factor `K = pricingKernel` for those excess returns
  (`isExcessSDF_pricingKernel`); with the initial-quote condition, it is a market signed SDF.
  Every least-variance market signed SDF equals `K` almost surely
  (`Market.IsSignedSDF.ae_eq_pricingKernel_of_minimal`). The traded kernel may be negative.
* **Scope of the generalisation.** The above market-SDF bridge uses the finite-state
  `Market.IsSignedSDF` setting. The pricing-factor existence, signed-SDF equivalence and
  least-variance property themselves hold for square-integrable excess payoffs on arbitrary
  probability spaces (`PricingFactor.lean`, `PricingFactorSDF.lean`). For `Rf > 0` the
  existence of a strictly positive SDF is equivalent to no arbitrage in that general setting
  (`excessArbitrageFree_iff_exists_pos_isExcessSDF` in `PricingFactorEquivalence.lean`).

## Main results

* `Market.IsPricingMeasure.excessArbitrageFree`: a pricing measure excludes arbitrage among the
  excess gross returns.
* `Market.IsPricingMeasure.exists_isPricingWeights`: pricing weights from a pricing measure.
* `Market.IsSignedSDF.isExcessSDF`, `Market.exists_isPricingWeights_of_signedSDF`: a market signed
  SDF is an `IsExcessSDF`, and gives pricing weights.
* `Market.IsSignedSDF.ae_eq_pricingKernel_of_minimal`: the least-variance signed SDF is the traded
  kernel.
* `Market.IsSignedSDF.excessArbitrageFree_of_pos`: a strictly positive signed SDF excludes
  arbitrage (compare `IsSignedSDF.isCentringMeasure_withDensity`).

## References

* [L. P. Hansen and R. Jagannathan, *Implications of security market data for models of dynamic
  economies*][HansenJagannathan1991]
* [S. A. Ross, *The arbitrage theory of capital asset pricing*][Ross1976]

## Tags

pricing measure, no arbitrage, pricing factor, Hansen–Jagannathan frontier, tangent portfolio,
MSC 91G15, JEL G12
-/

@[expose] public section

namespace MathFinLib.Market

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {ι Ω : Type*} [MeasurableSpace Ω] {M : Market ι Ω} {T : ℝ≥0} {Q : Measure Ω}

/-- Under a pricing measure an event known at `T` is `Q`-null exactly when it is `P`-null. -/
theorem IsPricingMeasure.measure_eq_zero_iff (hQ : M.IsPricingMeasure T Q) {A : Set Ω}
    (hA : MeasurableSet[M.𝓕 T] A) : M.P A = 0 ↔ Q A = 0 := by
  constructor
  · intro h
    have h1 : M.P.trim (M.𝓕.le T) A = 0 := by rwa [trim_measurableSet_eq _ hA]
    have h2 := hQ.ac h1
    rwa [trim_measurableSet_eq _ hA] at h2
  · intro h
    have h1 : Q.trim (M.𝓕.le T) A = 0 := by rwa [trim_measurableSet_eq _ hA]
    have h2 := hQ.ac' h1
    rwa [trim_measurableSet_eq _ hA] at h2

/-- **A pricing measure excludes arbitrage among the excess gross returns.** Let `Q` be a pricing
measure up to `T` in a market with deterministic numéraire `f` and constant nonzero initial
quotes. Then no portfolio of the excess gross returns `grossReturn i T - f T / f 0` is an
arbitrage for the reference measure `P`. No density of `Q` with respect to `P` is used, so no
integrability of a density and no positivity of a stochastic discount factor is assumed. -/
theorem IsPricingMeasure.excessArbitrageFree [Fintype ι] [Nonempty Ω]
    (hQ : M.IsPricingMeasure T Q) (f : ℝ≥0 → ℝ) (hN : ∀ τ ω, M.numeraire τ ω = f τ)
    (hquote : ∀ i, ∃ c : ℝ, c ≠ 0 ∧ ∀ ω, M.asset i 0 ω = c) :
    ExcessArbitrageFree M.P fun i ω => M.grossReturn i T ω - f T / f 0 := by
  classical
  have := hQ.isProb
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hf : ∀ t, 0 < f t := fun t => hN t ω₀ ▸ M.numeraire_pos t ω₀
  choose c hc0 hc using hquote
  have hN₀ : ∀ ω, M.numeraire 0 ω = f 0 := fun ω => hN 0 ω
  have hdef : ∀ ω, M.deflator T ω = f 0 / f T := fun ω => deflator_of_numeraire hN T ω
  have hasInt : ∀ i, Integrable (M.asset i T) Q := fun i => by
    have hint := hQ.integrable_deflator_mul_asset hN₀ i
    refine (hint.const_mul (f T / f 0)).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [hdef ω]
    field_simp [(hf 0).ne', (hf T).ne']
  have hgrEq : ∀ i ω, M.grossReturn i T ω = M.asset i T ω / c i := fun i ω => by
    simp only [grossReturn, hc i ω]
  have hgr : ∀ i, Integrable (fun ω => M.grossReturn i T ω) Q := fun i => by
    simpa only [hgrEq] using (hasInt i).div_const (c i)
  have hmean : ∀ i, ∫ ω, M.grossReturn i T ω ∂Q = f T / f 0 := fun i => by
    have hval := hQ.integral_deflator_mul_asset_of_ae_eq hN₀ i (x₀ := c i)
      (Filter.Eventually.of_forall (hc i)) le_rfl
    have hasset : ∫ ω, M.asset i T ω ∂Q = f T / f 0 * c i := by
      rw [← hval, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [hdef ω]
      field_simp [(hf 0).ne', (hf T).ne']
    simp only [hgrEq, integral_div, hasset]
    field_simp [hc0 i]
  intro w hw
  simp only [hgrEq] at hw ⊢
  set Y : Ω → ℝ := fun ω => ∑ i, w i * (M.asset i T ω / c i - f T / f 0) with hY
  have hgr' : ∀ i, Integrable (fun ω => M.asset i T ω / c i - f T / f 0) Q := fun i =>
    ((hasInt i).div_const (c i)).sub (integrable_const _)
  have hYint : Integrable Y Q :=
    integrable_finsetSum _ fun i _ => (hgr' i).const_mul (w i)
  have hYmean : ∫ ω, Y ω ∂Q = 0 := by
    rw [hY, integral_finsetSum _ fun i _ => (hgr' i).const_mul (w i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := hmean i
    simp only [hgrEq, integral_div] at h
    rw [integral_const_mul, integral_sub ((hasInt i).div_const (c i)) (integrable_const _),
      integral_div, integral_const, probReal_univ, one_smul]
    rw [h, sub_self, mul_zero]
  have hmeas : Measurable[M.𝓕 T] Y := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have ha := (M.asset_adapted i T).measurable
    exact ((ha.div_const (c i)).sub_const (f T / f 0)).const_mul (w i)
  have hnonneg : ∀ᵐ ω ∂Q, 0 ≤ Y ω := by
    rw [ae_iff]
    have hA : MeasurableSet[M.𝓕 T] {ω | ¬ 0 ≤ Y ω} := by
      have : {ω | ¬ 0 ≤ Y ω} = Y ⁻¹' Set.Iio 0 := by
        ext ω
        simp
      rw [this]
      exact hmeas measurableSet_Iio
    exact (hQ.measure_eq_zero_iff hA).1 (ae_iff.1 hw)
  have hzero : ∀ᵐ ω ∂Q, Y ω = 0 := by
    have := (integral_eq_zero_iff_of_nonneg_ae hnonneg hYint).1 hYmean
    filter_upwards [this] with ω h
    simpa using h
  rw [ae_iff]
  have hB : MeasurableSet[M.𝓕 T] {ω | ¬ Y ω = 0} := by
    have : {ω | ¬ Y ω = 0} = Y ⁻¹' {0}ᶜ := by
      ext ω
      simp
    rw [this]
    exact hmeas (measurableSet_singleton 0).compl
  exact (hQ.measure_eq_zero_iff hB).2 (ae_iff.1 hzero)

/-- **Pricing weights from a pricing measure.** In a market with a pricing measure, a
deterministic numéraire, constant nonzero initial quotes and square-integrable gross returns,
there are portfolio weights `b` such that the payoff `∑ j, b j • (grossReturn j T - Rf)`, with
`Rf = f T / f 0`, prices every asset in covariance form. The pricing-measure hypothesis enters only
through `IsPricingMeasure.excessArbitrageFree`. -/
theorem IsPricingMeasure.exists_isPricingWeights [Fintype ι] [Nonempty Ω]
    [IsProbabilityMeasure M.P] (hQ : M.IsPricingMeasure T Q) (f : ℝ≥0 → ℝ)
    (hN : ∀ τ ω, M.numeraire τ ω = f τ) (hquote : ∀ i, ∃ c : ℝ, c ≠ 0 ∧ ∀ ω, M.asset i 0 ω = c)
    (hR : ∀ i, MemLp (M.grossReturn i T) 2 M.P) :
    ∃ b : ι → ℝ, IsPricingWeights M.P (fun i ω => M.grossReturn i T ω - f T / f 0) b := by
  have hX : ∀ i, MemLp (fun ω => M.grossReturn i T ω - f T / f 0) 2 M.P :=
    fun i => (hR i).sub (memLp_const _)
  exact (exists_isPricingWeights_iff hX).2
    (zeroVarianceZeroPremium_of_excessArbitrageFree hX (hQ.excessArbitrageFree f hN hquote))

/-- A signed SDF of the market is a square-integrable signed discount factor for the excess gross
returns `grossReturn i T - rf`. -/
theorem IsSignedSDF.isExcessSDF [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure M.P]
    {rf : ℝ} {m₀ : Ω → ℝ} (h₀ : M.IsSignedSDF T rf m₀) :
    IsExcessSDF M.P (fun i ω => M.grossReturn i T ω - rf) rf m₀ :=
  ⟨MemLp.of_discrete, h₀.mean, h₀.prices⟩

/-- **A signed SDF gives pricing weights.** On a finite probability space, a signed SDF at a
riskless return `rf ≠ 0` gives weights `b` such that the payoff `∑ j, b j • (grossReturn j T - rf)`
prices every excess gross return in covariance form. Neither a nonzero premium nor tangency enters;
the tangent portfolio of `Market.exists_hansenJagannathanFrontier` is a multiple of such weights
(`isPricingWeights_smul_of_isTangent`, `IsPricingWeights.isTangentPortfolioN`). -/
theorem exists_isPricingWeights_of_signedSDF [Fintype ι] [Finite Ω] [MeasurableSingletonClass Ω]
    [IsProbabilityMeasure M.P] {rf : ℝ} {m₀ : Ω → ℝ} (h₀ : M.IsSignedSDF T rf m₀)
    (hrf : rf ≠ 0) :
    ∃ b : ι → ℝ, IsPricingWeights M.P (fun i ω => M.grossReturn i T ω - rf) b :=
  exists_isPricingWeights_of_isExcessSDF (fun _ => MemLp.of_discrete) hrf h₀.isExcessSDF

/-- **The least-variance signed SDF is the traded kernel.** If `m` is a signed SDF with no larger
variance than any signed SDF of the market (the Hansen–Jagannathan kernel) and `b` are pricing
weights, then `m` equals `pricingKernel` of the pricing factor `∑ j, b j • (grossReturn j T - rf)`
almost surely. -/
theorem IsSignedSDF.ae_eq_pricingKernel_of_minimal [Fintype ι] [Finite Ω]
    [MeasurableSingletonClass Ω] [IsProbabilityMeasure M.P] {rf : ℝ} {m : Ω → ℝ}
    (hm : M.IsSignedSDF T rf m) (hrf : rf ≠ 0)
    (hmin : ∀ k, M.IsSignedSDF T rf k → Var[m; M.P] ≤ Var[k; M.P]) {b : ι → ℝ}
    (hb : IsPricingWeights M.P (fun i ω => M.grossReturn i T ω - rf) b) :
    m =ᵐ[M.P] pricingKernel M.P rf (∑ j, b j • fun ω => M.grossReturn j T ω - rf) := by
  have hX : ∀ i, MemLp (fun ω => M.grossReturn i T ω - rf) 2 M.P := fun _ => MemLp.of_discrete
  have hK := isExcessSDF_pricingKernel hX hrf hb
  have hKs : M.IsSignedSDF T rf
      (pricingKernel M.P rf (∑ j, b j • fun ω => M.grossReturn j T ω - rf)) :=
    ⟨hm.initial_quote, hK.mean, hK.prices⟩
  exact hm.isExcessSDF.ae_eq_pricingKernel_of_variance_le hX hrf hb (hmin _ hKs)

/-- **A strictly positive signed SDF excludes arbitrage** among the excess gross returns; the
proof is `excessArbitrageFree_of_isExcessSDF_pos`, and the equivalent martingale measure of
`IsSignedSDF.isCentringMeasure_withDensity` is the same statement in measure form. -/
theorem IsSignedSDF.excessArbitrageFree_of_pos [Fintype ι] [Finite Ω]
    [MeasurableSingletonClass Ω] [IsProbabilityMeasure M.P] {rf : ℝ} {m : Ω → ℝ}
    (hm : M.IsSignedSDF T rf m) (hpos : ∀ ω, 0 < m ω) :
    ExcessArbitrageFree M.P fun i ω => M.grossReturn i T ω - rf :=
  excessArbitrageFree_of_isExcessSDF_pos (fun _ => MemLp.of_discrete) hm.isExcessSDF
    (ae_of_all _ hpos)

end MathFinLib.Market
