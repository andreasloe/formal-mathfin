/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Init
public import MathFinLib.Choice.Portfolio.CAPMEquilibrium
public import MathFinLib.Choice.Portfolio.PricingFactorSDF
public import MathFinLib.Pricing.FTAP.FTAPOnePeriodVector

/-!
# No arbitrage, discount factors and the security market line: two equivalences

Finitely many square-integrable excess payoffs `X i = R i - Rf` on an arbitrary probability space.
The gross return `R i` is the payoff from investing one unit in asset `i`; the riskless gross
return is `Rf`. Thus an excess payoff `X i` costs zero initially.
We call `D` a stochastic discount factor when the price of a traded terminal payoff `Y`
is `p(Y) = E[D * Y]`. With `Rf ≠ 0`, pricing the riskless unit payoff and the excess payoffs
requires `E[D] = 1 / Rf` and `E[D * X i] = 0`, respectively. We require `D` to be square
integrable; we do not require positivity until the second equivalence.
This module assembles `PricingFactor.lean`, `PricingFactorSDF.lean` and the one-period fundamental
theorem of asset pricing (`Pricing/FTAP/FTAPOnePeriodVector.lean`) into two equivalence theorems.
It proves nothing about the FTAP again: `OnePeriodVector.ftap_one_period_vector` and the logistic
density behind `exists_isEMM_of_noArbitrage_integrable` are used as they are.

**First equivalence** (`pricingFactor_equivalence`, `exists_isSML_iff`). For `Rf ≠ 0`, the first
three statements are equivalent; the fourth joins them when at least one premium is nonzero:

* every traded excess payoff of variance zero has expected value zero (`ZeroVarianceZeroPremium`);
* a covariance pricing factor `E[X i] = Cov(X i, G)` with `G` traded exists (`IsPricingWeights`);
* a square-integrable signed discount factor `D` with `E[D] = 1 / Rf`, `E[D X i] = 0` exists
  (`IsExcessSDF`), hence `E[D * payoff] = 0` for every traded excess payoff;
* a traded reference excess payoff `Z = ∑ i, w i • X i` with `Var Z > 0` exists for which the
  generalised security market line `E[X i] = Cov(X i, Z) * E[Z] / Var Z` holds (`IsSML`).

**Which reference payoff gives the line?** Given a traded pricing factor `G` and a nonzero
premium for some asset, the security market line holds for a traded excess payoff `Z` if and
only if `Z` is almost surely a nonzero multiple of `G` (`isSML_iff_exists_smul`).
Such a `Z` necessarily has positive variance. Define the normalised traded pricing kernel
`m = 1 + E[G] - G`, called the price portfolio here. Then
`Z = c * ((1 + E[G]) - m)` almost surely, with `c ≠ 0`
(`isSML_iff_exists_smul_normalisedKernel`). Thus `Z` is a combination of the payoff `m` and
the riskless unit payoff, financed at zero cost. The unit-cost reference return is `Rf + Z`,
not `m`. Rescaling the risky exposure by `a ≠ 0`, with the remainder invested in the riskless
asset, rescales `Z` and leaves the line unchanged (`isSML_smul_iff`). If all premia vanish,
the algebraic line (with Lean's totalised division) holds for every `Z`
(`isSML_of_premia_zero`), and no proportionality to a nonzero multiple of `G ≡ 0` is claimed
(`not_exists_smul_of_premia_zero`).

**Second equivalence** (`noArbitrage_equivalence`). For measurable excess payoffs and `Rf > 0`,
absence of arbitrage, existence of a centring (pricing) measure equivalent to `P`, and existence
of an almost surely strictly positive square-integrable discount factor are equivalent.
A positive factor yields the measure with density `Rf * D` with respect to `P`.
Conversely the FTAP's bounded, normalised logistic density divided by `Rf` yields such a factor;
no extra square-integrability assumption on an arbitrary pricing-measure density is needed.
All square-integrable discount factors have the form `D = K + H` with `K = m / Rf`
(`pricingKernel`) the almost surely unique traded kernel and `H`
orthogonal to the constants and to all traded payoffs (`isExcessSDF_iff_exists_orthogonal`).
Given pricing weights, no arbitrage holds exactly when some such `K + H` is almost surely positive
(`excessArbitrageFree_iff_exists_pos_kernel_add`). In a complete market `H = 0` and the condition
reads `K > 0` (`excessArbitrageFree_iff_pricingKernel_pos_of_complete`).

**What is not claimed.** The first equivalence does not give no arbitrage: the security market
line, a pricing factor or a signed discount factor can exist while arbitrage is possible, and the
traded kernel `K` can be negative in an arbitrage-free market, where only some other `K + H` is
positive (`MathFinLibExamples.Applications.SinglePricingFactor`). The line is thus a *pricing*
statement and says nothing about preferences or equilibrium. The CAPM adds the identification of
the reference portfolio with the market portfolio, and Roll's critique is that the linear
beta relation is equivalent to mean–variance efficiency of the reference portfolio, so it cannot
test the CAPM unless the market portfolio is observed. The existence of a pricing factor is not
due to Roll.

## Main definitions

* `IsSML`: the generalised security market line for the traded reference portfolio `w`.
* `excessVector`: the `EuclideanSpace`-valued one-period excess return used by the FTAP.

## Main results

* `pricingFactor_equivalence`, `exists_isSML_iff`, `isSML_iff_exists_smul`.
* `exists_pos_isExcessSDF_of_excessArbitrageFree`, `noArbitrage_equivalence`.
* `isExcessSDF_iff_exists_orthogonal`, `excessArbitrageFree_iff_exists_pos_kernel_add`.

## References

* [R. Roll, *A critique of the asset pricing theory's tests Part I: On past and potential
  testability of the theory*][Roll1977]
* [S. A. Ross, *The arbitrage theory of capital asset pricing*][Ross1976]
* [L. P. Hansen and R. Jagannathan, *Implications of security market data for models of dynamic
  economies*][HansenJagannathan1991]
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.2 (one-period FTAP).

## Tags

security market line, stochastic discount factor, fundamental theorem of asset pricing,
no arbitrage, pricing factor, MSC 91G10, MSC 91G15, JEL G12
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {Rf : ℝ}

/-! ### The first equivalence -/

/-- **First equivalence.** Zero premium on zero-variance portfolios, a covariance pricing factor and
a square-integrable signed discount factor are equivalent. -/
theorem pricingFactor_equivalence (hX : ∀ i, MemLp (X i) 2 P) (hRf : Rf ≠ 0) :
    List.TFAE [ZeroVarianceZeroPremium P X, ∃ b, IsPricingWeights P X b,
      ∃ D, IsExcessSDF P X Rf D] := by
  tfae_have 1 ↔ 2 := (exists_isPricingWeights_iff hX).symm
  tfae_have 2 ↔ 3 := (exists_isExcessSDF_iff hX hRf).symm
  tfae_finish

/-- **The generalised security market line** for the traded reference portfolio `w`, with excess
return `Z = ∑ k, w k • X k`: `E[X i] = Cov(X i, Z) * (E[Z] / Var Z)`. -/
def IsSML (P : Measure Ω) (X : ι → Ω → ℝ) (w : ι → ℝ) : Prop :=
  ∀ i, ∫ ω, X i ω ∂P = cov[X i, ∑ k, w k • X k; P] *
    ((∫ ω, (∑ k, w k • X k) ω ∂P) / Var[∑ k, w k • X k; P])

theorem sum_smul_smul (c : ℝ) (w : ι → ℝ) :
    (∑ j, (c • w) j • X j) = c • ∑ j, w j • X j := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul]

omit [IsProbabilityMeasure P] in
/-- The security market line for `w` says that the scaled position `(E[Z] / Var Z) • w` is a set of
pricing weights. -/
theorem isSML_iff_isPricingWeights (w : ι → ℝ) :
    IsSML P X w ↔ IsPricingWeights P X
      (((∫ ω, (∑ k, w k • X k) ω ∂P) / Var[∑ k, w k • X k; P]) • w) := by
  rw [isPricingWeights_smul_iff]
  exact forall_congr' fun i => by rw [mul_comm]

theorem covariance_congr_ae' {U V U' V' : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hU' : MemLp U' 2 P) (hV' : MemLp V' 2 P) (h1 : U =ᵐ[P] U') (h2 : V =ᵐ[P] V') :
    cov[U, V; P] = cov[U', V'; P] := by
  rw [covariance_eq_sub hU hV, covariance_eq_sub hU' hV', integral_congr_ae (h1.mul h2),
    integral_congr_ae h1, integral_congr_ae h2]

omit [IsProbabilityMeasure P] in
/-- **Scale invariance of the line.** Rescaling the reference excess return by `a ≠ 0` leaves the
line unchanged. Mixing the reference portfolio with the riskless asset in proportion `a` rescales
its excess return by `a`. -/
theorem isSML_smul_iff (hX : ∀ i, MemLp (X i) 2 P) {a : ℝ} (ha : a ≠ 0) (w : ι → ℝ) :
    IsSML P X (a • w) ↔ IsSML P X w := by
  have hZ : MemLp (∑ k, w k • X k) 2 P := memLp_finsetSum' _ fun k _ => (hX k).const_smul (w k)
  have hint : ∫ ω, (a • ∑ k, w k • X k) ω ∂P = a * ∫ ω, (∑ k, w k • X k) ω ∂P := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact integral_const_mul a _
  have hvar : Var[a • ∑ k, w k • X k; P] = a ^ 2 * Var[∑ k, w k • X k; P] :=
    variance_smul a _ P
  unfold IsSML
  refine forall_congr' fun i => ?_
  rw [sum_smul_smul, covariance_smul_right, hint, hvar]
  have key : ∀ c e v : ℝ, a * c * (a * e / (a ^ 2 * v)) = c * (e / v) := by
    intro c e v
    by_cases hv : v = 0
    · simp [hv]
    · field_simp
  rw [key]

/-- **Zero premia.** If every expected excess payoff vanishes, the line holds for every reference
portfolio, including those with zero variance or zero mean. -/
theorem isSML_of_premia_zero (hX : ∀ i, MemLp (X i) 2 P) (hμ : ∀ i, ∫ ω, X i ω ∂P = 0)
    (w : ι → ℝ) : IsSML P X w := by
  intro i
  rw [hμ i, integral_portfolio_eq hX w]
  simp [hμ]

/-- **The reference portfolio is a multiple of the pricing factor.** Let `G = ∑ j, b j • X j` be a
pricing factor and let some premium be nonzero. For a traded reference portfolio `Z` of positive
variance, the security market line holds for `Z` if and only if `Z` is almost surely a nonzero
multiple of `G`. This uses the almost sure uniqueness of the pricing factor. -/
theorem isSML_iff_exists_smul (hX : ∀ i, MemLp (X i) 2 P) {b : ι → ℝ}
    (hb : IsPricingWeights P X b) (hμ : ∃ i, ∫ ω, X i ω ∂P ≠ 0) (w : ι → ℝ) :
    IsSML P X w ↔ ∃ c : ℝ, c ≠ 0 ∧ (∑ k, w k • X k) =ᵐ[P] c • ∑ j, b j • X j := by
  have hZ : MemLp (∑ k, w k • X k) 2 P := memLp_finsetSum' _ fun k _ => (hX k).const_smul (w k)
  have hG : MemLp (∑ j, b j • X j) 2 P := memLp_finsetSum' _ fun j _ => (hX j).const_smul (b j)
  constructor
  · intro hS
    set c0 := (∫ ω, (∑ k, w k • X k) ω ∂P) / Var[∑ k, w k • X k; P] with hc0
    have hc0ne : c0 ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ := hμ
      apply hi
      have h1 : ∫ ω, X i ω ∂P = cov[X i, ∑ k, w k • X k; P] * c0 := hS i
      rw [h1, h0, mul_zero]
    have hP := (isSML_iff_isPricingWeights w).1 hS
    have hae := pricingFactor_ae_eq hX hb hP
    refine ⟨c0⁻¹, inv_ne_zero hc0ne, ?_⟩
    filter_upwards [hae] with ω hω
    rw [sum_smul_smul] at hω
    have : (∑ j, b j • X j) ω = c0 * (∑ k, w k • X k) ω := hω
    change (∑ k, w k • X k) ω = c0⁻¹ * (∑ j, b j • X j) ω
    rw [this]
    field_simp
  · rintro ⟨c, hc, hae⟩
    have hcG : MemLp (c • ∑ j, b j • X j) 2 P := hG.const_smul c
    have hVG : 0 < Var[∑ j, b j • X j; P] := variance_pricingFactor_pos hX b hb hμ
    have hEG := integral_pricingFactor_eq_variance hX b hb
    have hEZ : ∫ ω, (∑ k, w k • X k) ω ∂P = c * Var[∑ j, b j • X j; P] := by
      rw [integral_congr_ae hae, ← hEG]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact integral_const_mul c _
    have hVZ : Var[∑ k, w k • X k; P] = c * (c * Var[∑ j, b j • X j; P]) := by
      rw [← covariance_self hZ.aemeasurable,
        covariance_congr_ae' hZ hZ hcG hcG hae hae, covariance_smul_left,
        covariance_smul_right, covariance_self hG.aemeasurable]
    intro i
    have hcov : cov[X i, ∑ k, w k • X k; P] = c * cov[X i, ∑ j, b j • X j; P] := by
      rw [covariance_congr_ae' (hX i) hZ (hX i) hcG Filter.EventuallyEq.rfl hae,
        covariance_smul_right]
    have hV0 := hVG.ne'
    have hq : c * Var[∑ j, b j • X j; P] / (c * (c * Var[∑ j, b j • X j; P])) = c⁻¹ := by
      field_simp
    rw [hcov, hEZ, hVZ, hq, ← hb i]
    field_simp

/-- **The security market line in terms of the price portfolio.** With `m = 1 + E[G] - G` the
normalised kernel of the pricing factor, the line holds for `Z` exactly when `Z` is almost surely
`c * ((1 + E[G]) - m)` with `c ≠ 0`: a combination of the price portfolio and the riskless unit
payoff. -/
theorem isSML_iff_exists_smul_normalisedKernel (hX : ∀ i, MemLp (X i) 2 P) {b : ι → ℝ}
    (hb : IsPricingWeights P X b) (hμ : ∃ i, ∫ ω, X i ω ∂P ≠ 0) (w : ι → ℝ) :
    IsSML P X w ↔ ∃ c : ℝ, c ≠ 0 ∧ (∑ k, w k • X k) =ᵐ[P]
      fun ω => c * ((1 + ∫ a, (∑ j, b j • X j) a ∂P) - normalisedKernel P (∑ j, b j • X j) ω) := by
  have e : ∀ c : ℝ, (c • ∑ j, b j • X j) = fun ω =>
      c * ((1 + ∫ a, (∑ j, b j • X j) a ∂P) - normalisedKernel P (∑ j, b j • X j) ω) := by
    intro c
    funext ω
    simp only [normalisedKernel, Pi.smul_apply, smul_eq_mul]
    ring
  rw [isSML_iff_exists_smul hX hb hμ]
  simp only [e]

/-- **Zero premia: no proportionality.** If all premia vanish, the pricing factor is almost surely
zero, so no reference portfolio of positive variance is a nonzero multiple of it. -/
theorem not_exists_smul_of_premia_zero (hX : ∀ i, MemLp (X i) 2 P) {b : ι → ℝ}
    (hb : IsPricingWeights P X b) (hμ : ∀ i, ∫ ω, X i ω ∂P = 0) (w : ι → ℝ)
    (hvar : 0 < Var[∑ k, w k • X k; P]) :
    ¬ ∃ c : ℝ, c ≠ 0 ∧ (∑ k, w k • X k) =ᵐ[P] c • ∑ j, b j • X j := by
  rintro ⟨c, -, hae⟩
  have hZ : MemLp (∑ k, w k • X k) 2 P := memLp_finsetSum' _ fun k _ => (hX k).const_smul (w k)
  have hG0 := pricingFactor_ae_eq_zero_of_premia_zero hX hμ hb
  have hZ0 : (∑ k, w k • X k) =ᵐ[P] (0 : Ω → ℝ) := by
    filter_upwards [hae, hG0] with ω h1 h2
    rw [h1]
    simp [Pi.smul_apply, h2]
  have := covariance_congr_ae' hZ hZ MemLp.zero MemLp.zero hZ0 hZ0
  rw [covariance_self hZ.aemeasurable, covariance_eq_sub MemLp.zero MemLp.zero] at this
  simp at this
  linarith

/-- **First equivalence, with the reference portfolio.** If some premium is nonzero, the conditions
of `pricingFactor_equivalence` hold if and only if some traded reference portfolio of positive
variance satisfies the security market line. The nonzero premium is needed: with all premia zero
the conditions hold but no reference portfolio of positive variance need exist. -/
theorem exists_isSML_iff (hX : ∀ i, MemLp (X i) 2 P) (hμ : ∃ i, ∫ ω, X i ω ∂P ≠ 0) :
    ZeroVarianceZeroPremium P X ↔ ∃ w, 0 < Var[∑ k, w k • X k; P] ∧ IsSML P X w := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (exists_isPricingWeights_iff hX).2 h
    have hVG : 0 < Var[∑ j, b j • X j; P] := variance_pricingFactor_pos hX b hb hμ
    refine ⟨b, hVG, fun i => ?_⟩
    rw [integral_pricingFactor_eq_variance hX b hb, div_self hVG.ne', mul_one]
    exact hb i
  · rintro ⟨w, -, hS⟩
    exact (exists_isPricingWeights_iff hX).1 ⟨_, (isSML_iff_isPricingWeights w).1 hS⟩

/-! ### The second equivalence -/

/-- The one-period vector of excess payoffs, as the `EuclideanSpace`-valued excess return of the
finite-dimensional FTAP. -/
noncomputable def excessVector (X : ι → Ω → ℝ) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => X i ω

theorem inner_excessVector (θ : EuclideanSpace ℝ ι) (ω : Ω) :
    inner ℝ θ (excessVector X ω) = ∑ i, θ i * X i ω := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [excessVector, mul_comm]

omit [IsProbabilityMeasure P] in
/-- The two notions of no arbitrage agree: the library's one-period vector notion for the excess
return vector and `ExcessArbitrageFree`. -/
theorem noArbitrage_excessVector_iff :
    OnePeriodVector.NoArbitrage P (excessVector X) ↔ ExcessArbitrageFree P X := by
  constructor
  · intro h w hw
    have := h (WithLp.toLp 2 w) (by
      filter_upwards [hw] with ω hω
      simpa [inner_excessVector] using hω)
    filter_upwards [this] with ω hω
    simpa [inner_excessVector] using hω
  · intro h θ hθ
    have := h (fun i => θ i) (by
      filter_upwards [hθ] with ω hω
      simpa [inner_excessVector] using hω)
    filter_upwards [this] with ω hω
    simpa [inner_excessVector] using hω

/-- **A strictly positive, bounded-density discount factor from no arbitrage.** If the excess
payoffs are square integrable and there is no arbitrage, then for every `Rf > 0` a
square-integrable discount factor `D` exists with `D > 0` everywhere. It is built from the FTAP's
logistic density `σ⟪θ₀, Y⟫ / E[σ⟪θ₀, Y⟫]`, which is bounded, divided by `Rf`. -/
theorem exists_pos_isExcessSDF_of_excessArbitrageFree (hRf : 0 < Rf)
    (hX : ∀ i, MemLp (X i) 2 P) (hna : ExcessArbitrageFree P X) :
    ∃ D, IsExcessSDF P X Rf D ∧ ∀ ω, 0 < D ω := by
  set Y := excessVector X with hY
  have hYint : Integrable Y P := by
    have e : Y = fun ω => ∑ i, X i ω • EuclideanSpace.basisFun ι ℝ i := by
      funext ω
      have := (EuclideanSpace.basisFun ι ℝ).sum_repr (Y ω)
      simpa [EuclideanSpace.basisFun_repr, hY, excessVector] using this.symm
    rw [e]
    exact integrable_finsetSum _ fun i _ => ((hX i).integrable one_le_two).smul_const _
  obtain ⟨θ₀, hθ₀⟩ :=
    (OnePeriodVector.exists_forall_potential_le_iff_noArbitrage hYint).2
      (noArbitrage_excessVector_iff.2 hna)
  have hQ := (OnePeriodVector.forall_potential_le_iff_isCentringMeasure hYint).1 hθ₀
  set z : Ω → ℝ := fun ω => Real.sigmoid (inner ℝ θ₀ (Y ω)) with hz
  have hpos : ∀ ω, 0 < z ω := fun ω => Real.sigmoid_pos _
  obtain ⟨hzint, hzY, h0⟩ :=
    (OnePeriodVector.isCentringMeasure_withDensity_div_integral_iff (P := P) (Y := Y)
      (z := z) hpos).1 hQ
  have hc : 0 < ∫ ω, z ω ∂P :=
    (integral_pos_iff_support_of_nonneg (fun ω => (hpos ω).le) hzint).2 (by
      rw [show Function.support z = Set.univ from
        Set.eq_univ_of_forall fun ω => (hpos ω).ne']
      exact Measure.measure_univ_pos.2 (IsProbabilityMeasure.ne_zero P))
  have hzL : MemLp z 2 P :=
    MemLp.of_bound hzint.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hpos ω).le]
      exact Real.sigmoid_le_one _)
  have hk : 0 < ((∫ ω, z ω ∂P) * Rf)⁻¹ := inv_pos.2 (mul_pos hc hRf)
  refine ⟨fun ω => ((∫ a, z a ∂P) * Rf)⁻¹ * z ω, ⟨hzL.const_mul _, ?_, fun i => ?_⟩,
    fun ω => mul_pos hk (hpos ω)⟩
  · rw [integral_const_mul]
    field_simp
  · have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hzY
    change (∫ ω, z ω * X i ω ∂P) = (∫ ω, z ω • Y ω ∂P) i at hproj
    rw [h0] at hproj
    have hzero : ∫ ω, z ω * X i ω ∂P = 0 := by simpa using hproj
    have e : (fun ω => (((∫ a, z a ∂P) * Rf)⁻¹ * z ω) * X i ω) =
        fun ω => ((∫ a, z a ∂P) * Rf)⁻¹ * (z ω * X i ω) := by
      funext ω
      ring
    rw [e, integral_const_mul, hzero, mul_zero]

/-- **Absence of arbitrage is the existence of a strictly positive discount factor.** For square
integrable excess payoffs and `Rf > 0`, no arbitrage holds iff a square-integrable signed discount
factor that is almost surely strictly positive exists. -/
theorem excessArbitrageFree_iff_exists_pos_isExcessSDF (hRf : 0 < Rf)
    (hX : ∀ i, MemLp (X i) 2 P) :
    ExcessArbitrageFree P X ↔ ∃ D, IsExcessSDF P X Rf D ∧ ∀ᵐ ω ∂P, 0 < D ω :=
  ⟨fun h => let ⟨D, hD, hp⟩ := exists_pos_isExcessSDF_of_excessArbitrageFree hRf hX h
    ⟨D, hD, ae_of_all _ hp⟩,
   fun ⟨_, hD, hp⟩ => excessArbitrageFree_of_isExcessSDF_pos hX hD hp⟩

/-- **Second equivalence.** For measurable square-integrable excess payoffs and `Rf > 0`, the
following are equivalent: no arbitrage, an equivalent centring (pricing) measure for the excess
return vector, and an almost surely strictly positive square-integrable discount factor. -/
theorem noArbitrage_equivalence (hRf : 0 < Rf) (hX : ∀ i, MemLp (X i) 2 P)
    (hXm : ∀ i, Measurable (X i)) :
    List.TFAE [ExcessArbitrageFree P X,
      ∃ Q, OnePeriodVector.IsCentringMeasure P (excessVector X) Q,
      ∃ D, IsExcessSDF P X Rf D ∧ ∀ᵐ ω ∂P, 0 < D ω] := by
  have hYm : Measurable (excessVector X) :=
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp (measurable_pi_iff.2 hXm)
  tfae_have 1 ↔ 2 := by
    rw [← noArbitrage_excessVector_iff]
    exact OnePeriodVector.ftap_one_period_vector P _ hYm
  tfae_have 1 ↔ 3 := excessArbitrageFree_iff_exists_pos_isExcessSDF hRf hX
  tfae_finish

/-! ### All discount factors: `D = K + H` -/

/-- **Every square-integrable discount factor is the traded kernel plus an orthogonal part.** With
`K = pricingKernel` the traded kernel of pricing weights `b`, a function `D` is a discount factor
iff `D = K + H` with `H` square integrable, of mean zero, and orthogonal to every traded excess
payoff. -/
theorem isExcessSDF_iff_exists_orthogonal (hX : ∀ i, MemLp (X i) 2 P) (hRf : Rf ≠ 0)
    {b : ι → ℝ} (hb : IsPricingWeights P X b) {D : Ω → ℝ} :
    IsExcessSDF P X Rf D ↔ ∃ H : Ω → ℝ, MemLp H 2 P ∧ ∫ ω, H ω ∂P = 0 ∧
      (∀ i, ∫ ω, H ω * X i ω ∂P = 0) ∧
      D = pricingKernel P Rf (∑ j, b j • X j) + H := by
  have hK := isExcessSDF_pricingKernel hX hRf hb
  set K := pricingKernel P Rf (∑ j, b j • X j) with hKdef
  constructor
  · intro hD
    refine ⟨D - K, hD.memLp.sub hK.memLp, ?_, fun i => ?_, (add_sub_cancel K D).symm⟩
    · change ∫ ω, (D ω - K ω) ∂P = 0
      rw [integral_sub (hD.memLp.integrable one_le_two) (hK.memLp.integrable one_le_two),
        hD.mean, hK.mean, sub_self]
    · change ∫ ω, (D ω - K ω) * X i ω ∂P = 0
      have e : (fun ω => (D ω - K ω) * X i ω) = fun ω => D ω * X i ω - K ω * X i ω := by
        funext ω
        ring
      have h1 : Integrable (fun ω => D ω * X i ω) P := hD.memLp.integrable_mul (hX i)
      have h2 : Integrable (fun ω => K ω * X i ω) P := hK.memLp.integrable_mul (hX i)
      rw [e, integral_sub h1 h2, hD.prices i, hK.prices i, sub_self]
  · rintro ⟨H, hH, h0, hp, rfl⟩
    refine ⟨hK.memLp.add hH, ?_, fun i => ?_⟩
    · change ∫ ω, (K ω + H ω) ∂P = 1 / Rf
      rw [integral_add (hK.memLp.integrable one_le_two) (hH.integrable one_le_two), hK.mean, h0,
        add_zero]
    · change ∫ ω, (K ω + H ω) * X i ω ∂P = 0
      have e : (fun ω => (K ω + H ω) * X i ω) = fun ω => K ω * X i ω + H ω * X i ω := by
        funext ω
        ring
      have h1 : Integrable (fun ω => K ω * X i ω) P := hK.memLp.integrable_mul (hX i)
      have h2 : Integrable (fun ω => H ω * X i ω) P := hH.integrable_mul (hX i)
      rw [e, integral_add h1 h2, hK.prices i, hp i, add_zero]

/-- **No arbitrage as positivity of a shifted traded kernel.** For pricing weights `b`, no arbitrage
holds iff `K + H > 0` almost surely for some square-integrable `H` of mean zero that is orthogonal
to all traded excess payoffs. -/
theorem excessArbitrageFree_iff_exists_pos_kernel_add (hRf : 0 < Rf)
    (hX : ∀ i, MemLp (X i) 2 P) {b : ι → ℝ} (hb : IsPricingWeights P X b) :
    ExcessArbitrageFree P X ↔ ∃ H : Ω → ℝ, MemLp H 2 P ∧ ∫ ω, H ω ∂P = 0 ∧
      (∀ i, ∫ ω, H ω * X i ω ∂P = 0) ∧
      ∀ᵐ ω ∂P, 0 < pricingKernel P Rf (∑ j, b j • X j) ω + H ω := by
  rw [excessArbitrageFree_iff_exists_pos_isExcessSDF hRf hX]
  constructor
  · rintro ⟨D, hD, hp⟩
    obtain ⟨H, hH, h0, hpH, rfl⟩ := (isExcessSDF_iff_exists_orthogonal hX hRf.ne' hb).1 hD
    exact ⟨H, hH, h0, hpH, hp⟩
  · rintro ⟨H, hH, h0, hpH, hp⟩
    exact ⟨_, (isExcessSDF_iff_exists_orthogonal hX hRf.ne' hb).2 ⟨H, hH, h0, hpH, rfl⟩, hp⟩

/-- **Complete markets.** If the constants and the traded payoffs exhaust `L²` (no nonzero
square-integrable `H` of mean zero is orthogonal to all traded payoffs), the discount factor is
unique, `H = 0`, and no arbitrage holds iff the traded kernel is almost surely positive. -/
theorem excessArbitrageFree_iff_pricingKernel_pos_of_complete (hRf : 0 < Rf)
    (hX : ∀ i, MemLp (X i) 2 P) {b : ι → ℝ} (hb : IsPricingWeights P X b)
    (hcomplete : ∀ H : Ω → ℝ, MemLp H 2 P → ∫ ω, H ω ∂P = 0 →
      (∀ i, ∫ ω, H ω * X i ω ∂P = 0) → H =ᵐ[P] 0) :
    ExcessArbitrageFree P X ↔ ∀ᵐ ω ∂P, 0 < pricingKernel P Rf (∑ j, b j • X j) ω := by
  rw [excessArbitrageFree_iff_exists_pos_kernel_add hRf hX hb]
  constructor
  · rintro ⟨H, hH, h0, hp, hpos⟩
    filter_upwards [hpos, hcomplete H hH h0 hp] with ω h1 h2
    have : H ω = 0 := h2
    rwa [this, add_zero] at h1
  · intro h
    refine ⟨0, MemLp.zero, integral_zero _ _, fun i => by simp, ?_⟩
    filter_upwards [h] with ω hω
    simpa using hω

end MathFinLib
