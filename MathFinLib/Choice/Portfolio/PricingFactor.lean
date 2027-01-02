/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Init
public import MathFinLib.Choice.Portfolio.CAPM
public import MathFinLib.Choice.Portfolio.CovariancePSD
public import MathFinLib.Choice.Portfolio.NoArbitrageDuality
public import MathFinLib.Choice.Portfolio.TangentPortfolio
public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz

/-!
# A single pricing factor from the absence of arbitrage

Finitely many square-integrable excess payoffs `X i` on an arbitrary probability space `(Ω, P)`.
Write `μ i = E[X i]` and `Σ i j = Cov(X i, X j)`. A portfolio `b` is a set of **pricing weights**
(`IsPricingWeights`) when the single traded payoff `F = ∑ j, b j • X j` prices every asset in
covariance form, `E[X i] = Cov(X i, F)`, equivalently `Σ b = μ`
(`isPricingWeights_iff_mulVec`).

The module is self-contained: it assumes no factor model for the returns, no preferences, no
equilibrium, no invertible covariance matrix and no complete market. It does not depend on the
arbitrage pricing theory of Ross or on the CAPM equilibrium; both consume it.

* **Characterisation.** A pricing factor exists if and only if every zero-variance portfolio has
  zero expected excess payoff (`ZeroVarianceZeroPremium`,
  `exists_isPricingWeights_iff`, `exists_covariance_pricing_iff`). The condition is the
  finite-dimensional statement `μ ⟂ ker Σ`, and `ker Σ = {w | Var(∑ w i • X i) = 0}`.
* **From no arbitrage.** `ExcessArbitrageFree` implies the condition
  (`zeroVarianceZeroPremium_of_excessArbitrageFree`): a zero-variance portfolio is almost surely
  constant, and a constant nonzero payoff at zero cost is an arbitrage (`exists_pricingFactor`).
  The converse fails: the existence of a pricing factor does not imply no arbitrage, and a
  pricing factor of an arbitrage-free market need not give a positive normalised kernel
  `m = 1 - (F - E F)` (worked counterexamples in
  `MathFinLibExamples.Applications.SinglePricingFactor`).
* **Uniqueness.** The pricing weights form the affine space `b + ker Σ`
  (`isPricingWeights_iff_sub_mem_ker`), so they are not unique when `Σ` is singular
  (`exists_ne_isPricingWeights_of_ker`). The pricing factor is almost surely
  unique within the linear span of traded excess payoffs (`pricingFactor_ae_eq`): a kernel
  direction is a portfolio with zero variance and zero mean
  (`portfolio_ae_eq_zero_of_mulVec_eq_zero`), hence almost surely zero. General covariance
  factors may differ by constants or variables covariance-orthogonal to traded payoffs.
* **Zero premia.** If `μ = 0` the factor is almost surely zero and the weights `0` price
  (`isPricingWeights_zero_iff`, `pricingFactor_ae_eq_zero_of_premia_zero`); in general
  `Var F = 0 ↔ μ = 0` (`variance_pricingFactor_eq_zero_iff`).
* **Tangency.** A pricing weight vector is tangent in the sense of `IsTangentPortfolioN`.
  A tangent position of nonzero variance can be scaled by its mean excess payoff divided by its
  variance to obtain pricing weights (`IsPricingWeights.isTangentPortfolioN`,
  `isPricingWeights_smul_of_isTangent`). The scaling may be negative, or zero if all premia vanish.
  This algebraic condition alone does not establish mean–variance efficiency.
* **Factor models.** In an exact factor model `R i = a i + ∑ k, β i k * F k` the return model
  keeps its `K` factors while the pricing equation is carried by one. The multi-factor relation
  `E[R i] - Rf = ∑ k, β i k * λ k` and the single-factor relation `E[R i] - Rf = Cov(R i, G)` are
  equivalent for `λ k = Cov(F k, G)` (`rossPremia_iff_covariance`); the premia are not unique
  when the loading columns are dependent (`exists_ne_premia_of_dependent_loadings`).

* **Relation to the library's equivalence theorems.** Two theorems built on this module
  (`PricingFactorEquivalence.lean`, `PricingFactorSDF.lean`) place the factor in context.
  A stochastic discount factor `D` values a traded terminal payoff `Y` by `p(Y) = E[D * Y]`.
  *First equivalence* (`pricingFactor_equivalence`, `exists_isSML_iff`): for `Rf ≠ 0`,
  `ZeroVarianceZeroPremium`, existence of pricing weights and existence of a square-integrable
  signed SDF are equivalent. The traded SDF is `K = (1 + E F - F) / Rf`. If at least one
  premium is nonzero, the conditions are equivalent to existence of a traded reference excess
  payoff `Z` with `Var Z > 0` satisfying the generalised
  security market line `E[X i] = Cov(X i, Z) E[Z] / Var Z`. Such a `Z` is, up to a nonzero
  scalar, the pricing factor (`isSML_iff_exists_smul`), i.e. a combination of the price portfolio
  `m = 1 + E F - F` and the riskless unit payoff. The reference gross return is `Rf + Z`.
  Nonzero scaling of the excess payoff leaves the line unchanged (`isSML_smul_iff`).
  If all premia vanish, every `Z` satisfies the algebraic line and no
  proportionality to the factor (which is `0`) is claimed.
  *Second equivalence* (`noArbitrage_equivalence`,
  `excessArbitrageFree_iff_exists_pos_isExcessSDF`): for measurable excess payoffs and `Rf > 0`,
  no arbitrage in the sense of the library's one-period FTAP is equivalent to existence of
  a centring measure equivalent to `P` and to existence of a strictly positive
  square-integrable SDF. The two-way SDF equivalence needs only square-integrability.
  All square-integrable SDFs are `K + H` with `K` the unique kernel in the
  span of constants and traded excess payoffs and `H` orthogonal to both
  (`isExcessSDF_iff_exists_orthogonal`).
* **Pricing factor versus no arbitrage.** The first equivalence is about a signed pricing
  kernel; it is strictly weaker than the second. Arbitrage freedom implies a pricing factor
  (`exists_pricingFactor`), but a pricing factor, a signed SDF or a security market line does not
  imply arbitrage freedom, and the traded kernel `K` of an arbitrage-free market may take
  negative values although another, non-traded, strictly positive SDF exists.
* **Not specific to the CAPM.** If some premium is nonzero, a linear beta relation
  `E[R i] = Rf + λ β i` against a traded reference portfolio follows from
  `ZeroVarianceZeroPremium` alone, without CAPM equilibrium. Roll relates the beta relation
  to the mean–variance efficiency of the reference portfolio, which is
  why the beta relation cannot test the CAPM without identifying the market portfolio
  [Roll1977]. The existence theorem of this module is not due to Roll. The CAPM's specific
  content is the identification of a suitable reference portfolio with the market portfolio
  (`Choice.Portfolio.CAPMEquilibrium`). The usual beta interpretation needs `Var Z > 0`.

## Main definitions

* `ExcessArbitrageFree`: no portfolio of excess payoffs is an arbitrage.
* `ZeroVarianceZeroPremium`: every zero-variance portfolio has zero expected excess payoff.
* `IsPricingWeights`: the weights `b` with `E[X i] = Cov(X i, ∑ j, b j • X j)` for every `i`.

## Main results

* `exists_pricingFactor`, `exists_pricingFactor_grossReturns`: no arbitrage gives pricing weights.
* `exists_isPricingWeights_iff`, `exists_covariance_pricing_iff`: the necessary and sufficient
  condition.
* `pricingFactor_ae_eq`, `exists_ne_isPricingWeights_of_ker`: uniqueness of the factor and
  non-uniqueness of the weights.
* `integral_pricingFactor_eq_variance`, `variance_pricingFactor_pos`,
  `exists_pricingFactor_beta`,
  `expectedReturn_eq_riskFree_add_lambda_mul_beta`: moments of the factor and the relation
  `E[R i] = Rf + λ β i`.
* `rossPremia_eq_covariance`, `rossPremia_iff_covariance`,
  `pricingFactor_eq_const_add_factorCombination`: the link to the exact factor model.

## References

* [S. A. Ross, *The arbitrage theory of capital asset pricing*][Ross1976]
* [L. P. Hansen and R. Jagannathan, *Implications of security market data for models of dynamic
  economies*][HansenJagannathan1991]
* [W. F. Sharpe, *Capital asset prices*][Sharpe1964]
* [R. Roll, *A critique of the asset pricing theory's tests Part I*][Roll1977]

## Tags

pricing factor, no arbitrage, arbitrage pricing theory, beta pricing, tangent portfolio,
singular covariance matrix, MSC 91G15, MSC 91G10, JEL G12
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Matrix

variable {ι : Type*} [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **No arbitrage for excess payoffs.** A portfolio `w` of the excess payoffs `X i` costs nothing
(the positions are financed in the riskless asset), so it may not have a payoff that is almost
surely nonnegative without being almost surely zero. -/
def ExcessArbitrageFree (P : Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  ∀ w : ι → ℝ, (∀ᵐ ω ∂P, 0 ≤ ∑ i, w i * X i ω) → ∀ᵐ ω ∂P, ∑ i, w i * X i ω = 0

/-- **Zero-variance portfolios have zero expected excess payoff.** Every portfolio of the `X i`
with variance zero has expected payoff `∑ i, w i * E[X i] = 0`. This is exactly the condition for
a pricing factor to exist (`exists_isPricingWeights_iff`). -/
def ZeroVarianceZeroPremium (P : Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  ∀ w : ι → ℝ, Var[∑ i, w i • X i; P] = 0 → ∑ i, w i * ∫ ω, X i ω ∂P = 0

/-- **Pricing weights.** The portfolio `b` of the excess payoffs prices every asset in covariance
form through its own payoff `F = ∑ j, b j • X j`: `E[X i] = Cov(X i, F)`. -/
def IsPricingWeights (P : Measure Ω) (X : ι → Ω → ℝ) (b : ι → ℝ) : Prop :=
  ∀ i, ∫ ω, X i ω ∂P = cov[X i, ∑ j, b j • X j; P]

/-- The expected payoff of a portfolio is the weighted sum of the expected payoffs. -/
lemma integral_portfolio_eq {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) (w : ι → ℝ) :
    ∫ ω, (∑ i, w i • X i) ω ∂P = ∑ i, w i * ∫ ω, X i ω ∂P := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun i _ => ((hX i).integrable one_le_two).const_mul (w i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

omit [Fintype ι] [IsProbabilityMeasure P] in
/-- The covariance matrix of the payoffs is symmetric. -/
lemma isSymm_covariance (X : ι → Ω → ℝ) :
    (Matrix.of fun i j ↦ cov[X i, X j; P]).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [Matrix.of_apply]
    exact covariance_comm _ _

/-- For a symmetric matrix the bilinear form `(v, w) ↦ v ⬝ᵥ A *ᵥ w` is symmetric. -/
lemma dotProduct_mulVec_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (v w : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ w) = (A *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]

/-- A portfolio has zero variance if and only if it is in the kernel of the covariance matrix. -/
lemma variance_eq_zero_iff_mulVec_eq_zero {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (w : ι → ℝ) :
    Var[∑ i, w i • X i; P] = 0 ↔ (Matrix.of fun i j ↦ cov[X i, X j; P]) *ᵥ w = 0 := by
  constructor
  · intro hv
    exact ((posSemidef_covariance X hX).dotProduct_mulVec_zero_iff (x := w)).1
      (by rw [star_trivial, dotProduct_mulVec_covariance_eq_variance w X hX]; exact hv)
  · intro h
    rw [← dotProduct_mulVec_covariance_eq_variance w X hX, h, dotProduct_zero]

/-- The covariance form of the pricing equation is `Σ b = μ`. -/
lemma isPricingWeights_iff_mulVec {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) (b : ι → ℝ) :
    IsPricingWeights P X b ↔
      (Matrix.of fun i j ↦ cov[X i, X j; P]) *ᵥ b = fun i => ∫ ω, X i ω ∂P := by
  constructor
  · intro h
    funext i
    rw [mulVec_covariance_eq_covariance X hX b i, ← h i]
  · intro h i
    rw [← mulVec_covariance_eq_covariance X hX b i, h]

/-- A portfolio of excess payoffs with zero variance has zero expected payoff: it is almost
surely constant, and a nonzero constant payoff at zero cost is an arbitrage (after reversing the
position if necessary). -/
lemma sum_mul_integral_eq_zero_of_variance_eq_zero {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (hna : ExcessArbitrageFree P X) (w : ι → ℝ)
    (hv : Var[∑ i, w i • X i; P] = 0) : ∑ i, w i * ∫ ω, X i ω ∂P = 0 := by
  have hV : MemLp (∑ i, w i • X i) 2 P := memLp_finsetSum' _ fun i _ => (hX i).const_smul (w i)
  have hae := ae_eq_integral_of_variance_eq_zero hV hv
  have hconst : ∀ᵐ ω ∂P, ∑ i, w i * X i ω = ∑ i, w i * ∫ ω, X i ω ∂P := by
    filter_upwards [hae] with ω hω
    rw [integral_portfolio_eq hX w] at hω
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hω
  have key : ∀ (v : ι → ℝ) (d : ℝ), 0 ≤ d → (∀ᵐ ω ∂P, ∑ i, v i * X i ω = d) → d = 0 := by
    intro v d hd hvd
    have h0 := hna v (by filter_upwards [hvd] with ω hω; rw [hω]; exact hd)
    obtain ⟨ω, h1, h2⟩ := (hvd.and h0).exists
    exact h1.symm.trans h2
  rcases le_total 0 (∑ i, w i * ∫ ω, X i ω ∂P) with hC | hC
  · exact key w _ hC hconst
  · have := key (-w) (-∑ i, w i * ∫ ω, X i ω ∂P) (by linarith) (by
      filter_upwards [hconst] with ω hω
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hω])
    linarith

/-- **No arbitrage implies that zero-variance portfolios have zero premium.** -/
theorem zeroVarianceZeroPremium_of_excessArbitrageFree {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (hna : ExcessArbitrageFree P X) :
    ZeroVarianceZeroPremium P X :=
  fun w hv => sum_mul_integral_eq_zero_of_variance_eq_zero hX hna w hv

/-- **A pricing factor exists if and only if zero-variance portfolios have zero premium.**
Necessity: if `Σ b = μ` and `Σ w = 0`, then `w ⬝ᵥ μ = w ⬝ᵥ Σ b = (Σ w) ⬝ᵥ b = 0`. Sufficiency is
the range of the symmetric matrix `Σ` being the orthogonal complement of its kernel
(`exists_mulVec_eq_of_forall_mulVec_eq_zero`); no price vector and no factor structure enter. -/
theorem exists_isPricingWeights_iff {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) :
    (∃ b, IsPricingWeights P X b) ↔ ZeroVarianceZeroPremium P X := by
  constructor
  · rintro ⟨b, hb⟩ w hv
    have hμ := (isPricingWeights_iff_mulVec hX b).1 hb
    have hw0 := (variance_eq_zero_iff_mulVec_eq_zero hX w).1 hv
    calc ∑ i, w i * ∫ ω, X i ω ∂P
        = w ⬝ᵥ ((Matrix.of fun i j ↦ cov[X i, X j; P]) *ᵥ b) := by rw [hμ]; rfl
      _ = ((Matrix.of fun i j ↦ cov[X i, X j; P]) *ᵥ w) ⬝ᵥ b :=
          dotProduct_mulVec_of_isSymm (isSymm_covariance X) w b
      _ = 0 := by rw [hw0, zero_dotProduct]
  · intro h
    obtain ⟨b, hb⟩ := exists_mulVec_eq_of_forall_mulVec_eq_zero (isSymm_covariance X)
      (fun i => ∫ ω, X i ω ∂P) fun w hw =>
        h w ((variance_eq_zero_iff_mulVec_eq_zero hX w).2 hw)
    exact ⟨b, (isPricingWeights_iff_mulVec hX b).2 hb⟩

/-- **A single pricing factor from no-arbitrage** (excess payoffs). For finitely many
square-integrable excess payoffs `X i` on a probability space with no arbitrage, there are
portfolio weights `b` such that the excess payoff `F = ∑ j, b j • X j` prices every asset:
`E[X i] = Cov(X i, F)`. Neither a factor structure, preferences, equilibrium, a nonsingular
covariance matrix nor market completeness is assumed. -/
theorem exists_pricingFactor {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (hna : ExcessArbitrageFree P X) :
    ∃ b : ι → ℝ, ∀ i, ∫ ω, X i ω ∂P = cov[X i, ∑ j, b j • X j; P] :=
  (exists_isPricingWeights_iff hX).2 (zeroVarianceZeroPremium_of_excessArbitrageFree hX hna)

/-- **Necessary and sufficient condition for a covariance pricing factor.** Some square-integrable
random variable `G` prices every asset, `E[X i] = Cov(X i, G)`, if and only if every zero-variance
portfolio has zero expected excess payoff. Necessity is the Cauchy–Schwarz inequality for the
covariance; sufficiency takes `G` in the span of the assets. So, when it exists at all, `G` can
be taken to be a traded portfolio. -/
theorem exists_covariance_pricing_iff {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) :
    (∃ G : Ω → ℝ, MemLp G 2 P ∧ ∀ i, ∫ ω, X i ω ∂P = cov[X i, G; P]) ↔
      ZeroVarianceZeroPremium P X := by
  constructor
  · rintro ⟨G, hG, hGp⟩ w hv
    have hF : MemLp (∑ i, w i • X i) 2 P :=
      memLp_finsetSum' _ fun i _ => (hX i).const_smul (w i)
    have hcs := covariance_sq_le_variance_mul hF hG
    rw [hv, zero_mul] at hcs
    have h0 : cov[∑ i, w i • X i, G; P] = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hcs (sq_nonneg _))
    rw [covariance_sum_left (fun i => (hX i).const_smul (w i)) hG] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => by rw [hGp i, covariance_smul_left]
  · intro h
    obtain ⟨b, hb⟩ := (exists_isPricingWeights_iff hX).2 h
    exact ⟨∑ j, b j • X j, memLp_finsetSum' _ fun j _ => (hX j).const_smul (b j), hb⟩

/-- **A single pricing factor from no-arbitrage** (gross returns). For square-integrable gross
returns `R i` and a riskless gross return `Rf`, absence of arbitrage for the excess payoffs
`R i - Rf` gives portfolio weights `b` such that the factor `F = ∑ j, b j • (R j - Rf)` satisfies,
simultaneously for every asset, `E[R i] - Rf = Cov(R i, F)`. -/
theorem exists_pricingFactor_grossReturns {R : ι → Ω → ℝ} (hR : ∀ i, MemLp (R i) 2 P) (Rf : ℝ)
    (hna : ExcessArbitrageFree P fun i ω => R i ω - Rf) :
    ∃ b : ι → ℝ, ∀ i,
      ∫ ω, R i ω ∂P - Rf = cov[R i, ∑ j, b j • fun ω => R j ω - Rf; P] := by
  have hX : ∀ i, MemLp (fun ω => R i ω - Rf) 2 P := fun i => (hR i).sub (memLp_const Rf)
  obtain ⟨b, hb⟩ := exists_pricingFactor hX hna
  refine ⟨b, fun i => ?_⟩
  rw [← covariance_sub_const_left ((hR i).integrable one_le_two) Rf, ← hb i,
    integral_sub ((hR i).integrable one_le_two) (integrable_const Rf)]
  simp

section Uniqueness

variable {X : ι → Ω → ℝ}

/-- **Kernel directions are almost surely zero portfolios.** If pricing weights exist, a portfolio
`d` with `Σ d = 0` has zero variance and zero mean, so its payoff is almost surely zero. -/
theorem portfolio_ae_eq_zero_of_mulVec_eq_zero (hX : ∀ i, MemLp (X i) 2 P) {b : ι → ℝ}
    (hb : IsPricingWeights P X b) {d : ι → ℝ}
    (hd : (Matrix.of fun i j ↦ cov[X i, X j; P]) *ᵥ d = 0) :
    (∑ j, d j • X j) =ᵐ[P] 0 := by
  have hv := (variance_eq_zero_iff_mulVec_eq_zero hX d).2 hd
  have hV : MemLp (∑ j, d j • X j) 2 P := memLp_finsetSum' _ fun j _ => (hX j).const_smul _
  have hae := ae_eq_integral_of_variance_eq_zero hV hv
  have hint : ∫ ω, (∑ j, d j • X j) ω ∂P = 0 := by
    rw [integral_portfolio_eq hX]
    exact (exists_isPricingWeights_iff hX).1 ⟨b, hb⟩ d hv
  filter_upwards [hae] with ω hω
  rw [hint] at hω
  simpa using hω

/-- **The pricing weights form the affine space `b + ker Σ`.** -/
theorem isPricingWeights_iff_sub_mem_ker (hX : ∀ i, MemLp (X i) 2 P) {b : ι → ℝ}
    (hb : IsPricingWeights P X b) (b' : ι → ℝ) :
    IsPricingWeights P X b' ↔ (Matrix.of fun i j ↦ cov[X i, X j; P]) *ᵥ (b' - b) = 0 := by
  rw [isPricingWeights_iff_mulVec hX, Matrix.mulVec_sub, (isPricingWeights_iff_mulVec hX b).1 hb,
    sub_eq_zero]

/-- **The traded excess-payoff pricing factor is almost surely unique.** Any two pricing weight
vectors give almost surely the same payoff `∑ j, b j • X j`: the normalised factor is unique
within the space of
traded excess payoffs, although the weights themselves need not be (see
`exists_ne_isPricingWeights_of_ker`). -/
theorem pricingFactor_ae_eq (hX : ∀ i, MemLp (X i) 2 P) {b b' : ι → ℝ}
    (hb : IsPricingWeights P X b) (hb' : IsPricingWeights P X b') :
    (∑ j, b j • X j) =ᵐ[P] ∑ j, b' j • X j := by
  have hd : (Matrix.of fun i j ↦ cov[X i, X j; P]) *ᵥ (b - b') = 0 := by
    rw [Matrix.mulVec_sub, (isPricingWeights_iff_mulVec hX b).1 hb,
      (isPricingWeights_iff_mulVec hX b').1 hb', sub_self]
  filter_upwards [portfolio_ae_eq_zero_of_mulVec_eq_zero hX hb hd] with ω hω
  simpa [Finset.sum_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using hω

/-- **The weights are not unique when the covariance matrix is singular.** If `d ≠ 0` lies in the
kernel of `Σ`, then `b + d` prices as well as `b`. -/
theorem exists_ne_isPricingWeights_of_ker (hX : ∀ i, MemLp (X i) 2 P) {b : ι → ℝ}
    (hb : IsPricingWeights P X b) {d : ι → ℝ} (hd0 : d ≠ 0)
    (hd : (Matrix.of fun i j ↦ cov[X i, X j; P]) *ᵥ d = 0) :
    ∃ b', b' ≠ b ∧ IsPricingWeights P X b' :=
  ⟨b + d, fun h => hd0 (by simpa using h),
    (isPricingWeights_iff_sub_mem_ker hX hb _).2 (by simpa using hd)⟩

omit [IsProbabilityMeasure P] in
/-- **Zero premia.** The weights `0` price if and only if every expected excess payoff is zero. -/
theorem isPricingWeights_zero_iff :
    IsPricingWeights P X 0 ↔ ∀ i, ∫ ω, X i ω ∂P = 0 := by
  constructor
  · intro h i
    simpa using h i
  · intro h i
    simp [h i]

/-- If every expected excess payoff is zero, every pricing factor is almost surely zero. -/
theorem pricingFactor_ae_eq_zero_of_premia_zero (hX : ∀ i, MemLp (X i) 2 P)
    (hμ : ∀ i, ∫ ω, X i ω ∂P = 0) {b : ι → ℝ} (hb : IsPricingWeights P X b) :
    (∑ j, b j • X j) =ᵐ[P] 0 := by
  have h := pricingFactor_ae_eq hX hb (isPricingWeights_zero_iff.2 hμ)
  simpa using h

/-- **The pricing factor has zero variance exactly when all premia vanish.** -/
theorem variance_pricingFactor_eq_zero_iff (hX : ∀ i, MemLp (X i) 2 P) {b : ι → ℝ}
    (hb : IsPricingWeights P X b) :
    Var[∑ j, b j • X j; P] = 0 ↔ ∀ i, ∫ ω, X i ω ∂P = 0 := by
  have hμ := (isPricingWeights_iff_mulVec hX b).1 hb
  rw [variance_eq_zero_iff_mulVec_eq_zero hX, hμ]
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

/-- **The pricing factor has expectation equal to its variance**: if `F = ∑ j, b j • X j` prices
every asset, `E[X i] = Cov(X i, F)`, then `E[F] = Var(F)`. -/
theorem integral_pricingFactor_eq_variance (hX : ∀ i, MemLp (X i) 2 P)
    (b : ι → ℝ) (hb : ∀ i, ∫ ω, X i ω ∂P = cov[X i, ∑ j, b j • X j; P]) :
    ∫ ω, (∑ j, b j • X j) ω ∂P = Var[∑ j, b j • X j; P] := by
  have hF : MemLp (∑ j, b j • X j) 2 P := memLp_finsetSum' _ fun j _ => (hX j).const_smul (b j)
  rw [integral_portfolio_eq hX b, ← covariance_self hF.aemeasurable,
    covariance_sum_left (fun j => (hX j).const_smul (b j)) hF]
  exact Finset.sum_congr rfl fun j _ => by rw [hb j, covariance_smul_left]

/-- **The pricing factor has positive variance** as soon as some asset has a nonzero expected
excess payoff. -/
theorem variance_pricingFactor_pos (hX : ∀ i, MemLp (X i) 2 P)
    (b : ι → ℝ) (hb : ∀ i, ∫ ω, X i ω ∂P = cov[X i, ∑ j, b j • X j; P])
    (hμ : ∃ i, ∫ ω, X i ω ∂P ≠ 0) : 0 < Var[∑ j, b j • X j; P] := by
  rcases (variance_nonneg (∑ j, b j • X j) P).lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨i, hi⟩ := hμ
  exact hi (((variance_pricingFactor_eq_zero_iff hX hb).1 h.symm) i)

end Uniqueness

omit [Fintype ι] [IsProbabilityMeasure P] in
/-- **The single-factor pricing relation** `E[R i] = Rf + λ β i` with `λ = Var(F)` and
`β i = Cov(R i, F) / Var(F)`, from the covariance form `E[R i] - Rf = Cov(R i, F)` of a pricing
factor `F` of nonzero variance. This is an algebraic identity; the financial interpretation
requires integrable returns and well-defined covariances. -/
theorem expectedReturn_eq_riskFree_add_lambda_mul_beta {R : ι → Ω → ℝ} {Rf : ℝ} {F : Ω → ℝ}
    (hF : Var[F; P] ≠ 0) (hpr : ∀ i, ∫ ω, R i ω ∂P - Rf = cov[R i, F; P]) (i : ι) :
    ∫ ω, R i ω ∂P = Rf + Var[F; P] * beta cov[R i, F; P] Var[F; P] := by
  have h : Var[F; P] * beta cov[R i, F; P] Var[F; P] = cov[R i, F; P] := by
    rw [beta]
    field_simp
  rw [h]
  linarith [hpr i]

/-- In a square-integrable arbitrage-free market with a nonzero premium there is a traded
factor whose mean equals its positive variance and whose beta prices every excess payoff. -/
theorem exists_pricingFactor_beta {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (hna : ExcessArbitrageFree P X) (hμ : ∃ i, ∫ ω, X i ω ∂P ≠ 0) :
    ∃ b : ι → ℝ, let G := ∑ j, b j • X j
      IsPricingWeights P X b ∧ (∫ ω, G ω ∂P) = Var[G; P] ∧ 0 < Var[G; P] ∧
        ∀ i, ∫ ω, X i ω ∂P = beta cov[X i, G; P] Var[G; P] * ∫ ω, G ω ∂P := by
  obtain ⟨b, hb⟩ := exists_pricingFactor hX hna
  have hE := integral_pricingFactor_eq_variance hX b hb
  have hV := variance_pricingFactor_pos hX b hb hμ
  refine ⟨b, hb, hE, hV, fun i => ?_⟩
  rw [hE, beta, div_mul_cancel₀ _ hV.ne']
  exact hb i

omit [IsProbabilityMeasure P] in
/-- Scaling portfolio weights scales the portfolio payoff. -/
theorem sum_smul_smul {X : ι → Ω → ℝ} (c : ℝ) (w : ι → ℝ) :
    (∑ j, (c • w) j • X j) = c • ∑ j, w j • X j := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul]

omit [IsProbabilityMeasure P] in
/-- Scaling a position: `c • w` prices exactly when `μ i = c * Cov(X i, F_w)`. -/
theorem isPricingWeights_smul_iff {X : ι → Ω → ℝ} (w : ι → ℝ) (c : ℝ) :
    IsPricingWeights P X (c • w) ↔ ∀ i, ∫ ω, X i ω ∂P = c * cov[X i, ∑ k, w k • X k; P] := by
  refine forall_congr' fun i => ?_
  rw [sum_smul_smul, covariance_smul_right]

omit [Fintype ι] [IsProbabilityMeasure P] in
/-- Covariance depends only on the almost-sure equivalence classes of both payoffs. -/
theorem covariance_congr_ae {U V U' V' : Ω → ℝ}
    (hU : U =ᵐ[P] U') (hV : V =ᵐ[P] V') : cov[U, V; P] = cov[U', V'; P] := by
  unfold covariance
  rw [integral_congr_ae hU, integral_congr_ae hV]
  apply integral_congr_ae
  filter_upwards [hU, hV] with ω hu hv
  rw [hu, hv]

/-! ### Tangent portfolios and pricing weights -/

/-- A pricing weight vector is a tangent portfolio (`IsTangentPortfolioN`) for the expected excess
payoffs and the covariance matrix. -/
theorem IsPricingWeights.isTangentPortfolioN {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    {b : ι → ℝ} (hb : IsPricingWeights P X b) :
    IsTangentPortfolioN (fun i => ∫ ω, X i ω ∂P) (Matrix.of fun i j ↦ cov[X i, X j; P]) b :=
  isTangentPortfolioN_of_mulVec_eq ((isPricingWeights_iff_mulVec hX b).1 hb)

/-- **Scaling a tangent position of nonzero variance gives pricing weights.** The scalar is the
premium `w ⬝ᵥ μ` of the position `w` over its variance `w ⬝ᵥ Σ w`; it may be negative or zero.
The position `w` and the pricing weights `c • w` are distinct objects when
`w ⬝ᵥ μ ≠ w ⬝ᵥ Σ w`. -/
theorem isPricingWeights_smul_of_isTangent {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    {w : ι → ℝ}
    (htan : IsTangentPortfolioN (fun i => ∫ ω, X i ω ∂P)
      (Matrix.of fun i j ↦ cov[X i, X j; P]) w)
    (hvar : Var[∑ i, w i • X i; P] ≠ 0) :
    IsPricingWeights P X
      (((w ⬝ᵥ fun i => ∫ ω, X i ω ∂P) /
        (w ⬝ᵥ ((Matrix.of fun i j ↦ cov[X i, X j; P]) *ᵥ w))) • w) := by
  refine (isPricingWeights_iff_mulVec hX _).2 (mulVec_smul_eq_of_isTangentPortfolioN htan ?_)
  rwa [dotProduct_mulVec_covariance_eq_variance w X hX]

/-- A position of nonzero variance can be scaled to pricing weights exactly when it satisfies
the algebraic tangency condition. This neither requires market clearing nor positive scaling. -/
theorem exists_smul_isPricingWeights_iff_isTangentPortfolioN {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (w : ι → ℝ) (hvar : Var[∑ k, w k • X k; P] ≠ 0) :
    (∃ c : ℝ, IsPricingWeights P X (c • w)) ↔
      IsTangentPortfolioN (fun i => ∫ ω, X i ω ∂P) (Matrix.of fun i j ↦ cov[X i, X j; P]) w := by
  constructor
  · rintro ⟨c, hc⟩ i j
    have h := (isPricingWeights_iff_mulVec hX _).1 hc
    rw [Matrix.mulVec_smul] at h
    change (∫ ω, X j ω ∂P) * _ = (∫ ω, X i ω ∂P) * _
    rw [← congrFun h j, ← congrFun h i]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    exact ⟨_, isPricingWeights_smul_of_isTangent hX h hvar⟩

/-! ### The link to factor models

In an exact factor model `R j = a j + ∑ k, β j k * F k` the return model is driven by `K`
factors, while the pricing equation can be carried by the single factor `G`. The two presentations
are equivalent, with the factor premia `λ k = Cov(F k, G)`. -/

section FactorModel

variable {κ : Type*} [Fintype κ]

/-- **The pricing factor is a constant plus a combination of the original factors.** In the exact
factor model `R j = a j + ∑ k, β j k * F k`, the portfolio factor `∑ j, b j • (R j - Rf)` equals,
pointwise, the constant `∑ j, b j * (a j - Rf)` plus the combination `∑ k, c k * F k` of the
original factors with coefficients `c k = ∑ j, b j * β j k`. -/
theorem pricingFactor_eq_const_add_factorCombination
    {R : ι → Ω → ℝ} {Rf : ℝ} {a : ι → ℝ} {β : ι → κ → ℝ} {F : κ → Ω → ℝ}
    (hR : ∀ j ω, R j ω = a j + ∑ k, β j k * F k ω) (b : ι → ℝ) (ω : Ω) :
    (∑ j, b j • fun ω => R j ω - Rf) ω
      = ∑ j, b j * (a j - Rf) + ∑ k, (∑ j, b j * β j k) * F k ω := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j, b j * (R j ω - Rf)
      = b j * (a j - Rf) + ∑ k, b j * β j k * F k ω := fun j => by
    rw [hR j ω, show a j + ∑ k, β j k * F k ω - Rf = (a j - Rf) + ∑ k, β j k * F k ω by ring,
      mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]

omit [Fintype ι] in
/-- In the exact factor model the covariance of a return with any `G` splits over the original
factors: `Cov(R i, G) = ∑ k, β i k * Cov(F k, G)`. -/
theorem covariance_factorModel_right {R : ι → Ω → ℝ} {a : ι → ℝ} {β : ι → κ → ℝ}
    {F : κ → Ω → ℝ} (hF : ∀ k, MemLp (F k) 2 P)
    (hR : ∀ i, ∀ᵐ ω ∂P, R i ω = a i + ∑ k, β i k * F k ω) {G : Ω → ℝ} (hG : MemLp G 2 P) (i : ι) :
    cov[R i, G; P] = ∑ k, β i k * cov[F k, G; P] := by
  have hS : MemLp (∑ k, β i k • F k) 2 P := memLp_finsetSum' _ fun k _ => (hF k).const_smul _
  have hRi : R i =ᵐ[P] fun ω => a i + (∑ k, β i k • F k) ω := by
    filter_upwards [hR i] with ω hω
    simpa [Finset.sum_apply] using hω
  rw [covariance_congr_ae hRi Filter.EventuallyEq.rfl,
    covariance_const_add_left (hS.integrable one_le_two) (a i),
    covariance_sum_left (fun k => (hF k).const_smul _) hG]
  exact Finset.sum_congr rfl fun k _ => by rw [covariance_smul_left]

omit [Fintype ι] in
/-- **Ross's factor premia are covariances with the pricing factor.** In the exact factor model
`R i = a i + ∑ k, β i k * F k`, any `G` that prices every asset in covariance form,
`E[R i] - Rf = Cov(R i, G)` (for instance the portfolio factor of
`exists_pricingFactor_grossReturns`), gives the multi-factor relation
`E[R i] - Rf = ∑ k, β i k * λ k` with the explicit premia `λ k = Cov(F k, G)`. So the single-factor
and the multi-factor pricing equations are two presentations of the same relation; the return
model keeps its `K` factors. -/
theorem rossPremia_eq_covariance {R : ι → Ω → ℝ} {Rf : ℝ}
    {a : ι → ℝ} {β : ι → κ → ℝ} {F : κ → Ω → ℝ} (hF : ∀ k, MemLp (F k) 2 P)
    (hR : ∀ i, ∀ᵐ ω ∂P, R i ω = a i + ∑ k, β i k * F k ω) {G : Ω → ℝ} (hG : MemLp G 2 P)
    (hpr : ∀ i, ∫ ω, R i ω ∂P - Rf = cov[R i, G; P]) (i : ι) :
    ∫ ω, R i ω ∂P - Rf = ∑ k, β i k * cov[F k, G; P] := by
  rw [hpr i, covariance_factorModel_right hF hR hG i]

omit [Fintype ι] in
/-- **The multi-factor and the single-factor pricing equations are equivalent** for the premia
`λ k = Cov(F k, G)`. The forward direction is `rossPremia_eq_covariance`; the reverse direction
shows that once the factor premia of Ross's relation are the covariances with `G`, the single
factor `G` prices every asset. -/
theorem rossPremia_iff_covariance {R : ι → Ω → ℝ} {Rf : ℝ}
    {a : ι → ℝ} {β : ι → κ → ℝ} {F : κ → Ω → ℝ} (hF : ∀ k, MemLp (F k) 2 P)
    (hR : ∀ i, ∀ᵐ ω ∂P, R i ω = a i + ∑ k, β i k * F k ω) {G : Ω → ℝ} (hG : MemLp G 2 P) :
    (∀ i, ∫ ω, R i ω ∂P - Rf = cov[R i, G; P]) ↔
      ∀ i, ∫ ω, R i ω ∂P - Rf = ∑ k, β i k * cov[F k, G; P] := by
  refine forall_congr' fun i => ?_
  rw [covariance_factorModel_right hF hR hG i]

omit [Fintype ι] in
/-- **Non-unique factor premia.** If the loading columns are linearly dependent, that is, some
`d ≠ 0` has `∑ k, β i k * d k = 0` for every asset, then a premia vector `lam` of the multi-factor
pricing equation is never unique: `lam + d` satisfies the same equation. The premia
`λ k = Cov(F k, G)` are one solution; a single pricing factor pins down the prices of the assets,
not the premia of a redundant factor set. -/
theorem exists_ne_premia_of_dependent_loadings {m : ι → ℝ} {β : ι → κ → ℝ} {lam d : κ → ℝ}
    (hlam : ∀ i, m i = ∑ k, β i k * lam k) (hd0 : d ≠ 0) (hd : ∀ i, ∑ k, β i k * d k = 0) :
    ∃ lam' : κ → ℝ, lam' ≠ lam ∧ ∀ i, m i = ∑ k, β i k * lam' k :=
  ⟨lam + d, fun h => hd0 (by simpa using h), fun i => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hd i, add_zero]
    exact hlam i⟩

end FactorModel

end MathFinLib
