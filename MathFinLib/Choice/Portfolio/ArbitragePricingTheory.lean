/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Init
public import MathFinLib.Choice.Portfolio.CAPMEquilibrium
public import MathFinLib.Pricing.Market
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The arbitrage pricing theory decomposition, exact factor model

The exact-factor arbitrage pricing theory of Ross: in a market whose assets follow the exact
factor model, the constant (factor-free) parts `a i` of the payoffs are an affine function of the
factor loadings. The content
is one hypothesis, the pricing-measure bridge that delivers it
(`exactFactorNoArbitrage_of_pricingMeasure`), and its consequence, the premia decomposition,
in two forms with two corollaries.

The hypothesis `ExactFactorNoArbitrage s t p a β` is the exact-factor no-arbitrage condition:
every portfolio `w` on the assets `s` that costs nothing (`∑ i ∈ s, w i * p i = 0`) and
carries no factor exposure (`∑ i ∈ s, w i * β i k = 0` for every factor `k ∈ t`) has zero
constant payoff part (`∑ i ∈ s, w i * a i = 0`), where `a i` is the factor-free part of asset `i`'s
payoff. This equals the expected payoff only when the factors have mean zero, a hypothesis not
made here: the proof cancels the factor terms pathwise. In the pairing `∑ w i * f i` over `s`
this says
that the payoffs are orthogonal to every portfolio orthogonal to the price vector and to the
loading columns.

## Main definitions

* `ExactFactorNoArbitrage`: the exact-factor no-arbitrage condition.

## Main results

* `exists_premia_of_exactFactorNoArbitrage`: the decomposition `a i = lam₀ + ∑ k ∈ t,
  lam k * β i k` from the condition at unit prices, over a finite asset set and a finite
  factor set (the exact-factor relation of Ross 1976, introduction, eqs. (2)-(5) and
  footnote 4; his Theorems I and II are asymptotic). The proof is the finite-dimensional
  duality `(Uᗮ)ᗮ = U` for the span `U` of the price vector and the loading columns in the
  Euclidean space of portfolios on `s`, consumed as a private lemma.
* `exactFactorNoArbitrage_of_pricingMeasure`: a pricing measure (`MathFinLib.Market.
  IsPricingMeasure`) with a deterministic numéraire delivers the condition at the prices of
  the claims paying each asset: the cost of such a portfolio is its discounted expected
  payoff, the factor terms cancel by the zero-exposure condition, and the deflator is the
  positive constant `f 0 / f T`.
* `exists_premia_of_isPricingMeasure`: the decomposition with general prices, packaged from
  the two steps. The premia come from the
  duality route, so integrability of the factors under the pricing measure is not assumed;
  no explicit formula for the premia in terms of the factors is given.
* `lam0_eq_of_zeroLoadingAsset`: the intercept `lam₀` of any unit-price premia decomposition
  is the payoff of an asset with zero loadings on the set, the risk-free return of the
  market.
* `factorPremium_eq_marketPremium`: the one-factor case prices exactly as the CAPM
  equilibrium. With the loading equal to the CAPM beta (`MathFinLib.beta`) and the market
  portfolio tangent (`CAPM_from_market_equilibrium`), every premia decomposition is
  determined: any pair `lam₀, lam` reproducing the excess returns on `s` has `lam₀ = 0` and
  `lam` the market's expected excess return, so the decomposition takes the security
  market line's form. Existence is the exact-factor condition's job
  (`exists_premia_of_exactFactorNoArbitrage`). The bridge from the gross payoff `a` of the
  decomposition to the excess return `μ_excess` is not formalised: the statement takes the
  excess-return decomposition as its hypothesis (the link runs through
  `lam0_eq_of_zeroLoadingAsset`). This does not derive the CAPM: the
  equilibrium hypothesis is assumed, exactly as in `Choice.Portfolio.CAPMEquilibrium`.

* `exists_pricingFactor`, `exists_pricingFactor_grossReturns`: for finitely many
  square-integrable assets on an arbitrary probability space, absence of arbitrage
  (`ExcessArbitrageFree`) gives portfolio weights `b` such that the single factor
  `F = ∑ j, b j • X j` satisfies `E[X i] = Cov(X i, F)` for every asset, with no factor
  structure, preferences, equilibrium, nonsingular covariance matrix or completeness assumed.
  The proof is the same duality step as above, applied to the covariance columns.
* `integral_pricingFactor_eq_variance`, `variance_pricingFactor_pos`,
  `expectedReturn_eq_riskFree_add_lambda_mul_beta`: `E[F] = Var(F)`, positivity of `Var(F)` when
  some premium is nonzero, and the relation `E[R i] = Rf + λ β i` with `λ = Var(F)`.
* `pricingFactor_eq_const_add_factorCombination`, `rossPremia_eq_covariance`: in the exact factor
  model the pricing factor is a constant plus a combination of the original factors, and the
  factor premia are `λ k = Cov(F k, G)`. The single-factor relation is a reduction of the pricing
  equation only: the return model keeps its `K` factors.
* `capm_pricingFactor_of_market_clearing`, `exists_marketFactor_iff_tangency`: under CAPM market
  clearing the pricing factor is the market excess return scaled by the inverse aggregate risk
  tolerance, and a multiple of the market return prices all assets exactly under the tangency
  condition. The CAPM's content is this identification, not the sufficiency of one factor.

## References

* [S. A. Ross, *The arbitrage theory of capital asset pricing*][Ross1976], introduction (the
  exact relation, eqs. (2)-(5), footnote 4; Theorems I and II are the asymptotic version)

## Tags

arbitrage pricing theory, APT, factor models, no arbitrage, exact factor, risk premia,
security market line, CAPM, MSC 91G15, MSC 91G20, JEL G11, JEL G12
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory
open scoped NNReal

variable {ι κ : Type*}

/-- The **exact-factor no-arbitrage condition** on assets `i ∈ s` with prices `p`, payoffs `a`
and factor loadings `β` over factors `k ∈ t`: every portfolio `w` that costs nothing
(`∑ i ∈ s, w i * p i = 0`) and carries no factor exposure (`∑ i ∈ s, w i * β i k = 0` for every
`k ∈ t`) has zero constant payoff part (`∑ i ∈ s, w i * a i = 0`). At unit prices
`p = fun _ => 1`
this is the condition of Ross's arbitrage pricing theory: a portfolio orthogonal to the price
vector and to every loading column is orthogonal to the payoffs. -/
def ExactFactorNoArbitrage (s : Finset ι) (t : Finset κ) (p a : ι → ℝ) (β : ι → κ → ℝ) :
    Prop :=
  ∀ w : ι → ℝ, (∑ i ∈ s, w i * p i = 0) → (∀ k ∈ t, ∑ i ∈ s, w i * β i k = 0) →
    ∑ i ∈ s, w i * a i = 0

/-- The payoffs of the exact-factor model lie in the span of the price vector and the loading
columns: the finite-dimensional duality step of the arbitrage pricing theory. The hypothesis is
`ExactFactorNoArbitrage`: a portfolio orthogonal (in the pairing `∑ w i * f i` over `s`) to the
price vector and to every loading column is orthogonal to the payoffs, so the payoffs lie in the
double orthogonal of that span, which for the finite-dimensional space of portfolios on `s` is
the span itself. -/
private lemma exists_coeffs_of_exactFactorNoArbitrage {ι κ : Type*}
    {s : Finset ι} {t : Finset κ} {p a : ι → ℝ} {β : ι → κ → ℝ}
    (h : ExactFactorNoArbitrage s t p a β) :
    ∃ lam₀ : ℝ, ∃ lam : κ → ℝ, ∀ i ∈ s, a i = p i * lam₀ + ∑ k ∈ t, lam k * β i k := by
  classical
  -- the price vector and the loading columns, restricted to the assets in `s`
  set v : Option ↥t → EuclideanSpace ℝ ↥s := fun b =>
    Option.elim b (WithLp.toLp 2 fun i : ↥s => p ↑i) fun k =>
      WithLp.toLp 2 fun i : ↥s => β ↑i ↑k with hv
  set U : Submodule ℝ (EuclideanSpace ℝ ↥s) := Submodule.span ℝ (Set.range v) with hU
  have key : WithLp.toLp 2 (fun i : ↥s => a ↑i) ∈ U := by
    rw [← Submodule.orthogonal_orthogonal U]
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [Submodule.mem_orthogonal] at hw
    have hinner : ∀ g : ι → ℝ,
        inner ℝ w (WithLp.toLp 2 fun i : ↥s => g ↑i) = ∑ i : ↥s, w.ofLp i * g ↑i := fun g => by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    have hinner' : ∀ g : ι → ℝ,
        inner ℝ (WithLp.toLp 2 fun i : ↥s => g ↑i) w = ∑ i : ↥s, w.ofLp i * g ↑i := fun g => by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    rw [hinner a]
    -- the generators of `U` give the zero-cost and zero-exposure conditions
    have hgen : ∀ b : Option ↥t, inner ℝ (v b) w = 0 := fun b =>
      hw (v b) (Submodule.subset_span (Set.mem_range_self b))
    -- extend `w` by zero outside `s`
    set w' : ι → ℝ := fun j => if hj : j ∈ s then w.ofLp ⟨j, hj⟩ else 0 with hw'
    have coeSum : ∀ f : ι → ℝ, ∑ i ∈ s, f i = ∑ i : ↥s, f ↑i := fun f =>
      (Finset.sum_coe_sort s f).symm
    have w'coe : ∀ i : ↥s, w' ↑i = w.ofLp i := fun i => by simp [hw', i.2]
    have hcost : ∑ i ∈ s, w' i * p i = 0 := by
      rw [coeSum (fun i => w' i * p i),
        Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset ↥s)) => by rw [w'coe i],
        ← hinner' p]
      exact hgen none
    have hexpo : ∀ k ∈ t, ∑ i ∈ s, w' i * β i k = 0 := by
      intro k hk
      rw [coeSum (fun i => w' i * β i k),
        Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset ↥s)) => by rw [w'coe i],
        ← hinner' (fun j => β j k)]
      exact hgen (some ⟨k, hk⟩)
    have hna := h w' hcost hexpo
    rw [coeSum (fun i => w' i * a i),
      Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset ↥s)) => by rw [w'coe i]] at hna
    exact hna
  rw [Submodule.mem_span_range_iff_exists_fun ℝ] at key
  obtain ⟨c, hc⟩ := key
  set lam : κ → ℝ := fun k => if hk : k ∈ t then c (some ⟨k, hk⟩) else 0 with hlam
  refine ⟨c none, lam, fun i hi => ?_⟩
  have hcoord : (∑ b, c b • v b).ofLp ⟨i, hi⟩ = a ↑i := by
    rw [hc]
  have hcoord' : (∑ b, c b • v b).ofLp ⟨i, hi⟩
      = c none * p ↑i + ∑ k : ↥t, c (some k) * β ↑i ↑k := by
    simp [hv]
  have hlamcoe : ∀ k : ↥t, lam ↑k = c (some k) := fun k => by simp [hlam, k.2]
  have coeSumT : ∀ g : κ → ℝ, ∑ k ∈ t, g k = ∑ k : ↥t, g ↑k := fun g =>
    (Finset.sum_coe_sort t g).symm
  rw [← hcoord, hcoord', mul_comm (p ↑i) (c none), coeSumT (fun k => lam k * β ↑i k),
    Finset.sum_congr rfl fun k (_ : k ∈ (Finset.univ : Finset ↥t)) => by rw [← hlamcoe k]]

/-- **The arbitrage pricing theory decomposition** (exact factor model, the relation of Ross
1976, introduction). If every
portfolio on the assets `s` that costs nothing (the assets are priced at one) and carries no
factor exposure has zero constant payoff part, the constant parts `a i` are affine in the
loadings:
there is an intercept `lam₀` and factor premia `lam k` with `a i = lam₀ + ∑ k ∈ t, lam k * β i k`
for every asset `i ∈ s`. The hypothesis is the exact-factor no-arbitrage condition
(`ExactFactorNoArbitrage`) at unit prices: a portfolio orthogonal to the price vector and to
every loading column is orthogonal to the payoffs. The premia are not unique unless the
columns are independent; when an asset `i₀ ∈ s` has zero loadings, `lam₀` is its payoff,
the risk-free return of the market (`lam0_eq_of_zeroLoadingAsset`). -/
theorem exists_premia_of_exactFactorNoArbitrage {ι κ : Type*}
    {s : Finset ι} {t : Finset κ} {a : ι → ℝ} {β : ι → κ → ℝ}
    (h : ExactFactorNoArbitrage s t (fun _ => 1) a β) :
    ∃ lam₀ : ℝ, ∃ lam : κ → ℝ, ∀ i ∈ s, a i = lam₀ + ∑ k ∈ t, lam k * β i k := by
  obtain ⟨lam₀, lam, hlam⟩ := exists_coeffs_of_exactFactorNoArbitrage h
  exact ⟨lam₀, lam, fun i hi => by rw [hlam i hi, one_mul]⟩

/-- **A pricing measure delivers the exact-factor no-arbitrage condition.** In a market whose
assets `i ∈ s` pay `a i + ∑ k ∈ t, β i k * F k` at `T`, with a deterministic numéraire and a
pricing measure `Q` up to `T`, every portfolio that costs nothing at the prices
`M.price Q (.pay T (.obs i T))` and carries no factor exposure has zero constant
payoff part (`∑ i ∈ s, w i * a i = 0`): the cost is the discounted expected payoff by the
martingale property, the factor
terms cancel by the zero-exposure condition, and the deflator is the positive constant
`f 0 / f T`. This is the no-arbitrage step of the arbitrage pricing theory in the library's
pricing vocabulary: a pricing measure certifies the condition that
`exists_premia_of_isPricingMeasure` consumes. -/
theorem exactFactorNoArbitrage_of_pricingMeasure
    {ι κ Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    {M : MathFinLib.Market ι Ω} {T : ℝ≥0} {Q : Measure Ω} (hQ : M.IsPricingMeasure T Q)
    (f : ℝ≥0 → ℝ) (hN : ∀ τ ω, M.numeraire τ ω = f τ)
    {s : Finset ι} {t : Finset κ} {a : ι → ℝ} {β : ι → κ → ℝ} {F : κ → Ω → ℝ}
    (hR : ∀ i ∈ s, ∀ ω, M.asset i T ω = a i + ∑ k ∈ t, β i k * F k ω) :
    ExactFactorNoArbitrage s t (fun i => M.price Q (.pay T (.obs i T))) a β := by
  have hD : ∀ τ ω, M.deflator τ ω = f 0 / f τ := fun τ ω => Market.deflator_of_numeraire hN τ ω
  have hfpos : ∀ τ, 0 < f τ := fun τ => by
    simpa [hN τ] using M.numeraire_pos τ (Classical.arbitrary Ω)
  -- each deflated asset at `T` is integrable, hence so is the product with the deflator
  have hint (i : ι) (_ : i ∈ s) := hQ.integrable_deflator_mul_asset (hN 0) i
  intro w hw_cost hw_expo
  -- the price of each claim is the integral of the deflated payoff
  have hprice : ∀ i ∈ s, M.price Q (.pay T (.obs i T))
      = ∫ ω, M.deflator T ω * M.asset i T ω ∂Q := fun i _ =>
    Contracts.Contract.value_pay Q M.deflator M.asset T (.obs i T)
  -- the factor terms cancel by the zero-exposure condition
  have hfactor : ∀ ω, ∑ i ∈ s, w i * M.asset i T ω = ∑ i ∈ s, w i * a i := by
    intro ω
    have h1 : ∑ i ∈ s, w i * M.asset i T ω
        = ∑ i ∈ s, (w i * a i + w i * ∑ k ∈ t, β i k * F k ω) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hR i hi ω, mul_add]
    rw [h1, Finset.sum_add_distrib]
    have h2 : ∑ i ∈ s, w i * ∑ k ∈ t, β i k * F k ω
        = ∑ i ∈ s, ∑ k ∈ t, w i * (β i k * F k ω) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    have h3 : ∑ i ∈ s, ∑ k ∈ t, w i * (β i k * F k ω)
        = ∑ k ∈ t, ∑ i ∈ s, w i * (β i k * F k ω) := by
      rw [Finset.sum_comm]
    have h4 : ∑ k ∈ t, ∑ i ∈ s, w i * (β i k * F k ω) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hsw : ∑ i ∈ s, w i * (β i k * F k ω) = F k ω * ∑ i ∈ s, w i * β i k := by
        refine Eq.symm ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsw, hw_expo k hk, mul_zero]
    rw [h2, h3, h4, add_zero]
  have hpoint : ∀ ω : Ω, ∑ i ∈ s, w i * (M.deflator T ω * M.asset i T ω)
      = M.deflator T ω * ∑ i ∈ s, w i * M.asset i T ω := by
    intro ω
    refine Eq.symm ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hfs : ∀ i ∈ s, Integrable (fun ω => w i * (M.deflator T ω * M.asset i T ω)) Q := by
    intro i hi
    simpa only [smul_eq_mul] using (hint i hi).const_mul (w i)
  have hsplit : ∫ (a : Ω), ∑ i ∈ s, w i * (M.deflator T a * M.asset i T a) ∂Q
      = ∑ i ∈ s, ∫ (a : Ω), w i * (M.deflator T a * M.asset i T a) ∂Q :=
    MeasureTheory.integral_finsetSum s hfs
  have hterms : ∀ i ∈ s, ∫ (a : Ω), w i * (M.deflator T a * M.asset i T a) ∂Q
      = w i * M.price Q (.pay T (.obs i T)) := by
    intro i hi
    rw [hprice i hi, ← integral_const_mul (w i) (fun a => M.deflator T a * M.asset i T a)]
  have hinteg : ∫ ω, M.deflator T ω * (∑ i ∈ s, w i * M.asset i T ω) ∂Q = 0 := by
    rw [← integral_congr_ae (MeasureTheory.ae_of_all _ hpoint), hsplit,
      Finset.sum_congr rfl hterms]
    exact hw_cost
  have : IsProbabilityMeasure Q := hQ.isProb
  have hval : ∫ ω, M.deflator T ω * (∑ i ∈ s, w i * M.asset i T ω) ∂Q
      = f 0 / f T * ∑ i ∈ s, w i * a i := by
    rw [integral_congr_ae (MeasureTheory.ae_of_all Q fun ω => by rw [hfactor ω]),
      integral_mul_const,
      integral_congr_ae (MeasureTheory.ae_of_all Q fun ω => by rw [hD T ω]),
      integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hfne : f 0 / f T ≠ 0 := div_ne_zero (hfpos 0).ne' (hfpos T).ne'
  exact (mul_eq_zero.mp (by rw [← hval]; exact hinteg)).resolve_left hfne

/-- **The arbitrage pricing theory decomposition from a pricing measure** (exact factor model,
the relation of Ross 1976, introduction): if a market with deterministic numéraire `f` and a
pricing measure `Q` up to `T`
has assets `i ∈ s` paying `a i + ∑ k ∈ t, β i k * F k` at `T`, then there is an intercept `lam₀`
and factor premia `lam k` with, for every asset `i ∈ s`,

`a i = p i * lam₀ + ∑ k ∈ t, lam k * β i k`, where `p i` is the price of the claim paying
asset `i` at `T` under `Q`.

This packages the two steps of the theory: `exactFactorNoArbitrage_of_pricingMeasure` derives
the exact-factor no-arbitrage condition from the pricing measure, and the finite-dimensional
duality inside `exists_premia_of_exactFactorNoArbitrage` turns the condition into the
decomposition. At unit prices `p` the statement is the decomposition of
`exists_premia_of_exactFactorNoArbitrage`; the one-factor case with the market portfolio as
the factor is the CAPM's security market line: under the CAPM equilibrium hypothesis, the
loading hypothesis (the loading is the CAPM beta), and a zero-loading asset and a
nonzero-loading asset on the set, `factorPremium_eq_marketPremium` pins every premia
decomposition to `lam₀ = 0` and `lam` the market's excess return. -/
theorem exists_premia_of_isPricingMeasure
    {ι κ Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    {M : MathFinLib.Market ι Ω} {T : ℝ≥0} {Q : Measure Ω} (hQ : M.IsPricingMeasure T Q)
    (f : ℝ≥0 → ℝ) (hN : ∀ τ ω, M.numeraire τ ω = f τ)
    {s : Finset ι} {t : Finset κ} {a : ι → ℝ} {β : ι → κ → ℝ} {F : κ → Ω → ℝ}
    (hR : ∀ i ∈ s, ∀ ω, M.asset i T ω = a i + ∑ k ∈ t, β i k * F k ω) :
    ∃ lam₀ : ℝ, ∃ lam : κ → ℝ, ∀ i ∈ s,
      a i = M.price Q (.pay T (.obs i T)) * lam₀ + ∑ k ∈ t, lam k * β i k :=
  exists_coeffs_of_exactFactorNoArbitrage
    (exactFactorNoArbitrage_of_pricingMeasure hQ f hN hR)

/-- The intercept `lam₀` of any unit-price premia decomposition is the payoff of an asset
with zero loadings on the set: that asset is riskless, so `lam₀` is the risk-free return of
the market. At general prices the intercept is the per-unit-price coefficient, and the
corollary does not apply to it. -/
theorem lam0_eq_of_zeroLoadingAsset {ι κ : Type*}
    {s : Finset ι} {t : Finset κ} {a : ι → ℝ} {β : ι → κ → ℝ}
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hβ : ∀ k ∈ t, β i₀ k = 0)
    (lam₀ : ℝ) (lam : κ → ℝ) (hdec : ∀ i ∈ s, a i = lam₀ + ∑ k ∈ t, lam k * β i k) :
    lam₀ = a i₀ := by
  have h := hdec i₀ hi₀
  rw [Finset.sum_congr rfl fun k hk => by rw [hβ k hk, mul_zero], Finset.sum_const_zero,
    add_zero] at h
  exact h.symm

open Matrix in
/-- The one-factor case prices exactly as the CAPM equilibrium: if the single factor's loading
is the CAPM beta (`MathFinLib.beta` of the asset's marginal variance in the market portfolio over
the market variance `w_M ⬝ᵥ (Sg *ᵥ w_M)`) and the market portfolio satisfies the tangency
first-order condition, the premia of the arbitrage pricing theory, should they exist (the
exact-factor no-arbitrage condition supplies them at unit prices,
`exists_premia_of_exactFactorNoArbitrage`), are determined: every pair `lam₀, lam` with
`μ_excess i = lam₀ + lam * β i` has `lam₀ = 0` and `lam = w_M ⬝ᵥ μ_excess`,
the market's expected excess return, so the decomposition takes the security
market line's form `μ i = lam * β i`. The hypotheses include a zero-loading asset and a
nonzero-loading asset: they pin the intercept and identify the premium in this proof's
argument. The decomposition is stated for excess returns `μ_excess`; the bridge from the gross
payoff `a` of `exists_premia_of_isPricingMeasure` to `μ_excess` is not formalised here (the link
goes through `lam0_eq_of_zeroLoadingAsset`). The equilibrium relation is
`CAPM_from_market_equilibrium`. -/
theorem factorPremium_eq_marketPremium {ι : Type*} [Fintype ι]
    {Sg : Matrix ι ι ℝ} {w_M μ_excess β : ι → ℝ}
    (h_FOC : ∀ j k, μ_excess k * (Sg *ᵥ w_M) j = μ_excess j * (Sg *ᵥ w_M) k)
    (h_var : w_M ⬝ᵥ (Sg *ᵥ w_M) ≠ 0)
    {i₀ i₁ : ι} (hβ₀ : β i₀ = 0) (hβ₁ : β i₁ ≠ 0)
    (hload : ∀ i, β i = beta ((Sg *ᵥ w_M) i) (w_M ⬝ᵥ (Sg *ᵥ w_M))) :
    ∀ lam₀ : ℝ, ∀ lam : ℝ, (∀ i, μ_excess i = lam₀ + lam * β i) →
      lam₀ = 0 ∧ lam = w_M ⬝ᵥ μ_excess := by
  have hcapm : ∀ i, μ_excess i = β i * (w_M ⬝ᵥ μ_excess) := fun i => by
    rw [hload i]
    exact CAPM_from_market_equilibrium w_M μ_excess Sg i h_var h_FOC
  have h0 : μ_excess i₀ = 0 := by rw [hcapm i₀, hβ₀, zero_mul]
  intro lam₀ lam hdec
  have h1 := hdec i₀
  rw [hβ₀, mul_zero, add_zero, h0, eq_comm] at h1
  have h2 := hdec i₁
  rw [h1, zero_add, hcapm i₁, mul_comm (β i₁) (w_M ⬝ᵥ μ_excess),
    mul_left_inj' hβ₁] at h2
  exact ⟨h1, h2.symm⟩

/-! ### One pricing factor suffices

The exact-factor relation above prices with the `K` given factors. The results below show that
no-arbitrage alone, for finitely many square-integrable assets on an arbitrary probability space,
already yields a *single* pricing factor: the excess payoff of one traded portfolio. The model that
generates the returns is not touched: these statements concern pricing, not the number of factors
needed to describe the joint behaviour of returns. -/

section SinglePricingFactor

open ProbabilityTheory Matrix

variable {ι : Type*} [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **No arbitrage for excess payoffs.** A portfolio `w` of the excess payoffs `X i` costs nothing
(the positions are financed in the riskless asset), so it may not have a payoff that is almost
surely nonnegative without being almost surely zero. -/
def ExcessArbitrageFree (P : Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  ∀ w : ι → ℝ, (∀ᵐ ω ∂P, 0 ≤ ∑ i, w i * X i ω) → ∀ᵐ ω ∂P, ∑ i, w i * X i ω = 0

/-- The expected payoff of a portfolio is the weighted sum of the expected payoffs. -/
lemma integral_portfolio_eq {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) (w : ι → ℝ) :
    ∫ ω, (∑ i, w i • X i) ω ∂P = ∑ i, w i * ∫ ω, X i ω ∂P := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun i _ => ((hX i).integrable one_le_two).const_mul (w i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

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

/-- **A single pricing factor from no-arbitrage** (excess payoffs). For finitely many
square-integrable excess payoffs `X i` on a probability space with no arbitrage, there are
portfolio weights `b` such that the excess payoff `F = ∑ j, b j • X j` prices every asset:
`E[X i] = Cov(X i, F)`. Neither a factor structure, preferences, equilibrium, a nonsingular
covariance matrix nor market completeness is assumed. The proof shows `E[X] ⟂ ker Σ`, because a
portfolio in `ker Σ` has zero variance (`sum_mul_integral_eq_zero_of_variance_eq_zero`), and then
reuses the double-orthogonal step of the exact-factor theorem, with the covariance columns as the
loadings and a zero price vector. -/
theorem exists_pricingFactor {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (hna : ExcessArbitrageFree P X) :
    ∃ b : ι → ℝ, ∀ i, ∫ ω, X i ω ∂P = cov[X i, ∑ j, b j • X j; P] := by
  have h : ExactFactorNoArbitrage (Finset.univ : Finset ι) (Finset.univ : Finset ι)
      (fun _ => (0 : ℝ)) (fun i => ∫ ω, X i ω ∂P) (fun i k => cov[X i, X k; P]) := by
    intro w _ hw
    have hmv : (Matrix.of fun i j ↦ cov[X i, X j; P]) *ᵥ w = 0 := funext fun k => by
      have hk := hw k (Finset.mem_univ k)
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← hk]
      exact Finset.sum_congr rfl fun j _ => by rw [covariance_comm (X k) (X j), mul_comm]
    have hvar : Var[∑ i, w i • X i; P] = 0 := by
      rw [← dotProduct_mulVec_covariance_eq_variance w X hX, hmv, dotProduct_zero]
    exact sum_mul_integral_eq_zero_of_variance_eq_zero hX hna w hvar
  obtain ⟨_, lam, hlam⟩ := exists_coeffs_of_exactFactorNoArbitrage h
  refine ⟨lam, fun i => ?_⟩
  rw [hlam i (Finset.mem_univ i), zero_mul, zero_add,
    ← mulVec_covariance_eq_covariance X hX lam i]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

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

/-- **The pricing factor has expectation equal to its variance**: if `F = ∑ j, b j • X j` prices
every asset, `E[X i] = Cov(X i, F)`, then `E[F] = Var(F)`. -/
theorem integral_pricingFactor_eq_variance {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (b : ι → ℝ) (hb : ∀ i, ∫ ω, X i ω ∂P = cov[X i, ∑ j, b j • X j; P]) :
    ∫ ω, (∑ j, b j • X j) ω ∂P = Var[∑ j, b j • X j; P] := by
  have hF : MemLp (∑ j, b j • X j) 2 P := memLp_finsetSum' _ fun j _ => (hX j).const_smul (b j)
  rw [integral_portfolio_eq hX b, ← covariance_self hF.aemeasurable,
    covariance_sum_left (fun j => (hX j).const_smul (b j)) hF]
  exact Finset.sum_congr rfl fun j _ => by rw [hb j, covariance_smul_left]

/-- **The pricing factor has positive variance** as soon as some asset has a nonzero expected
excess payoff. -/
theorem variance_pricingFactor_pos {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (b : ι → ℝ) (hb : ∀ i, ∫ ω, X i ω ∂P = cov[X i, ∑ j, b j • X j; P])
    (hμ : ∃ i, ∫ ω, X i ω ∂P ≠ 0) : 0 < Var[∑ j, b j • X j; P] := by
  rcases (variance_nonneg (∑ j, b j • X j) P).lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨i, hi⟩ := hμ
  have h0 : b ⬝ᵥ ((Matrix.of fun i j ↦ cov[X i, X j; P]) *ᵥ b) = 0 := by
    rw [dotProduct_mulVec_covariance_eq_variance b X hX]
    exact h.symm
  have hz := ((posSemidef_covariance X hX).dotProduct_mulVec_zero_iff (x := b)).1
    (by rw [star_trivial]; exact h0)
  apply hi
  rw [hb i, ← mulVec_covariance_eq_covariance X hX b i, hz]
  simp

omit [Fintype ι] [IsProbabilityMeasure P] in
/-- **The single-factor pricing relation** `E[R i] = Rf + λ β i` with `λ = Var(F)` and
`β i = Cov(R i, F) / Var(F)`, from the covariance form `E[R i] - Rf = Cov(R i, F)` of a pricing
factor `F` of nonzero variance. -/
theorem expectedReturn_eq_riskFree_add_lambda_mul_beta {R : ι → Ω → ℝ} {Rf : ℝ} {F : Ω → ℝ}
    (hF : Var[F; P] ≠ 0) (hpr : ∀ i, ∫ ω, R i ω ∂P - Rf = cov[R i, F; P]) (i : ι) :
    ∫ ω, R i ω ∂P = Rf + Var[F; P] * beta cov[R i, F; P] Var[F; P] := by
  have h : Var[F; P] * beta cov[R i, F; P] Var[F; P] = cov[R i, F; P] := by
    rw [beta]
    field_simp
  rw [h]
  linarith [hpr i]

/-- **The pricing factor is a constant plus a combination of the original factors.** In the exact
factor model `R j = a j + ∑ k, β j k * F k`, the portfolio factor `∑ j, b j • (R j - Rf)` equals,
pointwise, the constant `∑ j, b j * (a j - Rf)` plus the combination `∑ k, c k * F k` of the
original factors with coefficients `c k = ∑ j, b j * β j k`. -/
theorem pricingFactor_eq_const_add_factorCombination {κ : Type*} [Fintype κ]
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
/-- **Ross's factor premia are covariances with the pricing factor.** In the exact factor model
`R i = a i + ∑ k, β i k * F k`, any `G` that prices every asset in covariance form,
`E[R i] - Rf = Cov(R i, G)` (for instance the portfolio factor of
`exists_pricingFactor_grossReturns`), gives the multi-factor relation
`E[R i] - Rf = ∑ k, β i k * λ k` with the explicit premia `λ k = Cov(F k, G)`. So the single-factor and the multi-factor pricing equations are two
presentations of the same relation; the return model keeps its `K` factors. -/
theorem rossPremia_eq_covariance {κ : Type*} [Fintype κ] {R : ι → Ω → ℝ} {Rf : ℝ}
    {a : ι → ℝ} {β : ι → κ → ℝ} {F : κ → Ω → ℝ} (hF : ∀ k, MemLp (F k) 2 P)
    (hR : ∀ i ω, R i ω = a i + ∑ k, β i k * F k ω) {G : Ω → ℝ} (hG : MemLp G 2 P)
    (hpr : ∀ i, ∫ ω, R i ω ∂P - Rf = cov[R i, G; P]) (i : ι) :
    ∫ ω, R i ω ∂P - Rf = ∑ k, β i k * cov[F k, G; P] := by
  have hS : MemLp (∑ k, β i k • F k) 2 P := memLp_finsetSum' _ fun k _ => (hF k).const_smul _
  have hRi : R i = fun ω => a i + (∑ k, β i k • F k) ω := funext fun ω => by
    simp [hR i ω, Finset.sum_apply]
  rw [hpr i, hRi, covariance_const_add_left (hS.integrable one_le_two) (a i),
    covariance_sum_left (fun k => (hF k).const_smul _) hG]
  exact Finset.sum_congr rfl fun k _ => by rw [covariance_smul_left]

/-- **The CAPM's pricing factor is the market excess return.** Mean–variance investors with risk
tolerances `t k` hold optimal positions `w k` in assets with square-integrable excess payoffs `X`
and expected excess payoffs `m`, and the positions add up to the market portfolio `w_M`. Then the
portfolio factor `∑ j, (T⁻¹ * w_M j) • X j`, the market excess return scaled by the inverse
aggregate risk tolerance `T = ∑ k, t k`, prices every asset: `E[X i] = Cov(X i, F)`. Beta pricing is
unchanged by this scale. What the CAPM adds to `exists_pricingFactor` is therefore not that one
factor suffices, but the identification of that factor with the market portfolio, which comes from
the market-clearing and mean–variance hypotheses (`exists_meanVariance_clearing_iff`). -/
theorem capm_pricingFactor_of_market_clearing {κ : Type*} [Fintype κ] [Nonempty κ]
    {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) {t : κ → ℝ} (ht : ∀ k, 0 < t k)
    {w : κ → ι → ℝ} {w_M m : ι → ℝ}
    (hopt : ∀ k, IsMaxOn (fun x ↦ x ⬝ᵥ m -
      x ⬝ᵥ (Matrix.of (fun i j ↦ cov[X i, X j; P]) *ᵥ x) / (2 * t k)) Set.univ (w k))
    (hclear : ∑ k, w k = w_M) (hm : ∀ i, m i = ∫ ω, X i ω ∂P) (i : ι) :
    ∫ ω, X i ω ∂P = cov[X i, ∑ j, ((∑ k, t k)⁻¹ * w_M j) • X j; P] := by
  have h := (exists_meanVariance_clearing_iff (posSemidef_covariance X hX) ht).1
    ⟨w, hopt, hclear⟩
  have hsum : (∑ j, ((∑ k, t k)⁻¹ * w_M j) • X j) = (∑ k, t k)⁻¹ • ∑ j, w_M j • X j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
  rw [← hm i, h, Pi.smul_apply, smul_eq_mul, mulVec_covariance_eq_covariance X hX w_M i, hsum,
    covariance_smul_right]

/-- **When the market return is a pricing factor.** A scalar multiple of the market excess return
`∑ k, w k • X k` (of nonzero variance) prices every asset, `μ i = c * Cov(X i, R_M)`, exactly when
the expected excess payoffs `μ` satisfy the tangency cross-product condition of the CAPM
(`CAPM_from_market_equilibrium`). So the security market line is the single-factor relation
`exists_pricingFactor` for the particular factor that is proportional to the market return; the
tangency condition is what the general relation does not provide. -/
theorem exists_marketFactor_iff_tangency {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P)
    (w μ : ι → ℝ) (hvar : Var[∑ k, w k • X k; P] ≠ 0) :
    (∃ c : ℝ, ∀ i, μ i = c * cov[X i, ∑ k, w k • X k; P]) ↔
      ∀ j k, μ k * cov[X j, ∑ l, w l • X l; P] = μ j * cov[X k, ∑ l, w l • X l; P] := by
  constructor
  · rintro ⟨c, hc⟩ j k
    rw [hc k, hc j]
    ring
  · intro hFOC
    refine ⟨(w ⬝ᵥ μ) / Var[∑ k, w k • X k; P], fun i => ?_⟩
    have h := capm_from_market_equilibrium_covariance X hX w μ i hvar hFOC
    rw [h, beta]
    ring

end SinglePricingFactor

end MathFinLib
