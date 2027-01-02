/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Init
public import MathFinLib.Choice.Portfolio.CAPMEquilibrium
public import MathFinLib.Choice.Portfolio.NoArbitrageDuality
public import MathFinLib.Choice.Portfolio.PricingFactor
public import MathFinLib.Pricing.Market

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
  Euclidean space of portfolios on `s`, provided by `Choice.Portfolio.NoArbitrageDuality`
  (`exists_coeffs_of_exactFactorNoArbitrage`), the same duality that gives the general
  pricing factor of `Choice.Portfolio.PricingFactor`.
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
* `factorPremium_eq_marketPremium`: the one-factor case prices exactly as the CAPM equilibrium. With
  the loading equal to the CAPM beta (`MathFinLib.beta`) and the market portfolio tangent
  (`CAPM_from_market_equilibrium`), if one asset has zero beta and another a nonzero beta, every
  premia decomposition is determined: any pair `lam₀, lam` reproducing the excess returns on all
  assets has `lam₀ = 0` and `lam` the market's expected excess return, so the decomposition takes
  the security market line's form. Existence is the exact-factor condition's job
  (`exists_premia_of_exactFactorNoArbitrage`). The bridge from the gross payoff `a` of the
  decomposition to the excess return `μ_excess` is not formalised: the statement takes the
  excess-return decomposition as its hypothesis (the link runs through
  `lam0_eq_of_zeroLoadingAsset`). This does not derive the CAPM: the equilibrium hypothesis is
  assumed, exactly as in `Choice.Portfolio.CAPMEquilibrium`.

* `exists_rossPremia_of_excessArbitrageFree`: the general theorem implies Ross's multi-factor
  equation for a return model with `K` factors. Absence of arbitrage for the excess returns gives
  the single pricing factor `G` of `exists_pricingFactor_grossReturns` (no factor model is used for
  that step), and then `E[R i] - Rf = ∑ k, β i k * λ k` with the premia `λ k = Cov(F k, G)`
  (`rossPremia_eq_covariance`). Conversely the multi-factor equation with these premia is the
  single-factor equation (`rossPremia_iff_covariance`). The two results are two presentations of
  one pricing relation, and the premia are not unique when the loading columns are dependent
  (`exists_ne_premia_of_dependent_loadings`). The distinction matters: the return model keeps
  its `K` factors; only the pricing equation is reduced to one.
  These statements live in `Choice.Portfolio.PricingFactor`, which depends neither on this
  module nor on the CAPM equilibrium. The CAPM's distinguishing feature, the identification of
  the single factor with a multiple of the market excess return, is in
  `Choice.Portfolio.CAPMEquilibrium`.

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

open ProbabilityTheory in
/-- **Ross's multi-factor equation from the general pricing-factor theorem.** In an exact factor
model `R i = a i + ∑ k, β i k * F k` with square-integrable factors, absence of arbitrage for the
excess returns `R i - Rf` gives factor premia `lam` with `E[R i] - Rf = ∑ k, β i k * lam k`. The
proof does not use the factor structure to find the pricing factor: it takes the portfolio factor
`G` of `exists_pricingFactor_grossReturns` and then `lam k = Cov(F k, G)`
(`rossPremia_eq_covariance`). The return model keeps its `K` factors; only the pricing equation
is reduced. The premia need not be unique (`exists_ne_premia_of_dependent_loadings`). -/
theorem exists_rossPremia_of_excessArbitrageFree {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {R : ι → Ω → ℝ} {Rf : ℝ} {a : ι → ℝ} {β : ι → κ → ℝ} {F : κ → Ω → ℝ}
    (hF : ∀ k, MemLp (F k) 2 P)
    (hR : ∀ i, ∀ᵐ ω ∂P, R i ω = a i + ∑ k, β i k * F k ω)
    (hna : ExcessArbitrageFree P fun i ω => R i ω - Rf) :
    ∃ lam : κ → ℝ, ∀ i, ∫ ω, R i ω ∂P - Rf = ∑ k, β i k * lam k := by
  have hR2 : ∀ i, MemLp (R i) 2 P := by
    intro i
    have hS : MemLp (∑ k, β i k • F k) 2 P :=
      memLp_finsetSum' _ fun k _ => (hF k).const_smul _
    have heq : R i =ᵐ[P] (fun _ : Ω => a i) + ∑ k, β i k • F k := by
      filter_upwards [hR i] with ω hω
      simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hω
    exact (memLp_congr_ae heq).2 ((memLp_const (a i)).add hS)
  obtain ⟨b, hb⟩ := exists_pricingFactor_grossReturns hR2 Rf hna
  have hG : MemLp (∑ j, b j • fun ω => R j ω - Rf) 2 P :=
    memLp_finsetSum' _ fun j _ => ((hR2 j).sub (memLp_const Rf)).const_smul (b j)
  exact ⟨fun k => cov[F k, ∑ j, b j • fun ω => R j ω - Rf; P], fun i =>
    rossPremia_eq_covariance hF hR hG hb i⟩


end MathFinLib
