/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Init
public import MathFinLib.Choice.Portfolio.PricingFactor

/-!
# A pricing factor is a signed stochastic discount factor

Finitely many square-integrable excess payoffs `X i = R i - Rf` on an arbitrary probability space
`(Ω, P)`, with a riskless gross return `Rf ≠ 0`. This module proves that the covariance pricing
equation `E[X i] = Cov(X i, G)` of `PricingFactor.lean` and a **signed** stochastic discount factor
are the same information.

To price a traded terminal payoff `Y` by an expectation under the physical measure, seek a
single random weighting function `D` such that its initial price is `p(Y) = E[D * Y]`.
Taking one unit of the riskless terminal payoff, whose price is `1 / Rf`, requires
`E[D] = 1 / Rf`. An asset financed by the riskless asset pays the excess payoff `X i` at zero
initial cost, so `E[D * X i] = 0` is required. A square-integrable function satisfying these
two conditions is a *signed stochastic discount factor* (`IsExcessSDF`).
Equivalently, it prices the unit-cost gross returns at one: `E[D * R i] = 1`
(`IsExcessSDF.integral_mul_gross`). By linearity this prices every traded portfolio
(`IsExcessSDF.integral_mul_portfolio_gross`). Its sign is unrestricted; this pricing
representation alone neither asserts absence of arbitrage nor prices every untraded payoff
uniquely.

* From a pricing factor `G = ∑ j, b j • X j` the kernel `m = 1 + E[G] - G`
  (`normalisedKernel`) has `E[m] = 1`, `E[m * X i] = 0`, `E[m * R i] = Rf`, and
  `D = m / Rf` (`pricingKernel`) is a discount factor (`isExcessSDF_pricingKernel`).
* Conversely a discount factor `D` gives the covariance equation with the factor `-Rf • D`
  (`IsExcessSDF.covariance_eq`). This factor need not itself be a traded excess payoff.
  The zero-variance zero-premium condition gives a traded pricing factor separately
  (`exists_isPricingWeights_of_isExcessSDF`).
* Together with `exists_isPricingWeights_iff` this is the equivalence of the three statements
  *zero-variance portfolios have zero premium*, *a pricing factor exists* and *a square-integrable
  signed discount factor exists* (`exists_isExcessSDF_iff`,
  `exists_isExcessSDF_iff_zeroVarianceZeroPremium`).
* Absence of arbitrage implies these statements (`ExcessArbitrageFree`, see
  `zeroVarianceZeroPremium_of_excessArbitrageFree`), but not conversely. A discount factor that is
  almost surely strictly positive does give no arbitrage
  (`excessArbitrageFree_of_isExcessSDF_pos`).
* The kernel `pricingKernel` built from traded payoffs is almost surely unique
  (`pricingKernel_ae_eq`) and has the least variance among all discount factors
  (`IsExcessSDF.variance_eq_add`, `IsExcessSDF.ae_eq_pricingKernel_of_variance_le`): the
  Hansen–Jagannathan kernel. It can be negative even in an arbitrage-free market; existence of
  some strictly positive discount factor is a different, stronger statement.
* `Choice.Portfolio.PricingFactorEquivalence` combines these results with the security market
  line and the one-period FTAP. In particular every square-integrable SDF has the form
  `D = K + H`, with `K = pricingKernel` for the pricing factor and `H` orthogonal to the
  constant payoff and each excess payoff. For `Rf > 0`, no arbitrage is equivalent to the
  existence of a strictly positive such extension (`excessArbitrageFree_iff_exists_pos_kernel_add`).

## Main definitions

* `IsExcessSDF`: a square-integrable signed discount factor for the excess payoffs.
* `normalisedKernel`, `pricingKernel`: `1 + E[F] - F` and `(1 + E[F] - F) / Rf`.

## Main results

* `isExcessSDF_pricingKernel`, `exists_isPricingWeights_of_isExcessSDF`, `exists_isExcessSDF_iff`.
* `IsExcessSDF.integral_mul_gross`, `IsExcessSDF.integral_mul_portfolio_gross`.
* `excessArbitrageFree_of_isExcessSDF_pos`.
* `IsExcessSDF.variance_eq_add`: least variance of the traded kernel.

## References

* [L. P. Hansen and R. Jagannathan, *Implications of security market data for models of dynamic
  economies*][HansenJagannathan1991]
* [S. A. Ross, *The arbitrage theory of capital asset pricing*][Ross1976]
* [R. Roll, *A critique of the asset pricing theory's tests Part I: On past and potential
  testability of the theory*][Roll1977]

## Tags

stochastic discount factor, pricing kernel, pricing factor, no arbitrage, beta pricing,
MSC 91G10, MSC 91G15, JEL G12
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory

/-- **A square-integrable signed stochastic discount factor** for the excess payoffs `X i` over a
riskless gross return `Rf`. The weighting function `D` prices a traded payoff `Y` via
`E[D * Y]`: the unit terminal payoff costs `1 / Rf` and each excess payoff costs zero.
Thus `E[D] = 1 / Rf` and `E[D * X i] = 0`. It need not be positive.
The definition is algebraic; Lean's division is total, so at `Rf = 0` it is still defined,
but it has no riskless-numeraire interpretation. -/
structure IsExcessSDF {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (X : ι → Ω → ℝ)
    (Rf : ℝ) (D : Ω → ℝ) : Prop where
  memLp : MemLp D 2 P
  mean : ∫ ω, D ω ∂P = 1 / Rf
  prices : ∀ i, ∫ ω, D ω * X i ω ∂P = 0

variable {ι : Type*} [Fintype ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

section Kernel

variable {X : ι → Ω → ℝ} {Rf : ℝ} {D : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- A kernel that prices each excess payoff at zero prices every portfolio of them at zero. -/
theorem integral_mul_portfolio_eq_zero (hX : ∀ i, MemLp (X i) 2 P) (hD : MemLp D 2 P)
    (hp : ∀ i, ∫ ω, D ω * X i ω ∂P = 0) (w : ι → ℝ) :
    ∫ ω, D ω * ∑ i, w i * X i ω ∂P = 0 := by
  have e : (fun ω => D ω * ∑ i, w i * X i ω) = fun ω => ∑ i, w i * (D ω * X i ω) := by
    funext ω
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hi : ∀ i, Integrable (fun ω => w i * (D ω * X i ω)) P := fun i =>
    (hD.integrable_mul (hX i)).const_mul (w i)
  rw [e, integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hp i, mul_zero]

omit [IsProbabilityMeasure P] in
/-- The product of a square-integrable kernel with a portfolio is integrable. -/
theorem integrable_mul_portfolio (hX : ∀ i, MemLp (X i) 2 P) (hD : MemLp D 2 P) (w : ι → ℝ) :
    Integrable (fun ω => D ω * ∑ i, w i * X i ω) P := by
  have e : (fun ω => D ω * ∑ i, w i * X i ω) = fun ω => ∑ i, w i * (D ω * X i ω) := by
    funext ω
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun i _ => (hD.integrable_mul (hX i)).const_mul (w i)

/-- **A kernel with nonzero mean that prices the excess payoffs at zero forces zero-variance
portfolios to have zero premium.** Such a portfolio is almost surely a constant `c`, and
`0 = E[D * c] = c * E[D]`. -/
theorem zeroVarianceZeroPremium_of_kernel (hX : ∀ i, MemLp (X i) 2 P) (hD : MemLp D 2 P)
    (hmean : ∫ ω, D ω ∂P ≠ 0) (hp : ∀ i, ∫ ω, D ω * X i ω ∂P = 0) :
    ZeroVarianceZeroPremium P X := by
  intro w hv
  have hV : MemLp (∑ i, w i • X i) 2 P := memLp_finsetSum' _ fun i _ => (hX i).const_smul (w i)
  have hae := ae_eq_integral_of_variance_eq_zero hV hv
  have hconst : ∀ᵐ ω ∂P, ∑ i, w i * X i ω = ∑ i, w i * ∫ ω, X i ω ∂P := by
    filter_upwards [hae] with ω hω
    rw [integral_portfolio_eq hX w] at hω
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hω
  have h0 := integral_mul_portfolio_eq_zero hX hD hp w
  have h1 : ∫ ω, D ω * ∑ i, w i * X i ω ∂P =
      (∑ i, w i * ∫ ω, X i ω ∂P) * ∫ ω, D ω ∂P := by
    calc ∫ ω, D ω * ∑ i, w i * X i ω ∂P
        = ∫ ω, (∑ i, w i * ∫ ω, X i ω ∂P) * D ω ∂P :=
          integral_congr_ae (by filter_upwards [hconst] with ω hω; rw [hω]; ring)
      _ = _ := integral_const_mul _ _
  rw [h0] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_right hmean

/-- **A discount factor gives a zero-variance zero-premium condition.** -/
theorem IsExcessSDF.zeroVarianceZeroPremium (hX : ∀ i, MemLp (X i) 2 P) (hRf : Rf ≠ 0)
    (hD : IsExcessSDF P X Rf D) : ZeroVarianceZeroPremium P X :=
  zeroVarianceZeroPremium_of_kernel hX hD.memLp (by rw [hD.mean]; exact one_div_ne_zero hRf)
    hD.prices

/-- **A discount factor yields pricing weights in the span of the traded payoffs.** -/
theorem exists_isPricingWeights_of_isExcessSDF (hX : ∀ i, MemLp (X i) 2 P) (hRf : Rf ≠ 0)
    (hD : IsExcessSDF P X Rf D) : ∃ b, IsPricingWeights P X b :=
  (exists_isPricingWeights_iff hX).2 (hD.zeroVarianceZeroPremium hX hRf)

omit [Fintype ι] in
/-- **The covariance pricing equation from a discount factor.** With the factor `G = -Rf • D`,
`E[X i] = Cov(X i, G)` for every asset. The factor `G` need not be a traded payoff; by
`exists_isPricingWeights_of_isExcessSDF` a traded one exists as well. -/
theorem IsExcessSDF.covariance_eq (hX : ∀ i, MemLp (X i) 2 P) (hRf : Rf ≠ 0)
    (hD : IsExcessSDF P X Rf D) (i : ι) :
    ∫ ω, X i ω ∂P = cov[X i, (-Rf) • D; P] := by
  have h1 : ∫ ω, (X i * D) ω ∂P = 0 := by
    have e : (X i * D) = fun ω => D ω * X i ω := funext fun ω => mul_comm _ _
    rw [e]
    exact hD.prices i
  rw [covariance_smul_right, covariance_eq_sub (hX i) hD.memLp, h1, hD.mean]
  calc ∫ ω, X i ω ∂P = (∫ ω, X i ω ∂P) * (Rf * (1 / Rf)) := by
        rw [mul_one_div_cancel hRf, mul_one]
    _ = _ := by ring

omit [Fintype ι] in
/-- **Gross-return pricing equation** `E[D * R i] = 1`, for gross returns `R i = X i + Rf`. -/
theorem IsExcessSDF.integral_mul_gross (hX : ∀ i, MemLp (X i) 2 P) (hRf : Rf ≠ 0)
    {R : ι → Ω → ℝ} (hXR : ∀ i ω, X i ω = R i ω - Rf) (hD : IsExcessSDF P X Rf D) (i : ι) :
    ∫ ω, D ω * R i ω ∂P = 1 := by
  have e : (fun ω => D ω * R i ω) = fun ω => D ω * X i ω + Rf * D ω := by
    funext ω
    rw [hXR i ω]
    ring
  have h1 : Integrable (fun ω => D ω * X i ω) P := hD.memLp.integrable_mul (hX i)
  have h2 : Integrable (fun ω => Rf * D ω) P := (hD.memLp.integrable one_le_two).const_mul Rf
  rw [e, integral_add h1 h2, integral_const_mul, hD.prices i, hD.mean,
    zero_add, mul_one_div_cancel hRf]

omit [Fintype ι] in
/-- **Conversely, the gross-return equations give a discount factor.** If `E[D] = 1 / Rf` and
`E[D * R i] = 1` for the gross returns `R i = X i + Rf`, then `D` prices the excess payoffs at
zero. -/
theorem isExcessSDF_of_gross (hX : ∀ i, MemLp (X i) 2 P) (hRf : Rf ≠ 0)
    {R : ι → Ω → ℝ} (hXR : ∀ i ω, X i ω = R i ω - Rf) (hD : MemLp D 2 P)
    (hmean : ∫ ω, D ω ∂P = 1 / Rf) (hp : ∀ i, ∫ ω, D ω * R i ω ∂P = 1) :
    IsExcessSDF P X Rf D where
  memLp := hD
  mean := hmean
  prices i := by
    have hR : MemLp (R i) 2 P := by
      have e : R i = fun ω => X i ω + Rf := funext fun ω => by rw [hXR i ω]; ring
      rw [e]
      exact (hX i).add (memLp_const Rf)
    have e : (fun ω => D ω * X i ω) = fun ω => D ω * R i ω - Rf * D ω := by
      funext ω
      rw [hXR i ω]
      ring
    have h1 : Integrable (fun ω => D ω * R i ω) P := hD.integrable_mul hR
    have h2 : Integrable (fun ω => Rf * D ω) P := (hD.integrable one_le_two).const_mul Rf
    rw [e, integral_sub h1 h2,
      integral_const_mul, hp i, hmean, mul_one_div_cancel hRf, sub_self]

/-- **Pricing equation for a portfolio including the riskless asset.** A position worth `θ` in the
riskless asset and `w i` in asset `i` pays `θ * Rf + ∑ i, w i * R i` and has discounted
expectation equal to its cost `θ + ∑ i, w i`. -/
theorem IsExcessSDF.integral_mul_portfolio_gross (hX : ∀ i, MemLp (X i) 2 P) (hRf : Rf ≠ 0)
    {R : ι → Ω → ℝ} (hXR : ∀ i ω, X i ω = R i ω - Rf) (hD : IsExcessSDF P X Rf D)
    (θ : ℝ) (w : ι → ℝ) :
    ∫ ω, D ω * (θ * Rf + ∑ i, w i * R i ω) ∂P = θ + ∑ i, w i := by
  have hR : ∀ i, MemLp (R i) 2 P := fun i => by
    have e : R i = fun ω => X i ω + Rf := funext fun ω => by rw [hXR i ω]; ring
    rw [e]
    exact (hX i).add (memLp_const Rf)
  have hpt : ∀ ω, D ω * (θ * Rf + ∑ i, w i * R i ω) =
      θ * (Rf * D ω) + ∑ i, w i * (D ω * R i ω) := fun ω => by
    have : D ω * ∑ i, w i * R i ω = ∑ i, w i * (D ω * R i ω) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [mul_add, this]
    ring
  have hi : ∀ i ∈ Finset.univ, Integrable (fun ω => w i * (D ω * R i ω)) P :=
    fun i _ => (hD.memLp.integrable_mul (hR i)).const_mul (w i)
  rw [show (fun ω => D ω * (θ * Rf + ∑ i, w i * R i ω)) =
      fun ω => θ * (Rf * D ω) + ∑ i, w i * (D ω * R i ω) from funext hpt,
    integral_add (((hD.memLp.integrable one_le_two).const_mul Rf).const_mul θ)
      (integrable_finsetSum _ hi),
    integral_const_mul, integral_const_mul, hD.mean, integral_finsetSum _ hi,
    mul_one_div_cancel hRf, mul_one]
  simp only [integral_const_mul, hD.integral_mul_gross hX hRf hXR, mul_one]

omit [IsProbabilityMeasure P] in
/-- **A strictly positive discount factor excludes arbitrage.** If `D` is almost surely strictly
positive and prices every excess payoff at zero, a portfolio with almost surely nonnegative payoff
has `E[D * payoff] = 0`, hence is almost surely zero. -/
theorem excessArbitrageFree_of_isExcessSDF_pos (hX : ∀ i, MemLp (X i) 2 P)
    (hD : IsExcessSDF P X Rf D) (hpos : ∀ᵐ ω ∂P, 0 < D ω) : ExcessArbitrageFree P X := by
  intro w hw
  have h0 := integral_mul_portfolio_eq_zero hX hD.memLp hD.prices w
  have hnn : 0 ≤ᵐ[P] fun ω => D ω * ∑ i, w i * X i ω := by
    filter_upwards [hw, hpos] with ω h1 h2
    exact mul_nonneg h2.le h1
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_mul_portfolio hX hD.memLp w)).1 h0
  filter_upwards [hz, hpos] with ω h1 h2
  have h1' : D ω * ∑ i, w i * X i ω = 0 := h1
  exact (mul_eq_zero.1 h1').resolve_left h2.ne'

end Kernel

/-! ### The normalised kernel `m = 1 + E[F] - F` -/

/-- The normalised kernel `m = 1 + E[F] - F` of a factor `F`: it has mean one. -/
noncomputable def normalisedKernel (P : Measure Ω) (F : Ω → ℝ) : Ω → ℝ :=
  fun ω => 1 + ∫ a, F a ∂P - F ω

/-- The discount factor `D = m / Rf` built from the normalised kernel `m` of the factor `F`. -/
noncomputable def pricingKernel (P : Measure Ω) (Rf : ℝ) (F : Ω → ℝ) : Ω → ℝ :=
  fun ω => Rf⁻¹ * normalisedKernel P F ω

section Normalised

variable {F Y : Ω → ℝ}

theorem memLp_normalisedKernel (hF : MemLp F 2 P) : MemLp (normalisedKernel P F) 2 P :=
  (memLp_const (1 + ∫ a, F a ∂P)).sub hF

theorem memLp_pricingKernel (Rf : ℝ) (hF : MemLp F 2 P) : MemLp (pricingKernel P Rf F) 2 P :=
  (memLp_normalisedKernel hF).const_mul Rf⁻¹

/-- **`E[m] = 1`.** -/
theorem integral_normalisedKernel (hF : MemLp F 2 P) : ∫ ω, normalisedKernel P F ω ∂P = 1 := by
  unfold normalisedKernel
  rw [integral_sub (integrable_const _) (hF.integrable one_le_two)]
  simp

/-- **`E[m * Y] = E[Y] - Cov(Y, F)`** for every square-integrable `Y`. -/
theorem integral_normalisedKernel_mul (hF : MemLp F 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, normalisedKernel P F ω * Y ω ∂P = ∫ ω, Y ω ∂P - cov[Y, F; P] := by
  have h := covariance_eq_sub hY hF
  have e : (fun ω => normalisedKernel P F ω * Y ω) =
      fun ω => (1 + ∫ a, F a ∂P) * Y ω - F ω * Y ω := by
    funext ω
    unfold normalisedKernel
    ring
  have e2 : ∫ ω, F ω * Y ω ∂P = ∫ ω, Y ω * F ω ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
  have h1 : Integrable (fun ω => (1 + ∫ a, F a ∂P) * Y ω) P :=
    (hY.integrable one_le_two).const_mul _
  have h2 : Integrable (fun ω => F ω * Y ω) P := hF.integrable_mul hY
  rw [e, integral_sub h1 h2, integral_const_mul, e2, h]
  simp only [Pi.mul_apply]
  ring

end Normalised

section PricingKernel

variable {X : ι → Ω → ℝ} {Rf : ℝ} {b : ι → ℝ}

/-- **`E[m * X i] = 0` for a pricing factor.** If `F = ∑ j, b j • X j` satisfies
`E[X i] = Cov(X i, F)`, the normalised kernel `m = 1 + E[F] - F` prices every excess payoff at
zero. -/
theorem integral_normalisedKernel_mul_eq_zero (hX : ∀ i, MemLp (X i) 2 P)
    (hb : IsPricingWeights P X b) (i : ι) :
    ∫ ω, normalisedKernel P (∑ j, b j • X j) ω * X i ω ∂P = 0 := by
  have hF : MemLp (∑ j, b j • X j) 2 P := memLp_finsetSum' _ fun j _ => (hX j).const_smul (b j)
  rw [integral_normalisedKernel_mul hF (hX i), ← hb i, sub_self]

/-- **A pricing factor gives a signed discount factor.** For pricing weights `b`, the kernel
`D = (1 + E[F] - F) / Rf` with `F = ∑ j, b j • X j` satisfies `E[D] = 1 / Rf` and
`E[D * X i] = 0`. This algebraic implication does not require `Rf ≠ 0`; at `Rf = 0` the
kernel is zero by Lean's convention for division. The economic interpretation requires `Rf ≠ 0`. -/
theorem isExcessSDF_pricingKernel (hX : ∀ i, MemLp (X i) 2 P)
    (hb : IsPricingWeights P X b) : IsExcessSDF P X Rf (pricingKernel P Rf (∑ j, b j • X j)) := by
  have hF : MemLp (∑ j, b j • X j) 2 P := memLp_finsetSum' _ fun j _ => (hX j).const_smul (b j)
  refine ⟨memLp_pricingKernel Rf hF, ?_, fun i => ?_⟩
  · unfold pricingKernel
    rw [integral_const_mul, integral_normalisedKernel hF, mul_one, one_div]
  · have e : (fun ω => pricingKernel P Rf (∑ j, b j • X j) ω * X i ω) =
        fun ω => Rf⁻¹ * (normalisedKernel P (∑ j, b j • X j) ω * X i ω) := by
      funext ω
      simp only [pricingKernel, mul_assoc]
    rw [e, integral_const_mul, integral_normalisedKernel_mul_eq_zero hX hb i, mul_zero]

/-- **Equivalence of the pricing factor and the signed discount factor.** A square-integrable
signed discount factor exists if and only if a pricing factor exists among the traded payoffs. The
statement lives on an arbitrary probability space and needs no market structure and no
positivity. -/
theorem exists_isExcessSDF_iff (hX : ∀ i, MemLp (X i) 2 P) (hRf : Rf ≠ 0) :
    (∃ D, IsExcessSDF P X Rf D) ↔ ∃ b, IsPricingWeights P X b :=
  ⟨fun ⟨_, hD⟩ => exists_isPricingWeights_of_isExcessSDF hX hRf hD,
    fun ⟨_, hb⟩ => ⟨_, isExcessSDF_pricingKernel (Rf := Rf) hX hb⟩⟩

/-- **The three conditions coincide.** A signed discount factor exists if and only if every
zero-variance portfolio of excess payoffs has zero expected payoff. -/
theorem exists_isExcessSDF_iff_zeroVarianceZeroPremium (hX : ∀ i, MemLp (X i) 2 P)
    (hRf : Rf ≠ 0) : (∃ D, IsExcessSDF P X Rf D) ↔ ZeroVarianceZeroPremium P X :=
  (exists_isExcessSDF_iff hX hRf).trans (exists_isPricingWeights_iff hX)

/-- **The traded kernel is almost surely unique**, because the pricing factor is
(`pricingFactor_ae_eq`), although the weights are not. -/
theorem pricingKernel_ae_eq (hX : ∀ i, MemLp (X i) 2 P) {b b' : ι → ℝ}
    (hb : IsPricingWeights P X b) (hb' : IsPricingWeights P X b') :
    pricingKernel P Rf (∑ j, b j • X j) =ᵐ[P] pricingKernel P Rf (∑ j, b' j • X j) := by
  have h := pricingFactor_ae_eq hX hb hb'
  have hint : ∫ a, (∑ j, b j • X j) a ∂P = ∫ a, (∑ j, b' j • X j) a ∂P := integral_congr_ae h
  filter_upwards [h] with ω hω
  simp only [pricingKernel, normalisedKernel, hint, hω]

/-- **Zero premia.** If all expected excess payoffs vanish, the traded kernel is the constant
`1 / Rf` almost surely: the riskless discount factor. No proportionality to a nonzero factor
holds in this degenerate case. -/
theorem pricingKernel_ae_eq_const_of_premia_zero (hX : ∀ i, MemLp (X i) 2 P)
    (hμ : ∀ i, ∫ ω, X i ω ∂P = 0) (hb : IsPricingWeights P X b) :
    pricingKernel P Rf (∑ j, b j • X j) =ᵐ[P] fun _ => Rf⁻¹ := by
  have h := pricingFactor_ae_eq_zero_of_premia_zero hX hμ hb
  have hint : ∫ a, (∑ j, b j • X j) a ∂P = 0 := by
    rw [integral_congr_ae h]
    simp
  filter_upwards [h] with ω hω
  have h0 : (∑ j, b j • X j) ω = 0 := hω
  unfold pricingKernel normalisedKernel
  rw [hint, h0]
  ring

/-! ### Least variance: the Hansen–Jagannathan kernel -/

/-- The difference of two signed discount factors has zero mean and prices every excess
payoff at zero. -/
theorem IsExcessSDF.sub_moments (hX : ∀ i, MemLp (X i) 2 P)
    {D K : Ω → ℝ} (hD : IsExcessSDF P X Rf D) (hK : IsExcessSDF P X Rf K) :
    MemLp (D - K) 2 P ∧ (∫ ω, (D - K) ω ∂P) = 0 ∧
      ∀ i, ∫ ω, (D - K) ω * X i ω ∂P = 0 := by
  have hE : MemLp (D - K) 2 P := hD.memLp.sub hK.memLp
  have hDi : Integrable D P := hD.memLp.integrable one_le_two
  have hKi : Integrable K P := hK.memLp.integrable one_le_two
  have hEmean : ∫ ω, (D - K) ω ∂P = 0 := by
    change ∫ ω, (D ω - K ω) ∂P = 0
    rw [integral_sub hDi hKi, hD.mean, hK.mean, sub_self]
  have hEp : ∀ i, ∫ ω, (D - K) ω * X i ω ∂P = 0 := fun i => by
    have e : (fun ω => (D - K) ω * X i ω) = fun ω => D ω * X i ω - K ω * X i ω := by
      funext ω
      simp only [Pi.sub_apply]
      ring
    have h1 : Integrable (fun ω => D ω * X i ω) P := hD.memLp.integrable_mul (hX i)
    have h2 : Integrable (fun ω => K ω * X i ω) P := hK.memLp.integrable_mul (hX i)
    rw [e, integral_sub h1 h2,
      hD.prices i, hK.prices i, sub_self]
  exact ⟨hE, hEmean, hEp⟩

/-- **Pythagoras for discount factors.** Every square-integrable signed discount factor `D`
differs from the traded kernel `K = pricingKernel` by a kernel `D - K` that is uncorrelated with it,
so `Var D = Var K + Var (D - K)`. In particular `K` has the least variance among all signed
discount factors. -/
theorem IsExcessSDF.variance_eq_add (hX : ∀ i, MemLp (X i) 2 P)
    (hb : IsPricingWeights P X b) {D : Ω → ℝ} (hD : IsExcessSDF P X Rf D) :
    Var[D; P] = Var[pricingKernel P Rf (∑ j, b j • X j); P] +
      Var[D - pricingKernel P Rf (∑ j, b j • X j); P] := by
  have hK := isExcessSDF_pricingKernel (Rf := Rf) hX hb
  set K := pricingKernel P Rf (∑ j, b j • X j) with hKdef
  obtain ⟨hE, hEmean, hEp⟩ := hD.sub_moments hX hK
  have hF_apply : ∀ ω, (∑ j, b j • X j) ω = ∑ j, b j * X j ω := fun ω => by
    simp [Finset.sum_apply]
  have h3 := integral_mul_portfolio_eq_zero hX hE hEp b
  have hEint : Integrable (D - K) P := hE.integrable one_le_two
  have e : (fun ω => K ω * (D - K) ω) = fun ω =>
      (Rf⁻¹ * (1 + ∫ a, (∑ j, b j • X j) a ∂P)) * (D - K) ω -
        Rf⁻¹ * ((D - K) ω * ∑ i, b i * X i ω) := by
    funext ω
    simp only [hKdef, pricingKernel, normalisedKernel, hF_apply]
    ring
  have hEK : ∫ ω, K ω * (D - K) ω ∂P = 0 := by
    rw [e, integral_sub (hEint.const_mul _)
      ((integrable_mul_portfolio hX hE b).const_mul Rf⁻¹), integral_const_mul,
      integral_const_mul, h3, hEmean]
    ring
  have hcov : cov[K, D - K; P] = 0 := by
    rw [covariance_eq_sub hK.memLp hE]
    simp only [Pi.mul_apply]
    rw [hEK, hEmean, mul_zero, sub_zero]
  have hsum : K + (D - K) = D := by
    funext ω
    simp
  calc Var[D; P] = Var[K + (D - K); P] := by rw [hsum]
    _ = Var[K; P] + 2 * cov[K, D - K; P] + Var[D - K; P] := variance_add hK.memLp hE
    _ = _ := by rw [hcov]; ring

/-- **The least-variance signed discount factor is the traded kernel.** A signed discount factor
with no larger variance than the traded kernel `K = pricingKernel` equals `K` almost surely. -/
theorem IsExcessSDF.ae_eq_pricingKernel_of_variance_le (hX : ∀ i, MemLp (X i) 2 P)
    (hb : IsPricingWeights P X b) {D : Ω → ℝ} (hD : IsExcessSDF P X Rf D)
    (hle : Var[D; P] ≤ Var[pricingKernel P Rf (∑ j, b j • X j); P]) :
    D =ᵐ[P] pricingKernel P Rf (∑ j, b j • X j) := by
  have hadd := hD.variance_eq_add hX hb
  have hK := isExcessSDF_pricingKernel (Rf := Rf) hX hb
  set K := pricingKernel P Rf (∑ j, b j • X j) with hKdef
  have hE : MemLp (D - K) 2 P := hD.memLp.sub hK.memLp
  have hv0 : Var[D - K; P] = 0 :=
    le_antisymm (by linarith) (variance_nonneg _ _)
  have hae := ae_eq_integral_of_variance_eq_zero hE hv0
  have hEmean : ∫ ω, (D - K) ω ∂P = 0 := by
    change ∫ ω, (D ω - K ω) ∂P = 0
    rw [integral_sub (hD.memLp.integrable one_le_two) (hK.memLp.integrable one_le_two),
      hD.mean, hK.mean, sub_self]
  filter_upwards [hae] with ω hω
  rw [hEmean] at hω
  have : D ω - K ω = 0 := hω
  linarith

end PricingKernel

end MathFinLib
