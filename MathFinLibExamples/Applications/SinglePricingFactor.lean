/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib

/-!
# One pricing factor that is not the market return

Two payoffs `X₁ = 1/4 + Z₁` and `X₂ = 1/2 + Z₂`, with `Z₁, Z₂` symmetric signs, are realised on
the four equally likely points of `Bool × Bool`, so that `Z₁` and `Z₂` are uncorrelated. Any
nonzero portfolio takes a negative value with positive probability, so there is no arbitrage.
The general theorem `exists_pricingFactor` then gives one factor `G` with
`E[Xᵢ] = Cov(Xᵢ, G)`, and here `G = X₁/4 + X₂/2`. The equally weighted market portfolio is not
proportional to `G`: the security market line fails for it, although a single pricing factor
exists. The pricing factor exists under no arbitrage; the CAPM adds the identification with
the market return.

Adding a third, linearly dependent asset leaves a two-factor return model with a singular
covariance matrix; weights cease to be unique but the traded pricing factor remains unique.
Two further examples show the limits of the statement. A single payoff that is `0` or `1`
admits a covariance pricing factor, yet it is an arbitrage: the existence of a factor implies
neither no arbitrage nor positivity. On three equally likely points, payoffs `-2, 4, 11` are
arbitrage-free and have a pricing factor, but the stochastic discount factor
`1 - (G - E G)` built from it is negative in one state.

## Main results

* `SinglePricingFactor.isPricingWeights_iff`: the unique pricing weights are `(1/4, 1/2)`.
* `SinglePricingFactor.exists_pricingFactor`: the general theorem applied to the example.
* `SinglePricingFactor.not_isTangentPortfolioN_market`: the market portfolio does not satisfy the
  CAPM tangency condition.
* `SinglePricingFactor.sml_fails`: the security market line fails for the market portfolio.
* `SinglePricingFactor.Bernoulli.not_excessArbitrageFree`: a pricing factor without no arbitrage.
* `SinglePricingFactor.NegativeSDF.sdf_neg`: no arbitrage and a factor, but a negative kernel.
* `SinglePricingFactor.NegativeSDF.neg_arbitrageFree_of_positive_sdf`: the strictly positive
  SDF `D = (96, 15, 12) / 41` certifies no arbitrage, although the traded kernel is negative.
* `SinglePricingFactor.Bernoulli.sml_and_sdf_without_noArbitrage`: a security market line and a
  signed SDF without no arbitrage.

## References

* [S. A. Ross, *The arbitrage theory of capital asset pricing*][Ross1976]

## Tags

pricing factor, security market line, no arbitrage, stochastic discount factor, worked example,
MSC 91G10, JEL G12
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib Matrix

namespace MathFinLib.Examples.SinglePricingFactor

/-- The uniform probability mass function on a finite nonempty type. -/
noncomputable def unif (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

/-- The expectation under the uniform law on a finite type is the average. -/
theorem integral_uniform {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ a, f a ∂(unif α).toMeasure = (∑ a, f a) / Fintype.card α := by
  rw [PMF.integral_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (unif α a).toReal = (Fintype.card α : ℝ)⁻¹ := by
    simp [unif, ENNReal.toReal_inv]
  rw [h, smul_eq_mul, div_eq_inv_mul]

/-- Every point of a uniform finite space has positive mass. -/
theorem uniform_singleton_ne_zero (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) : (unif α).toMeasure {a} ≠ 0 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  simp [unif]

/-- The sign `±1` of a Boolean. -/
noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The four equally likely points carry the two independent fair signs. -/
abbrev Ω := Bool × Bool

/-- The uniform law on `Bool × Bool`. -/
noncomputable def P : Measure Ω := (unif Ω).toMeasure

instance : IsProbabilityMeasure P := by unfold P; infer_instance

/-- The two excess returns `X₁ = 1/4 + Z₁` and `X₂ = 1/2 + Z₂`. -/
noncomputable def X : Fin 2 → Ω → ℝ := ![fun ω => 1 / 4 + sgn ω.1, fun ω => 1 / 2 + sgn ω.2]

/-- The expected excess returns. -/
noncomputable def μ : Fin 2 → ℝ := ![1 / 4, 1 / 2]

theorem integral_eq (f : Ω → ℝ) :
    ∫ ω, f ω ∂P =
      (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := by
  rw [P, integral_uniform]
  simp [Fintype.sum_prod_type, Fintype.card_prod]
  ring

theorem memLp (i : Fin 2) : MemLp (X i) 2 P := MemLp.of_discrete

theorem mean (i : Fin 2) : ∫ ω, X i ω ∂P = μ i := by
  fin_cases i <;> simp [X, μ, integral_eq, sgn] <;> norm_num

theorem cov_eq (i j : Fin 2) : cov[X i, X j; P] = if i = j then 1 else 0 := by
  rw [covariance_eq_sub (memLp i) (memLp j)]
  fin_cases i <;> fin_cases j <;> simp [X, integral_eq, sgn, Pi.mul_apply] <;> norm_num

/-- The covariance matrix is the identity. -/
theorem sigma : (Matrix.of fun i j => cov[X i, X j; P]) = 1 := by
  ext i j
  simp [cov_eq, Matrix.one_apply]

/-- The pricing weights are unique because the covariance matrix is invertible. -/
theorem isPricingWeights_iff (b : Fin 2 → ℝ) : IsPricingWeights P X b ↔ b = μ := by
  rw [isPricingWeights_iff_mulVec memLp, sigma, Matrix.one_mulVec]
  have : (fun i => ∫ ω, X i ω ∂P) = μ := funext mean
  rw [this]

/-- Every nonzero portfolio of the two payoffs loses with positive probability. -/
theorem excessArbitrageFree : ExcessArbitrageFree P X := by
  intro w hw
  rw [ae_iff_of_countable] at hw ⊢
  have h := fun ω => hw ω (uniform_singleton_ne_zero Ω ω)
  have h1 := h (true, true)
  have h2 := h (true, false)
  have h3 := h (false, true)
  have h4 := h (false, false)
  simp [Fin.sum_univ_two, X, sgn] at h1 h2 h3 h4
  have ha : w 0 = 0 := by linarith
  have hb : w 1 = 0 := by linarith
  intro ω _
  simp [Fin.sum_univ_two, ha, hb]

/-- The general theorem gives a pricing factor, and here its weights are `(1/4, 1/2)`. -/
theorem exists_pricingFactor :
    ∃ b : Fin 2 → ℝ, b = μ ∧ ∀ i, ∫ ω, X i ω ∂P = cov[X i, ∑ j, b j • X j; P] := by
  obtain ⟨b, hb⟩ := MathFinLib.exists_pricingFactor memLp excessArbitrageFree
  exact ⟨b, (isPricingWeights_iff b).1 hb, hb⟩

/-- The pricing factor `G = X₁/4 + X₂/2` prices both assets. -/
theorem prices_with_G (i : Fin 2) :
    ∫ ω, X i ω ∂P = cov[X i, fun ω => X 0 ω / 4 + X 1 ω / 2; P] := by
  obtain ⟨b, hbμ, hb⟩ := exists_pricingFactor
  have hG : (∑ j, b j • X j) = fun ω => X 0 ω / 4 + X 1 ω / 2 := by
    funext ω
    simp [Fin.sum_univ_two, hbμ, μ]
    ring
  rw [← hG]
  exact hb i

/-- The equally weighted market portfolio. -/
noncomputable def w : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem var_market : Var[∑ k, w k • X k; P] = 1 / 2 := by
  rw [← dotProduct_mulVec_covariance_eq_variance w X memLp, sigma, Matrix.one_mulVec]
  simp [dotProduct, Fin.sum_univ_two, w]
  norm_num

/-- The market portfolio is not a tangent portfolio: no multiple of its return prices the assets
(`exists_smul_isPricingWeights_iff_isTangentPortfolioN`). -/
theorem not_isTangentPortfolioN_market :
    ¬ IsTangentPortfolioN (fun i => ∫ ω, X i ω ∂P) (Matrix.of fun i j => cov[X i, X j; P]) w := by
  intro h
  have hvar : Var[∑ k, w k • X k; P] ≠ 0 := by rw [var_market]; norm_num
  obtain ⟨c, hc⟩ := (exists_smul_isPricingWeights_iff_isTangentPortfolioN memLp w hvar).2 h
  have h' := (isPricingWeights_iff _).1 hc
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  simp [w, μ] at h0 h1
  linarith

/-- **The security market line fails for the equally weighted market portfolio**, although a
single pricing factor exists. -/
theorem sml_fails :
    ¬ ∀ i, ∫ ω, X i ω ∂P =
      cov[X i, ∑ k, w k • X k; P] / Var[∑ k, w k • X k; P] * ∫ ω, (∑ k, w k • X k) ω ∂P := by
  intro h
  have hS : IsSML P X w := fun i => by rw [h i]; ring
  have hb : IsPricingWeights P X μ := (isPricingWeights_iff μ).2 rfl
  have hp : ∃ i, ∫ ω, X i ω ∂P ≠ 0 := ⟨0, by rw [mean]; norm_num [μ]⟩
  obtain ⟨c, hc, hae⟩ := (isSML_iff_exists_smul_normalisedKernel memLp hb hp w).1 hS
  change ∀ᵐ ω ∂P, (∑ k, w k • X k) ω = c *
    ((1 + ∫ a, (∑ j, μ j • X j) a ∂P) - normalisedKernel P (∑ j, μ j • X j) ω) at hae
  rw [ae_iff_of_countable] at hae
  have h₁ := hae (true, false) (uniform_singleton_ne_zero Ω (true, false))
  have h₂ := hae (false, true) (uniform_singleton_ne_zero Ω (false, true))
  simp only [normalisedKernel, sub_sub_cancel] at h₁ h₂
  norm_num [Fin.sum_univ_two, Finset.sum_apply, w, μ, X, sgn] at h₁ h₂
  exact hc (by linarith)

namespace Redundant

/-- A third asset duplicates the sum of the two independent-sign excess payoffs. -/
noncomputable def Y : Fin 3 → Ω → ℝ := ![X 0, X 1, X 0 + X 1]

/-- One of many possible weight vectors for the traded pricing factor. -/
noncomputable def b : Fin 3 → ℝ := ![1 / 4, 1 / 2, 0]

theorem y_memLp (i : Fin 3) : MemLp (Y i) 2 P := MemLp.of_discrete

theorem y_mean (i : Fin 3) :
    (∫ ω, Y i ω ∂P) = (![1 / 4, 1 / 2, 3 / 4] : Fin 3 → ℝ) i := by
  fin_cases i <;> norm_num [Y, X, sgn, integral_eq, Pi.add_apply]

theorem y_cov (i j : Fin 3) :
    cov[Y i, Y j; P] = (!![1, 0, 1; 0, 1, 1; 1, 1, 2] : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  rw [covariance_eq_sub (y_memLp i) (y_memLp j)]
  fin_cases i <;> fin_cases j <;> norm_num [Y, X, sgn, integral_eq, Pi.add_apply, Pi.mul_apply]

theorem b_prices : IsPricingWeights P Y b := by
  apply (isPricingWeights_iff_mulVec y_memLp b).2
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, b, y_cov, y_mean]

/-- A nonzero kernel direction demonstrates singularity, and the pricing weights are not
unique even though the traded factor is. -/
theorem nonunique_weights_unique_factor :
    (∃ d : Fin 3 → ℝ, d ≠ 0 ∧ (Matrix.of fun i j => cov[Y i, Y j; P]) *ᵥ d = 0) ∧
      (∃ b', b' ≠ b ∧ IsPricingWeights P Y b') ∧
      ∀ b', IsPricingWeights P Y b' → (∑ j, b' j • Y j) =ᵐ[P] ∑ j, b j • Y j := by
  let d : Fin 3 → ℝ := ![1, 1, -1]
  have hd : d ≠ 0 := by
    intro he
    have := congrFun he 0
    norm_num [d] at this
  have hker : (Matrix.of fun i j => cov[Y i, Y j; P]) *ᵥ d = 0 := by
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, d, y_cov]
  exact ⟨⟨d, hd, hker⟩, exists_ne_isPricingWeights_of_ker y_memLp b_prices hd hker,
    fun _ hb => pricingFactor_ae_eq y_memLp hb b_prices⟩

/-- The fair signs remain two factors of the return model. -/
noncomputable def F : Fin 2 → Ω → ℝ := ![fun ω => sgn ω.1, fun ω => sgn ω.2]

/-- Gross returns, using a riskless gross return of two. -/
noncomputable def R (i : Fin 3) (ω : Ω) : ℝ := 2 + Y i ω

/-- The two-factor loading matrix. -/
noncomputable def loadings : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1, 1]]

/-- The pricing factor for all three assets. -/
noncomputable def G : Ω → ℝ := ∑ j, b j • Y j

theorem factor_model (i : Fin 3) (ω : Ω) :
    R i ω = (![9 / 4, 5 / 2, 11 / 4] : Fin 3 → ℝ) i +
      ∑ k, loadings i k * F k ω := by
  fin_cases i <;> simp [R, Y, X, loadings, F, Fin.sum_univ_two, Pi.add_apply] <;> ring

/-- The positive kernel prices all three assets, so adding a redundant asset creates no
arbitrage. -/
theorem arbitrage_free : ExcessArbitrageFree P Y := by
  have hk := isExcessSDF_pricingKernel (Rf := 2) y_memLp b_prices
  refine (excessArbitrageFree_iff_exists_pos_isExcessSDF (by norm_num : (0 : ℝ) < 2) y_memLp).2
    ⟨_, hk, Filter.Eventually.of_forall fun ω => ?_⟩
  rw [pricingKernel, normalisedKernel, integral_portfolio_eq y_memLp]
  simp only [Fin.sum_univ_three, y_mean]
  rcases ω with ⟨u, v⟩
  cases u <;> cases v <;>
    norm_num [Fin.sum_univ_three, b, Y, X, sgn, y_mean, Finset.sum_apply, Pi.add_apply]

/-- The exact Ross premia are the covariances of the two original factors with one traded
pricing factor; the same premia price the three (linearly dependent) gross returns. -/
theorem ross_and_single_pricing :
    (∀ k, cov[F k, G; P] = (![1 / 4, 1 / 2] : Fin 2 → ℝ) k) ∧
      ∀ i, ∫ ω, R i ω ∂P - 2 =
        ∑ k, loadings i k * (![1 / 4, 1 / 2] : Fin 2 → ℝ) k := by
  have hF (k : Fin 2) : MemLp (F k) 2 P := MemLp.of_discrete
  have hG : MemLp G 2 P := MemLp.of_discrete
  have hcov (k : Fin 2) : cov[F k, G; P] = (![1 / 4, 1 / 2] : Fin 2 → ℝ) k := by
    rw [covariance_eq_sub (hF k) hG]
    fin_cases k <;> norm_num [F, G, b, Y, X, sgn, Fin.sum_univ_three,
      Finset.sum_apply, Pi.add_apply, Pi.mul_apply, integral_eq]
  refine ⟨hcov, fun i => ?_⟩
  have hp (i : Fin 3) : ∫ ω, R i ω ∂P - 2 = cov[R i, G; P] := by
    change (∫ ω, 2 + Y i ω ∂P) - 2 = cov[(fun ω => 2 + Y i ω), G; P]
    rw [integral_add (integrable_const _) ((y_memLp i).integrable one_le_two),
      covariance_const_add_left ((y_memLp i).integrable one_le_two), integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have hp := b_prices i
    change (∫ ω, Y i ω ∂P) = cov[Y i, G; P] at hp
    linarith
  have h := rossPremia_eq_covariance hF
    (fun i => Filter.Eventually.of_forall (factor_model i)) hG hp i
  simpa only [hcov] using h

end Redundant


/-! ### A pricing factor without no arbitrage -/

namespace Bernoulli

/-- One asset paying `1` or `0` with equal probability. -/
noncomputable def bernP : Measure Bool := (unif Bool).toMeasure

instance : IsProbabilityMeasure bernP := by unfold bernP; infer_instance

/-- The single payoff. -/
noncomputable def bernX : Fin 1 → Bool → ℝ := fun _ ω => if ω then 1 else 0

theorem bern_memLp (i : Fin 1) : MemLp (bernX i) 2 bernP := MemLp.of_discrete

theorem bern_var_eq : cov[bernX 0, bernX 0; bernP] = 1 / 4 := by
  rw [covariance_eq_sub (bern_memLp 0) (bern_memLp 0)]
  simp [bernX, bernP, integral_uniform, Pi.mul_apply]
  norm_num

theorem bern_mean_eq : ∫ ω, bernX 0 ω ∂bernP = 1 / 2 := by
  simp [bernX, bernP, integral_uniform]

/-- The zero-variance condition is vacuous here. -/
theorem bern_zeroVarianceZeroPremium : ZeroVarianceZeroPremium bernP bernX := by
  intro w hv
  rw [← dotProduct_mulVec_covariance_eq_variance w bernX bern_memLp] at hv
  simp [dotProduct, Matrix.mulVec, bern_var_eq] at hv
  have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0)]
  simp [h0]

/-- A covariance pricing factor exists. -/
theorem bern_exists_factor : ∃ b, IsPricingWeights bernP bernX b :=
  (exists_isPricingWeights_iff bern_memLp).2 bern_zeroVarianceZeroPremium

/-- Yet the payoff is an arbitrage: a pricing factor alone does not exclude arbitrage. -/
theorem not_excessArbitrageFree : ¬ ExcessArbitrageFree bernP bernX := by
  intro h
  have h1 := h (fun _ => 1) (Filter.Eventually.of_forall fun ω => by
    simp [bernX]
    split_ifs <;> norm_num)
  rw [ae_iff_of_countable] at h1
  have := h1 true (uniform_singleton_ne_zero Bool true)
  simp [bernX] at this

/-- **The security market line and a signed SDF hold, yet there is arbitrage.** The payoff has a
nonzero premium, so by `exists_isSML_iff` a traded reference portfolio with positive variance
satisfies the generalised security market line, and by `exists_isExcessSDF_iff` a signed
square-integrable SDF exists at `Rf = 1`. Neither excludes the arbitrage above. -/
theorem sml_and_sdf_without_noArbitrage :
    (∃ w, 0 < Var[∑ k, w k • bernX k; bernP] ∧ IsSML bernP bernX w) ∧
      (∃ D, IsExcessSDF bernP bernX 1 D) ∧ ¬ ExcessArbitrageFree bernP bernX :=
  ⟨(MathFinLib.exists_isSML_iff bern_memLp ⟨0, by rw [bern_mean_eq]; norm_num⟩).1
      bern_zeroVarianceZeroPremium,
    ((MathFinLib.pricingFactor_equivalence (Rf := 1) bern_memLp one_ne_zero).out 1 3).1
      bern_zeroVarianceZeroPremium,
    not_excessArbitrageFree⟩

/-- Two units of the Bernoulli asset give the kernel (2,0), nonnegative but not positive. -/
theorem bern_kernel :
    IsPricingWeights bernP bernX (fun _ => 2) ∧
      pricingKernel bernP 1 (∑ j : Fin 1, (2 : ℝ) • bernX j) =
        fun ω => if ω then 0 else 2 := by
  constructor
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [bern_mean_eq, Fin.sum_univ_one, covariance_smul_right, bern_var_eq]
    norm_num
  · funext ω
    rw [pricingKernel, normalisedKernel, integral_portfolio_eq bern_memLp]
    simp only [Fin.sum_univ_one, bern_mean_eq]
    cases ω <;> norm_num [bern_mean_eq, bernX]

/-- Nonnegative discounting is not sufficient for absence of arbitrage. -/
theorem bern_nonnegative_sdf_with_arbitrage :
    ∃ D : Bool → ℝ, IsExcessSDF bernP bernX 1 D ∧ (∀ ω, 0 ≤ D ω) ∧
      D true = 0 ∧ ¬ ExcessArbitrageFree bernP bernX := by
  obtain ⟨hb, hk⟩ := bern_kernel
  refine ⟨_, isExcessSDF_pricingKernel bern_memLp hb, ?_, ?_, not_excessArbitrageFree⟩
  · rw [hk]
    intro ω
    cases ω <;> norm_num
  · rw [hk]
    rfl

end Bernoulli

/-! ### A pricing factor without a positive kernel -/

namespace NegativeSDF

/-- Three equally likely states. -/
noncomputable def negP : Measure (Fin 3) := (unif (Fin 3)).toMeasure

instance : IsProbabilityMeasure negP := by unfold negP; infer_instance

/-- The payoff values `-2, 4, 11`. -/
noncomputable def negx : Fin 3 → ℝ := ![-2, 4, 11]

/-- The single asset. -/
noncomputable def negX : Fin 1 → Fin 3 → ℝ := fun _ => negx

theorem neg_memLp (i : Fin 1) : MemLp (negX i) 2 negP := MemLp.of_discrete

theorem neg_mean_eq (i : Fin 1) : ∫ ω, negX i ω ∂negP = 13 / 3 := by
  simp [negX, negx, negP, integral_uniform, Fin.sum_univ_three]
  norm_num

theorem neg_cov_eq (i j : Fin 1) : cov[negX i, negX j; negP] = 254 / 9 := by
  rw [covariance_eq_sub (neg_memLp i) (neg_memLp j)]
  simp [negX, negx, negP, integral_uniform, Fin.sum_univ_three, Pi.mul_apply]
  norm_num

/-- There is no arbitrage. -/
theorem neg_excessArbitrageFree : ExcessArbitrageFree negP negX := by
  intro w hw
  rw [ae_iff_of_countable] at hw ⊢
  have h1 := hw 0 (uniform_singleton_ne_zero (Fin 3) 0)
  have h2 := hw 1 (uniform_singleton_ne_zero (Fin 3) 1)
  simp [negX, negx] at h1 h2
  have ha : w 0 = 0 := by linarith
  intro ω _
  simp [ha]

/-- So a pricing factor exists by `exists_pricingFactor`. -/
theorem neg_exists_factor : ∃ b, IsPricingWeights negP negX b :=
  MathFinLib.exists_pricingFactor neg_memLp neg_excessArbitrageFree

/-- The kernel `1 - (G - E G)` built from any pricing factor is negative in the third state. -/
theorem sdf_neg (b : Fin 1 → ℝ) (hb : IsPricingWeights negP negX b) :
    1 - ((∑ j, b j • negX j) 2 - ∫ ω, (∑ j, b j • negX j) ω ∂negP) < 0 := by
  have h := congrFun ((isPricingWeights_iff_mulVec neg_memLp b).1 hb) 0
  have h' : 254 / 9 * b 0 = 13 / 3 := by
    simpa [Matrix.mulVec, dotProduct, neg_cov_eq, neg_mean_eq] using h
  rw [integral_portfolio_eq neg_memLp,
    show ∑ i, b i * ∫ ω, negX i ω ∂negP = b 0 * (13 / 3) by simp [neg_mean_eq]]
  have h2 : (∑ j, b j • negX j) 2 = b 0 * 11 := by simp [negX, negx]
  rw [h2]
  linarith

/-- The strictly positive discount factor `D = (96, 15, 12) / 41`. -/
noncomputable def negD : Fin 3 → ℝ := ![96 / 41, 15 / 41, 12 / 41]

theorem negD_pos (ω : Fin 3) : 0 < negD ω := by
  fin_cases ω <;> simp [negD]

theorem negD_mean : ∫ ω, negD ω ∂negP = 1 := by
  simp [negD, negP, integral_uniform, Fin.sum_univ_three]
  norm_num

theorem negD_prices (i : Fin 1) : ∫ ω, negD ω * negX i ω ∂negP = 0 := by
  simp [negD, negX, negx, negP, integral_uniform, Fin.sum_univ_three]
  norm_num

/-- `D` is a strictly positive square-integrable stochastic discount factor at `Rf = 1`. -/
theorem negD_isExcessSDF : IsExcessSDF negP negX 1 negD :=
  ⟨MemLp.of_discrete, by rw [negD_mean]; norm_num, negD_prices⟩

/-- **No arbitrage from the positive SDF.** The equivalence
`excessArbitrageFree_iff_exists_pos_isExcessSDF` gives no arbitrage from `negD`, although the
traded kernel of every pricing factor is negative in a state (`sdf_neg`): the strictly positive
SDF is not the one in the traded span. -/
theorem neg_arbitrageFree_of_positive_sdf :
    ExcessArbitrageFree negP negX ∧
      ∀ b, IsPricingWeights negP negX b →
        1 - ((∑ j, b j • negX j) 2 - ∫ ω, (∑ j, b j • negX j) ω ∂negP) < 0 :=
  ⟨(MathFinLib.excessArbitrageFree_iff_exists_pos_isExcessSDF one_pos neg_memLp).2
      ⟨negD, negD_isExcessSDF, Filter.Eventually.of_forall negD_pos⟩,
    fun b hb => sdf_neg b hb⟩

/-- In the three-state market, the positive SDF is an orthogonal extension of the traded
kernel, even though the traded kernel itself is negative in one state. -/
theorem neg_positive_kernel_extension (b : Fin 1 → ℝ)
    (hb : IsPricingWeights negP negX b) :
    ∃ H : Fin 3 → ℝ, MemLp H 2 negP ∧ (∫ ω, H ω ∂negP) = 0 ∧
      (∀ i, ∫ ω, H ω * negX i ω ∂negP = 0) ∧
      ∀ᵐ ω ∂negP, 0 < pricingKernel negP 1 (∑ j, b j • negX j) ω + H ω :=
  (MathFinLib.excessArbitrageFree_iff_exists_pos_kernel_add one_pos neg_memLp hb).1
    neg_excessArbitrageFree

/-- The positive SDF has the variance of the traded kernel plus that of its orthogonal
residual. -/
theorem neg_variance_decomposition (b : Fin 1 → ℝ)
    (hb : IsPricingWeights negP negX b) :
    Var[negD; negP] = Var[pricingKernel negP 1 (∑ j, b j • negX j); negP] +
      Var[negD - pricingKernel negP 1 (∑ j, b j • negX j); negP] :=
  negD_isExcessSDF.variance_eq_add neg_memLp hb

/-- The explicit pricing weights. -/
noncomputable def negB : Fin 1 → ℝ := fun _ => 39 / 254

theorem negB_prices : IsPricingWeights negP negX negB := by
  intro i
  fin_cases i
  rw [neg_mean_eq, Fin.sum_univ_one, covariance_smul_right, neg_cov_eq]
  norm_num [negB]

/-- The traded kernel. -/
noncomputable def negK : Fin 3 → ℝ := pricingKernel negP 1 (∑ j, negB j • negX j)

theorem negK_values : negK = ![501 / 254, 267 / 254, -6 / 254] := by
  funext ω
  rw [negK, pricingKernel, normalisedKernel, integral_portfolio_eq neg_memLp]
  simp only [Fin.sum_univ_one, neg_mean_eq]
  fin_cases ω <;> norm_num [negB, negX, negx, neg_mean_eq]

/-- The orthogonal component of the positive extension. -/
noncomputable def negH : Fin 3 → ℝ := ![549 / 10414 * 7, -(549 / 10414 * 13), 549 / 10414 * 6]

theorem negH_mean : ∫ ω, negH ω ∂negP = 0 := by
  norm_num [negH, negP, integral_uniform, Fin.sum_univ_three]

theorem negH_orthogonal (i : Fin 1) : ∫ ω, negH ω * negX i ω ∂negP = 0 := by
  norm_num [negH, negP, negX, negx, integral_uniform, Fin.sum_univ_three]

theorem negD_decomposition : negD = negK + negH := by
  rw [negK_values]
  funext ω
  fin_cases ω <;> norm_num [negD, negH, Pi.add_apply]

/-- The explicit residual extends the negative traded kernel to a strictly positive SDF,
and the public extension criterion implies absence of arbitrage. -/
theorem neg_explicit_extension :
    negK 2 < 0 ∧ IsExcessSDF negP negX 1 negD ∧ ExcessArbitrageFree negP negX := by
  have hD := (isExcessSDF_iff_exists_orthogonal (Rf := 1) neg_memLp negB_prices).2
    ⟨negH, MemLp.of_discrete, negH_mean, negH_orthogonal, negD_decomposition⟩
  refine ⟨by rw [negK_values]; norm_num, hD, ?_⟩
  refine (excessArbitrageFree_iff_exists_pos_kernel_add one_pos neg_memLp negB_prices).2
    ⟨negH, MemLp.of_discrete, negH_mean, negH_orthogonal,
      Filter.Eventually.of_forall fun ω => ?_⟩
  have h := congrFun negD_decomposition ω
  change negD ω = negK ω + negH ω at h
  change 0 < negK ω + negH ω
  rw [← h]
  exact negD_pos ω

/-- A strictly positive extension produces an equivalent centring measure. -/
theorem neg_centring_measure :
    ∃ Q, OnePeriodVector.IsCentringMeasure negP (excessVector negX) Q := by
  have hp : ∃ D : Fin 3 → ℝ, IsExcessSDF negP negX 1 D ∧ ∀ᵐ ω ∂negP, 0 < D ω :=
    ⟨negD, negD_isExcessSDF, Filter.Eventually.of_forall negD_pos⟩
  exact ((noArbitrage_equivalence (Rf := 1) one_pos neg_memLp
    (fun _ => Measurable.of_discrete)).out 3 2).1 hp

theorem negK_variance : Var[negK; negP] = 169 / 254 := by
  rw [variance_eq_sub (show MemLp negK 2 negP from MemLp.of_discrete), negK_values]
  norm_num [negP, integral_uniform, Fin.sum_univ_three, Pi.pow_apply]

theorem negD_variance : Var[negD; negP] = 1514 / 1681 := by
  rw [variance_eq_sub (show MemLp negD 2 negP from MemLp.of_discrete)]
  norm_num [negD, negP, integral_uniform, Fin.sum_univ_three, Pi.pow_apply]

theorem negH_variance : Var[negH; negP] = 549 ^ 2 / (3 * 41 ^ 2 * 254) := by
  rw [variance_eq_sub (show MemLp negH 2 negP from MemLp.of_discrete)]
  norm_num [negH, negP, integral_uniform, Fin.sum_univ_three, Pi.pow_apply]

/-- Every signed SDF has at least the variance 169/254 of the traded kernel. -/
theorem neg_minimum_variance (D : Fin 3 → ℝ) (hD : IsExcessSDF negP negX 1 D) :
    169 / 254 ≤ Var[D; negP] := by
  have h := hD.variance_eq_add neg_memLp negB_prices
  change Var[D; negP] = Var[negK; negP] + Var[D - negK; negP] at h
  rw [negK_variance] at h
  linarith [variance_nonneg (D - negK) negP]

end NegativeSDF

end MathFinLib.Examples.SinglePricingFactor
