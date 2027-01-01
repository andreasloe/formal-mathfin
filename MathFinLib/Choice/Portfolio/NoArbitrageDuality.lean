/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The finite-dimensional duality behind the arbitrage pricing theorems

The one linear-algebra fact used by the arbitrage pricing theorems is the double-orthogonal
identity `(Uᗮ)ᗮ = U` for a finite family of vectors in a finite-dimensional space: a vector that
is orthogonal to every vector orthogonal to the family is a linear combination of the family.
Mathlib states `Submodule.orthogonal_orthogonal`; this module packages it for vectors `ι → ℝ` and
the dot product, in the neutral form `exists_eq_sum_smul_of_forall_dotProduct_eq_zero`, with no
reference to prices, factors or covariances. Two consumers use the same lemma:

* Ross's exact-factor theorem (`Choice.Portfolio.ArbitragePricingTheory`) through
  `exists_coeffs_of_exactFactorNoArbitrage`, with the price vector and the loading columns as the
  family;
* the single-pricing-factor theorem (`Choice.Portfolio.PricingFactor`) through
  `exists_mulVec_eq_of_forall_mulVec_eq_zero`, with the columns of the covariance matrix as the
  family and no price vector at all.

## Main definitions

* `ExactFactorNoArbitrage`: the exact-factor no-arbitrage condition.

## Main results

* `exists_eq_sum_smul_of_forall_dotProduct_eq_zero`: a vector orthogonal to the orthogonal
  complement of finitely many vectors is a combination of them.
* `exists_mulVec_eq_of_forall_mulVec_eq_zero`: for a symmetric matrix `A`, `a` lies in the range
  of `A` as soon as `w ⬝ᵥ a = 0` for every `w` in the kernel of `A`.
* `exists_coeffs_of_exactFactorNoArbitrage`: under the exact-factor condition,
  `a i = p i * lam₀ + ∑ k ∈ t, lam k * β i k` on `s`.

## References

* [S. A. Ross, *The arbitrage theory of capital asset pricing*][Ross1976], introduction (the
  exact relation, eqs. (2)-(5), footnote 4)

## Tags

arbitrage pricing theory, APT, no arbitrage, duality, orthogonal complement, MSC 91G15,
MSC 15A03, JEL G12
-/

@[expose] public section

namespace MathFinLib

open Matrix

/-- **Double orthogonal complement for finitely many vectors.** If every `w` orthogonal (for the
dot product) to all the vectors `v b` is also orthogonal to `a`, then `a` is a linear combination
of the `v b`. This is `(Uᗮ)ᗮ = U` for the span `U` of the family in Euclidean space. -/
theorem exists_eq_sum_smul_of_forall_dotProduct_eq_zero {ι β : Type*} [Fintype ι] [Fintype β]
    (v : β → ι → ℝ) (a : ι → ℝ) (h : ∀ w : ι → ℝ, (∀ b, w ⬝ᵥ v b = 0) → w ⬝ᵥ a = 0) :
    ∃ c : β → ℝ, a = ∑ b, c b • v b := by
  classical
  set U : Submodule ℝ (EuclideanSpace ℝ ι) :=
    Submodule.span ℝ (Set.range fun b => WithLp.toLp 2 (v b)) with hU
  have hdot : ∀ (w : EuclideanSpace ℝ ι) (g : ι → ℝ),
      inner ℝ w (WithLp.toLp 2 g) = w.ofLp ⬝ᵥ g := fun w g => by
    simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
  have hdot' : ∀ (w : EuclideanSpace ℝ ι) (g : ι → ℝ),
      inner ℝ (WithLp.toLp 2 g) w = w.ofLp ⬝ᵥ g := fun w g => by
    rw [real_inner_comm, hdot]
  have key : WithLp.toLp 2 a ∈ U := by
    rw [← Submodule.orthogonal_orthogonal U, Submodule.mem_orthogonal]
    intro w hw
    rw [Submodule.mem_orthogonal] at hw
    rw [hdot]
    refine h w.ofLp fun b => ?_
    rw [← hdot']
    exact hw _ (Submodule.subset_span (Set.mem_range_self b))
  rw [Submodule.mem_span_range_iff_exists_fun ℝ] at key
  obtain ⟨c, hc⟩ := key
  refine ⟨c, funext fun i => ?_⟩
  have hi := congrArg (fun x : EuclideanSpace ℝ ι => x.ofLp i) hc
  simpa [Finset.sum_apply] using hi.symm

/-- **The range of a symmetric matrix is the orthogonal complement of its kernel.** For a symmetric
matrix `A`, a vector `a` with `w ⬝ᵥ a = 0` for every `w` in the kernel of `A` is of the form
`A *ᵥ b`. -/
theorem exists_mulVec_eq_of_forall_mulVec_eq_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (a : ι → ℝ) (h : ∀ w : ι → ℝ, A *ᵥ w = 0 → w ⬝ᵥ a = 0) :
    ∃ b : ι → ℝ, A *ᵥ b = a := by
  classical
  obtain ⟨c, hc⟩ := exists_eq_sum_smul_of_forall_dotProduct_eq_zero
    (fun j i => A i j) a fun w hw => by
      refine h w (funext fun j => ?_)
      have h1 : (A *ᵥ w) j = w ⬝ᵥ fun i => A i j := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, hA.apply k j]
      rw [h1]
      exact hw j
  refine ⟨c, funext fun i => ?_⟩
  have hi := congrFun hc i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
  rw [hi]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The **exact-factor no-arbitrage condition** on assets `i ∈ s` with prices `p`, payoffs `a`
and factor loadings `β` over factors `k ∈ t`: every portfolio `w` that costs nothing
(`∑ i ∈ s, w i * p i = 0`) and carries no factor exposure (`∑ i ∈ s, w i * β i k = 0` for every
`k ∈ t`) has zero constant payoff part (`∑ i ∈ s, w i * a i = 0`). At unit prices
`p = fun _ => 1`
this is the condition of Ross's arbitrage pricing theory: a portfolio orthogonal to the price
vector and to every loading column is orthogonal to the payoffs. -/
def ExactFactorNoArbitrage {ι κ : Type*} (s : Finset ι) (t : Finset κ) (p a : ι → ℝ)
    (β : ι → κ → ℝ) : Prop :=
  ∀ w : ι → ℝ, (∑ i ∈ s, w i * p i = 0) → (∀ k ∈ t, ∑ i ∈ s, w i * β i k = 0) →
    ∑ i ∈ s, w i * a i = 0

/-- The payoffs of the exact-factor model lie in the span of the price vector and the loading
columns: the finite-dimensional duality step of the arbitrage pricing theory. The hypothesis is
`ExactFactorNoArbitrage`: a portfolio orthogonal (in the pairing `∑ w i * f i` over `s`) to the
price vector and to every loading column is orthogonal to the payoffs, so the payoffs lie in the
span itself (`exists_eq_sum_smul_of_forall_dotProduct_eq_zero`). -/
theorem exists_coeffs_of_exactFactorNoArbitrage {ι κ : Type*}
    {s : Finset ι} {t : Finset κ} {p a : ι → ℝ} {β : ι → κ → ℝ}
    (h : ExactFactorNoArbitrage s t p a β) :
    ∃ lam₀ : ℝ, ∃ lam : κ → ℝ, ∀ i ∈ s, a i = p i * lam₀ + ∑ k ∈ t, lam k * β i k := by
  classical
  obtain ⟨c, hc⟩ := exists_eq_sum_smul_of_forall_dotProduct_eq_zero
    (fun b : Option ↥t => Option.elim b (fun i : ↥s => p ↑i) fun (k : ↥t) (i : ↥s) => β ↑i ↑k)
    (fun i : ↥s => a ↑i) fun w hw => by
      -- extend `w` by zero outside `s`
      obtain ⟨w', hw'⟩ : ∃ w' : ι → ℝ, ∀ i : ↥s, w' ↑i = w i :=
        ⟨fun j => if hj : j ∈ s then w ⟨j, hj⟩ else 0, fun i => by simp [i.2]⟩
      have hcost : ∑ i ∈ s, w' i * p i = 0 := by
        rw [← Finset.sum_coe_sort s]
        simpa [hw', dotProduct] using hw none
      have hexpo : ∀ k ∈ t, ∑ i ∈ s, w' i * β i k = 0 := fun k hk => by
        rw [← Finset.sum_coe_sort s]
        simpa [hw', dotProduct] using hw (some ⟨k, hk⟩)
      have hna := h w' hcost hexpo
      rw [← Finset.sum_coe_sort s] at hna
      simpa [hw', dotProduct] using hna
  refine ⟨c none, fun k => if hk : k ∈ t then c (some ⟨k, hk⟩) else 0, fun i hi => ?_⟩
  have hsum : ∑ k ∈ t, (if hk : k ∈ t then c (some ⟨k, hk⟩) else 0) * β i k
      = ∑ k ∈ t.attach, c (some k) * β i k := by
    rw [← Finset.sum_coe_sort t, Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun k _ => by simp [k.2]
  rw [hsum]
  have h1 := congrFun hc ⟨i, hi⟩
  simp [Fintype.sum_option] at h1
  linear_combination h1

end MathFinLib
