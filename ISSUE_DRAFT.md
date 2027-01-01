# A single pricing factor from no-arbitrage

> Draft for discussion. No issue or pull request has been opened.

## Motivation

The exact-factor APT of Ross (1976) is already formalized in
[`ArbitragePricingTheory.lean`](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Choice/Portfolio/ArbitragePricingTheory.lean)
(see [#71](https://github.com/formal-applied-math/mathfinlib/issues/71)).
Starting from an exact model with $K$ factors, it derives an affine
pricing relation in the given factor loadings.

Would it be worthwhile to add the following more general result? If
prices are arbitrage-free, a single, endogenously determined pricing
factor suffices. In a finite asset market, that factor can be chosen as
the excess payoff of a traded portfolio. We need not assume any factor
structure for returns, nor any investor preferences or equilibrium
conditions.

## Proposed theorem

Consider a frictionless one-period market with finitely many risky
assets, a traded riskless asset with gross return $R_f>0$, and
unrestricted long and short positions. Let $P$ be the physical
probability measure and $R_i$ the gross return of asset $i$. Assume
$R_i\in L^2(P)$ for every $i$ and absence of arbitrage.

Write $X_i=R_i-R_f$, $\mu_i=E_P[X_i]$, and
$\Sigma_{ij}=\operatorname{Cov}_P(X_i,X_j)$.

**Theorem.** There exists a vector $b$ of portfolio weights such that,
with

$$
F=\sum_j b_j X_j,
$$

we have, simultaneously for every asset $i$,

$$
E_P[R_i]-R_f=\operatorname{Cov}_P(R_i,F).
$$

Neither nonsingularity of $\Sigma$ nor completeness of the market is
required.

If at least one asset has a nonzero expected excess return, then such
an $F$ has positive variance. Defining

$$
\beta_i=\frac{\operatorname{Cov}_P(R_i,F)}
{\operatorname{Var}_P(F)},
\qquad
\lambda=\operatorname{Var}_P(F),
$$

we obtain the single-factor pricing relation

$$
E_P[R_i]=R_f+\lambda\beta_i.
$$

In fact $E_P[F]=\operatorname{Var}_P(F)$ under this normalization, so
$\lambda=E_P[F]$ as well.

## Proof

A portfolio of excess payoffs $\sum_i w_i X_i$ has zero initial
investment: the risky positions are financed by an offsetting
position in the riskless asset.

Take any $w\in\ker\Sigma$. Then

$$
\operatorname{Var}_P\left(\sum_i w_i X_i\right)
=w^\top\Sigma w=0.
$$

This portfolio's terminal payoff is therefore constant $P$-almost
surely, equal to $w^\top\mu$. A nonzero constant payoff at zero cost
would give an arbitrage (reversing the position if necessary).
Consequently $w^\top\mu=0$.

Thus $\mu\in(\ker\Sigma)^\perp$. As $\Sigma$ is symmetric,
finite-dimensional linear algebra gives

$$
(\ker\Sigma)^\perp=\operatorname{im}\Sigma.
$$

Hence there exists $b$ such that $\Sigma b=\mu$. For
$F=\sum_j b_j X_j$,

$$
\operatorname{Cov}_P(R_i,F)
=(\Sigma b)_i=\mu_i=E_P[R_i]-R_f.
$$

Moreover, $E_P[F]=b^\top\mu=b^\top\Sigma b=\operatorname{Var}_P(F)$.
If some $\mu_i\ne0$, the covariance identity (or Cauchy–Schwarz)
implies $\operatorname{Var}_P(F)>0$. If all risk premia vanish,
$F=0$ already suffices. $\square$

## Formalized results and their relation to SDFs, the FTAP and the CAPM

The branch `feat/apt-single-pricing-factor` of the fork already contains (module-level builds
only; the full build of the final commit is still pending):

- `PricingFactor.lean`: existence, a.s. uniqueness of the factor, non-uniqueness of the weights
  for singular $\Sigma$, zero premia, and the link to Ross's exact factor model.
- `PricingFactorSDF.lean` and `PricingFactorEquivalence.lean`: with $m=1+E[G]-G$ and
  $D=m/R_f$ one has $E[D]=1/R_f$ and $E[DR_i]=1$, and conversely a square-integrable signed SDF
  gives $G=-R_fD$.

**First equivalence** (arbitrary probability space, finitely many square-integrable excess
payoffs). The following are equivalent: (B) every traded excess payoff with variance zero has mean
zero; (C) a covariance pricing factor exists; (D) a square-integrable signed SDF with the above
normalisation exists; (E) if some premium is nonzero, a traded reference portfolio $Z$ with
$\operatorname{Var}Z>0$ satisfies the generalised security market line
$E[X_i]=\operatorname{Cov}(X_i,Z)E[Z]/\operatorname{Var}Z$. Then $Z$ is a nonzero multiple of
the unique factor, i.e. a combination of the price portfolio $m$ and the riskless asset; scaling
$Z$ or mixing it with the riskless asset does not change the line. If all premia vanish the line
holds for every $Z$ and nothing is identified.

**Second equivalence.** Absence of arbitrage in the library's FTAP sense is equivalent to an
equivalent centring measure and to a strictly positive square-integrable SDF, and all
square-integrable SDFs are $D=K+H$ with $K$ the unique SDF in the traded span and $H$ orthogonal
to $1$ and the $X_i$. In the chain A (no arbitrage) $\Rightarrow$ B $\Leftrightarrow$ C
$\Leftrightarrow$ D the converse of A fails: two compiled counterexamples
(`MathFinLibExamples/Applications/SinglePricingFactor.lean`) show that a pricing factor does not
imply no arbitrage, and that the traded kernel $K$ of an arbitrage-free market can be negative.

**CAPM.** The existence of a linear beta relation is not specific to the CAPM. The CAPM's
additional content is that, in equilibrium among mean-variance investors, the market portfolio is
a suitable reference portfolio (`CAPMEquilibrium.lean`). Roll (1977) proves that a beta relation
against a portfolio is equivalent to its mean-variance efficiency and discusses the consequences
for testing; the existence theorem here is not attributed to him ([Roll1977] in
`docs/references.bib`).

Not yet done: the worked example's explicit positive SDF, integration entries (benchmark,
blueprint, AxiomAudit, coverage, ledger) and the verification of the final commit.

## Existing Lean infrastructure

- [`ArbitragePricingTheory.lean`](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Choice/Portfolio/ArbitragePricingTheory.lean):
  `exists_premia_of_exactFactorNoArbitrage` uses the closely related
  double-orthogonal finite-dimensional argument.
- [`CovariancePSD.lean`](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Choice/Portfolio/CovariancePSD.lean):
  `dotProduct_mulVec_covariance_eq_variance` and
  `mulVec_covariance_eq_covariance` already provide both covariance
  identities used above.
- [`MarketSDF.lean`](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Choice/Portfolio/MarketSDF.lean):
  `Market.IsPricingMeasure.price_eq_expectation_add_cov` provides the
  related pricing-kernel representation when the SDF and payoff are
  square-integrable.
- [`MarketSharpeFrontier.lean`](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Choice/Portfolio/MarketSharpeFrontier.lean):
  `Market.exists_hansenJagannathanFrontier` already proves, internally,
  the proportionality between the asset risk premia and covariance
  with a portfolio. It is currently stated for a finite state space,
  starting from a feasible signed pricing kernel and a nonzero risk
  premium. The new statement would isolate the pricing relation and
  extend it to finitely many square-integrable assets on an arbitrary
  probability space, including the zero-premium case.

The direct argument above only requires the absence of a nonzero
constant payoff at zero cost, which is implied by no-arbitrage. In the
library's market vocabulary, this implication can also be certified
by an equivalent pricing measure with a deterministic numéraire and
deterministic nonzero initial asset prices. The returns then have
risk-neutral mean $R_f$ (and integrability under the pricing measure).
There is no need to additionally assume a square-integrable
Radon–Nikodym derivative, a positive definite covariance matrix, or a
tangent-portfolio first-order condition.

## Scope of the proposed formalization

- State the portfolio-factor result using the existing market,
  portfolio and covariance vocabulary; reuse or generalize existing
  results rather than create a separate theory.
- Derive the beta pricing relation for nonzero factor variance.
- Treat the finite-asset, general-probability-space case as the target;
  first verify whether the existing finite-state proof can be
  generalized or whether the short covariance-range argument is the
  cleaner route.
- Keep Ross's exact-factor theorem. The new theorem concerns the
  number of factors needed for **pricing**, not the number of
  factors needed to describe the joint stochastic behavior of returns.
  It does not establish a one-factor return-generating model or
  identify the factor with the market portfolio.
- No claim is made here about the asymptotic APT for infinitely many
  assets, or about empirical identification of a pricing factor.

If this fits the library, the next step would be to agree on the
precise Lean statement and its placement (including whether a new
blueprint frontier entry is appropriate), before implementing it.

Blueprint: thm:apt-pricing

Related blueprint node: `thm:market-hansen-jagannathan-frontier`.

Reference: R. Roll (1977), *A critique of the asset pricing theory's tests Part I*, J. Financial
Economics 4(2), 129–176, doi:10.1016/0304-405X(77)90009-5.
