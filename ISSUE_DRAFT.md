# A single pricing factor, the security market line and no-arbitrage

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

## Two pricing equivalences

Suppose we want to express the initial price of a traded terminal payoff $Y$
as an expectation taken under the physical probability measure $P$:

$$
p(Y)=E_P[DY].
$$

The random variable $D$ is a stochastic discount factor (SDF). A unit terminal
riskless payoff costs $1/R_f$; a traded excess payoff $X_i=R_i-R_f$ costs zero.
An SDF must therefore satisfy

$$
E_P[D]=1/R_f,\qquad E_P[DX_i]=0 \quad (i=1,\ldots,n).
$$

Equivalently, $E_P[DR_i]=1$ for each unit-cost risky position, and the formula
prices their portfolios together with the riskless asset. We require $D$ to be
square integrable but initially make no assumption on its sign.

### First equivalence: signed pricing and the security market line

On an arbitrary probability space with finitely many square-integrable excess
payoffs and $R_f\ne0$, the following statements are equivalent:

1. Every traded excess payoff of variance zero has expected value zero.
2. There exists a traded covariance pricing factor $G=\sum_j b_jX_j$
   such that $E_P[X_i]=\operatorname{Cov}_P(X_i,G)$ for every $i$.
3. There exists a square-integrable signed SDF $D$ satisfying the pricing
   equations above.

If at least one risk premium is nonzero, these are also equivalent to:

4. There exists a traded reference excess payoff $Z$ of positive variance
   for which the security market line holds for every asset:

   $$
   E_P[X_i]=\frac{\operatorname{Cov}_P(X_i,Z)}
   {\operatorname{Var}_P(Z)}E_P[Z].
   $$

The first three statements are formalized in `pricingFactor_equivalence`;
the fourth is connected by `exists_isSML_iff`. The pricing factor $G$
coincides with $F$ in the preceding existence proof. Its associated traded
SDF is $K=m/R_f$, where $m=1+E_P[G]-G$ is the normalized traded pricing kernel.
Conversely, an arbitrary signed SDF yields the covariance identity with
factor $-R_fD$. This factor need not itself be traded; a traded one exists
by the zero-variance zero-premium characterization.

Given pricing weights and at least one nonzero premium, the line holds for
a traded excess payoff $Z$ exactly when $Z=cG$ almost surely for some
$c\ne0$. Equivalently,

$$
Z=c(1+E_P[G]-m).
$$

Thus the reference excess payoff is a combination of the price portfolio
$m$ and the riskless unit payoff. The reference gross return, when invested
at unit initial cost, is $R_f+Z$, not $m$. Nonzero scaling of the excess
payoff leaves the security market line unchanged. If all risk premia vanish,
the algebraic line holds for every traded excess payoff; the usual beta
interpretation still requires positive variance, which need not exist.

### Second equivalence: no arbitrage and the FTAP

Suppose additionally the excess payoffs are measurable and $R_f>0$.
The following statements are equivalent (`noArbitrage_equivalence`):

1. There is no arbitrage in the traded excess payoffs.
2. There exists an equivalent centring measure $Q\sim P$ with
   $E_Q[X_i]=0$ for every $i$.
3. There exists a square-integrable SDF $D$ with $D>0$ $P$-almost surely.

The proof uses the library's one-period vector FTAP. A positive SDF defines
a centring measure by $\mathrm dQ/\mathrm dP=R_fD$. In the other direction
the FTAP supplies a bounded positive density, so a square-integrable SDF
can be chosen by dividing that density by $R_f$.

For given pricing weights, all square-integrable signed SDFs have the form
$D=K+H$, with $E_P[H]=0$ and $E_P[HX_i]=0$ for every $i$. The traded kernel
$K$ is almost surely unique and minimizes variance, since
$\operatorname{Var}_P(D)=\operatorname{Var}_P(K)+\operatorname{Var}_P(H)$.
Absence of arbitrage is equivalent to the existence of such an $H$ with
$K+H>0$ almost surely. When the traded payoffs and constants span $L^2$
in the sense formalized by the complete-market theorem, $H=0$ almost
surely and the condition reduces to $K>0$.

The first equivalence does not imply the second. The compiled example
`MathFinLibExamples/Applications/SinglePricingFactor.lean` shows both
(i) a security market line and a signed SDF in a market with arbitrage
(Bernoulli), and (ii) an arbitrage-free market with a negative traded
kernel, but an explicit positive SDF $D=(96,15,12)/41$ on three equally
likely states (NegativeSDF).

### CAPM and Ross's APT

The existence of a linear beta relation is not specific to the CAPM.
Under market clearing among mean–variance investors, the CAPM identifies
the market portfolio as a reference portfolio for the line
(`CAPMEquilibrium.lean`). Roll (1977) relates the beta relation to
mean–variance efficiency of the reference portfolio and discusses the
consequences for empirical tests of the CAPM. We do not attribute the
general existence theorem to Roll.

In the exact $K$-factor model of Ross, the traded pricing factor $G$ is
a constant plus a linear combination of the original factors, and their
premia are covariances with $G$. The reduction is in the pricing equation,
not in the return-generating model.

### Formalization status

The branch `feat/apt-single-pricing-factor` includes the proofs in
`PricingFactor.lean`, `PricingFactorSDF.lean`, `PricingFactorEquivalence.lean`
and the market bridges in `MarketPricingFactor.lean`. The examples, six
benchmark entries, Blueprint nodes, axiom guards and coverage entries are
present. The full `lake build`, including the axiom audit and the worked
examples, succeeded on `c23f260e4` (GitHub Actions run 53180574784), as did
the Blueprint export. The subsequent environment lint (run 53187323958) identified six unused
arguments in `PricingFactorSDF`. Those six were removed and the full build
passed again (run 53194318907). The latter lint identified one further unused
instance in a dependent result; its removal awaits renewed compilation and
lint. The verification ledger sweep and Values Review remain pending. No issue or pull request
has been opened.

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
  the covariance-range argument treats this case without relying on
  the finite-state frontier construction.
- Keep Ross's exact-factor theorem. The new theorem concerns the
  number of factors needed for **pricing**, not the number of
  factors needed to describe the joint stochastic behavior of returns.
  It does not establish a one-factor return-generating model or
  identify the factor with the market portfolio.
- No claim is made here about the asymptotic APT for infinitely many
  assets, or about empirical identification of a pricing factor.

If this fits the library, the completed formalization can be reviewed
for placement and scope once the final verification is available.

Blueprint: thm:single-pricing-factor, thm:pricing-factor-equivalence,
thm:pricing-factor-security-market-line, thm:sml-reference-price-portfolio,
thm:pricing-factor-ftap-equivalence, thm:pricing-factor-positive-kernel-extension

Related blueprint nodes: `thm:apt-pricing`, `thm:market-hansen-jagannathan-frontier`.

Reference: R. Roll (1977), *A critique of the asset pricing theory's tests Part I*, J. Financial
Economics 4(2), 129–176, doi:10.1016/0304-405X(77)90009-5.
