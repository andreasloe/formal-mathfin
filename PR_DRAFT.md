# A traded single pricing factor, covariance pricing and discount-factor equivalences

**Draft only. Do not submit while verification is pending.**

## Motivation and summary

For finitely many square-integrable excess payoffs on a probability space,
one traded covariance pricing factor exists exactly when every zero-variance
portfolio has zero premium. No arbitrage implies that condition without any
factor model, covariance invertibility or equilibrium assumption. The result
unifies the finite-dimensional linear-algebra argument underlying Ross's APT
with signed stochastic discount factors and the CAPM identification of a
pricing portfolio in equilibrium.

Blueprint: thm:single-pricing-factor, thm:pricing-factor-equivalence,
thm:pricing-factor-security-market-line, thm:sml-reference-price-portfolio,
thm:pricing-factor-ftap-equivalence, thm:pricing-factor-positive-kernel-extension

## Mathematical results and structure

- Shared symmetric-matrix duality in `NoArbitrageDuality`; general existence,
  uniqueness in the traded span a.s., nonunique weights, zero premia, and beta
  pricing in `PricingFactor`.
- Exact factor model bridge to Ross, with a.s. representations and L² derived
  from L² factors; the number of return-generating factors is unchanged.
- `PricingFactorSDF`: signed SDF, common residual moments, orthogonal
  decomposition and variance minimality of the traded kernel.
- `PricingFactorEquivalence`: ZVZP / traded pricing / signed SDF; with a nonzero
  premium, the SML characterizes proportional reference positions. No-arbitrage
  / equivalent centring law / strictly positive SDF use the existing vector FTAP.
- `CAPMEquilibrium` identifies the pricing factor with the inverse aggregate
  risk tolerance times the total market position. Algebraic tangency alone
  does not imply positive efficiency or market clearing.
- `MarketPricingFactor` bridges the market and Hansen–Jagannathan vocabulary.

## Worked applications

`SinglePricingFactor`: independent fair signs and failure of the SML for an
arbitrary reference, a third redundant asset (singular covariance, nonunique
weights and a.s. unique factor, Ross premia), Bernoulli arbitrage despite
nonnegative signed discounting, and a negative traded kernel with an explicit
positive orthogonal extension and minimum variance.
`TwoInvestorCAPM.sample_pricing_factor`: a concrete market-clearing identification.

## Scope

Finite assets and one period, L² under the physical law. Strict positivity of
some SDF, not of the traded kernel, characterizes no arbitrage when Rf > 0.
The three-way centring equivalence also uses measurable payoffs. The factor
is unique within the traded excess-payoff span, and the kernel within the
span of constants and excess payoffs, both up to a.s. equality. No claim
about a one-factor return-generating model, infinite-asset APT, empirical
identification or unrestricted equilibrium/completeness results.

## Values review and verification

Three original independent reviews of 9c8783f (read in full) and a second
read-only panel guided the consolidation. Lean 4.36.0 successfully built the
three portfolio targets (6,558 jobs); both example sources elaborated with
their direct imports, and twelve central theorems use only propext,
Classical.choice and Quot.sound. These checks are narrower than a full
umbrella build and lint. The preceding checkpoint had 45 stale ledger entries. Integration against
upstream d3e38c603 has now resolved all eight merge conflicts; the integrated
ledger reports 1,691 fresh, 57 stale and zero missing entries. The metadata
generator and exhaustive axiom-audit freshness checks pass. The combined
blueprint is provisional and must still be exported from the integrated Lean
environment.
The worklog documents exact runs, changes and open evidence.
The German scientific report is in `APT_REPORT_DE.md`. Full final-commit
verification, blueprint export and strict ledger status are required before
submission; historical successes alone are insufficient.

## Checklist

- [x] New files name their contributor on copyright and authors lines.
- [x] Contributor recorded in README and docs/contributors.md.
- [x] Proofs in library modules, not inline benchmark proofs.
- [x] Public section and named worked applications.
- [ ] Full final axiom audit and proof integrity (12 targeted checks passed).
- [ ] Full lake build and lake lint on the final source.
- [ ] Public API comparison to the exact upstream base.
- [ ] Required local lean-check.sh or equivalent certified checks.
- [ ] Compiled worked-application dependency check.
- [x] Benchmark shims and declared formalization status.
- [x] Source descriptions state the mathematical scope.
- [ ] Final open-problems and coverage reconciliation.
- [x] Exhaustive axiom audit regenerated.
- [ ] Fresh Blueprint export and generated source locations.
- [ ] Strict verification ledger status on final head.
- [ ] Full host tests pass without unexpected skips.
- [ ] Final values-review adjudication and linked backlog.

No pull request or issue has been opened by the agent.
