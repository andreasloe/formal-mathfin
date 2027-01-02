# A traded single pricing factor, covariance pricing and discount-factor equivalences

**Draft only. Do not submit while verification is pending.**

## Summary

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
generator and exhaustive axiom-audit freshness checks pass. Run 34 on `7464a52982` succeeded (overall build, lint, blueprint and
declaration indices), and its real blueprint has been imported. The public API
and compiled worked-application checks passed on that exact revision. The
additional ratchet showed an unclassified condition and a one-per-mille
increase in finance-theorem reach debt. A local follow-up classifies
`ZeroVarianceZeroPremium` and moves four unchanged mathematical tool lemmas
to `Probability.Analysis.FiniteFamilyMoments`. Its target build passed (6,562
jobs); compiled type and dependency comparisons confirm all four statements
are unchanged. A combined-index diagnostic yields the baseline 181 per mille,
but is not a full final-revision ratchet check. The blueprint requires a fresh
export after this source relocation.
The worklog documents exact runs, changes and open evidence.
The German scientific report is in `APT_REPORT_DE.md`. Full final-commit
verification, blueprint export and strict ledger status are required before
submission; historical successes alone are insufficient.

## Checklist

### Attribution

- [x] New files name Andreas Löffler on both the `Copyright` and `Authors:` lines.
- [x] Commits are authored under the contributor's own name; the contributor is listed in `README.md` and `docs/contributors.md`.

### For Lean proof contributions

- [x] Proofs live in `MathFinLib/Choice/Portfolio/…` and the reusable mathematical lemmas in `MathFinLib/Probability/Analysis/…`, not inlined in JSON (other than benchmark invocations).
- [x] `@[expose] public section` is present in the new library modules.
- [ ] `#print axioms` uses only `propext`, `Classical.choice`, and `Quot.sound` throughout. All twelve targeted checks passed on the integrated tree; the complete compiled audit remains pending.
- [ ] `lake build && lake lint` both exit cleanly on the final revision. Run 34 succeeded on `7464a52982`; the local follow-up built the affected targets, not the full umbrella.
- [ ] Public API comparison against the exact upstream base, including any required reviewed transitions in `docs/api-changes.toml`. The moved `ExactFactorNoArbitrage` retains its name and type (compiled fingerprint `14264985947898884654`) and is re-exported by its original module. The exact module transition is recorded provisionally in `docs/api-changes.toml`; full inventory comparison passed on Run 34; repeat for final revision.
- [ ] `./scripts/lean-check.sh MathFinLib/<Layer>/…/<Module>.lean` reports success or the repository's certified equivalent has run on the final revision.
- [x] Named worked applications use the public results to solve additional problems. `SinglePricingFactor.exists_pricingFactor`, `Bernoulli.sml_and_sdf_without_noArbitrage`, `NegativeSDF.neg_centring_measure`, `NegativeSDF.neg_explicit_extension`, and `TwoInvestorCAPM.sample_pricing_factor` give concrete finite-state clients. The two example sources elaborate with direct imports; the compiled umbrella dependency gate passed on Run 34; repeat for final revision.
- [x] Source architecture and layer tests pass. `NoArbitrageDuality` is consumed by `ArbitragePricingTheory` and `PricingFactor`; `PricingFactorSDF` is consumed by `PricingFactorEquivalence` and `MarketPricingFactor`; the latter two have worked or benchmark clients. Compiled downstream reachability passed on Run 34; repeat the ratchet and dependency checks using final indexes.

### For corpus changes

- [x] Added the six pricing-factor re-exports in `benchmarks/portfolio_and_performance.json`.
- [x] Every new entry declares `metadata.formalization_status`; the six new entries are `full`.
- [x] Descriptions and metadata disclose the finite one-period scope, additional assumptions and AI-assisted provenance; coverage describes the results and limits.
- [x] `docs/coverage.md` updated for the new entries and the APT bridge.
- [x] `python3 -m tools.verify.axiom_audit_gen --write` performed after integration; the freshness check passed.

### For research claims

- [ ] Final catalogue/survey reconciliation. No new solution of a catalogue open problem is claimed.

### Verification

- [ ] `python3 -m tools.verify.ledger status --strict` exits zero on the final head: on `7464a52982`, 1,691 fresh, 57 stale, 0 missing. Ledger sweep Run 29 succeeded (1,748 fresh, 0 stale, 0 missing on its exact inputs); after the local source relocation 1,702 remain fresh and 46 need new receipts.
- [ ] Full host checks pass without unexpected skips on the final revision. On the integrated source, the prescribed host lane passed 602 tests with 5 compiled tests deselected and zero host skips.
- [ ] Fresh Blueprint export, compiled dependency checks, and proof-integrity/API/ratchet verification are complete on the final revision.
- [ ] Values-review record adjudicated by the maintainer; prospective backlog linked to genuine issues, not invented links.

### For documentation contributions

- [ ] Final relative-link and index checks (including disposition of worklog and draft files).

### For Python tooling contributions

Not applicable: no Python tooling changes are included relative to the upstream base.

## Related issues

Context: #71 (the existing Ross APT formalization); the extensions are not a claim to close an existing open issue.

## Verification references

- [Pre-integration Lean build and Blueprint export](https://github.com/andreasloe/formal-mathfin/actions/runs/53274525431), successful on `ba10573b5`.
- [Integrated full build, Blueprint and linter](https://github.com/andreasloe/formal-mathfin/actions/runs/53302331118), started on `7464a52982`.
- [Integrated stale ledger sweep](https://github.com/andreasloe/formal-mathfin/actions/runs/53302508852), started on `7464a52982`.

Draft only. No pull request or issue has been opened by the agent.
