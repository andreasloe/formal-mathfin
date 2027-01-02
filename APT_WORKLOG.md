# APT_WORKLOG — single pricing factor (branch `feat/apt-single-pricing-factor`)

Persistent hand-over file. A new agent must be able to continue from this file and the repository
alone. Read it first on every resumption. Update it after every significant step and BEFORE starting
long CI runs. Do not delete it until development is finished and retention is settled.
Owner: @andreasloe (German-speaking; final report in German). Fork: `andreasloe/formal-mathfin`
(upstream `formal-applied-math/mathfinlib`). **No upstream PR or issue yet.** No local Lean: compile
only via `gh workflow run lean-build.yml -R andreasloe/formal-mathfin --ref feat/apt-single-pricing-factor -f targets="Mod1 Mod2"`
(narrow targets 2–3 min; targets containing `MathFinLib`/`AxiomAudit` = full build ≈ 45 min; a new
dispatch on the same ref cancels the running one; `build.yml` is disabled on the fork).

## 1. Goal
General theorem, no factor model / preferences / equilibrium: for square-integrable excess payoffs
`X_i` without arbitrage there is `F = ∑ b_j X_j` with `E[X_i] = Cov(X_i, F)`. Ross's APT stays as is.
CAPM's specialty is NOT existence of one pricing factor but its identification with a multiple of the
market excess return (tangency of the market portfolio, from equilibrium).

## 2. Specification still to do (verbatim summary of the latest user instruction)
0. Keep this file; commit+push with code.
1. Add `Roll1977` to `docs/references.bib` (DONE in this commit). Cite it in `PricingFactor.lean`,
   the CAPM modules and `ISSUE_DRAFT.md`. Roll: equivalence of linear beta-return relation and
   mean-variance efficiency of the reference portfolio; testability problems. Do NOT attribute our
   general existence theorem to Roll. Make clear: existence of a linear beta relation is no specific
   implication of CAPM; CAPM's content = identification of a pricing portfolio with the market portfolio.
2. Converse / SDF: `R_f>0`, `X_i=R_i-R_f`, square-integrable `G` with `E[X_i]=Cov(X_i,G)`. Define
   `m = 1 + E[G] - G`. Show `E[m]=1`, `E[m X_i]=0`, `E[m R_i]=R_f`. Lib SDF `D = m/R_f`:
   `E[D]=1/R_f`, `E[D R_i]=1`. Pricing equation for arbitrary traded portfolios incl. riskless asset.
   Converse: square-integrable signed SDF `D` with normalisation and price equations gives the
   covariance equation, e.g. `G = -R_f * D`. Use `exists_pricingFactor` to get one in the span of traded
   excess returns. Bundle as an iff. Distinguish general probability space statement from the extra
   hypotheses of existing `Market` definitions.
3. SML for arbitrary traded reference portfolio `Z` (excess return, `Var Z>0`): if
   `E[X_i] = Cov(X_i,Z) E[Z]/Var Z` then `G = Z E[Z]/Var Z` is a pricing factor. Relation between `Z`
   and the normalised a.s.-unique factor. Mixing the reference with the riskless asset and nonzero
   scaling of the excess return leave the beta relation unchanged. Treat zero risk premia separately;
   no proportionality claim when all premia are zero.
4. Separate: A no-arbitrage (existing MathFinLib); B `ZeroVarianceZeroPremium`; C existence of
   covariance pricing factor (`IsPricingWeights`); D existence of normalised square-integrable signed
   SDF. Show A⇒B, B⇔C, C⇔D. Converses to A false in general; strictly positive SDF gives A (use
   existing pricing-measure and centring-measure results). Use the two counterexamples in
   `MathFinLibExamples/Applications/SinglePricingFactor.lean`. Distinguish existence of SOME strictly
   positive SDF from positivity of THE unique SDF in the traded payoff space (may be negative even
   when arbitrage-free).
5. Coherence: use `PricingFactor`, `MarketPricingFactor`, `StochasticDiscountFactor`,
   `MarketSharpeFrontier`, `MarketSDF`, `Market.IsSignedSDF`,
   `Market.IsSignedSDF.isCentringMeasure_withDensity`, `exists_hansenJagannathanFrontier`. FIX the
   docstring of `MarketPricingFactor.lean` that says pricing weights do not yield a signed SDF (false
   under suitable normalisation + integrability). Check whether `exists_isPricingWeights_of_signedSDF`
   follows from the new iff and then needs no nonzero-risk-premium hypothesis. Relate uniqueness of the
   normalised factor to the variance-minimal signed SDF of Hansen–Jagannathan. No parallel definitions.
6. Update `ISSUE_DRAFT.md`, module docs, Blueprint, AxiomAudit, benchmarks, coverage, ledger (per
   `AGENTS.md`/`CLAUDE.md`, incl. `Authors:` rule for new files). On the final commit run: Lean build,
   lint, axiom check, ledger sweep, values review (>=3 read-only review agents, 8 lenses, ranked
   backlog, `docs/values-review.md`). Distinguish earlier-commit, module-level and final-commit
   verification. Document in this file any check that cannot be run. Final German report in the repo
   (e.g. section 9 below). No PR.

## 3. Already implemented (Lean, all compiled in CI)
- `NoArbitrageDuality.lean`: neutral `exists_eq_sum_smul_of_forall_dotProduct_eq_zero`,
  `exists_mulVec_eq_of_forall_mulVec_eq_zero`, public `ExactFactorNoArbitrage`,
  `exists_coeffs_of_exactFactorNoArbitrage` (shared foundation of Ross and the general theorem).
- `PricingFactor.lean`: `ExcessArbitrageFree`, `ZeroVarianceZeroPremium`, `IsPricingWeights`,
  `exists_isPricingWeights_iff`, `exists_covariance_pricing_iff`, `exists_pricingFactor`,
  `exists_pricingFactor_grossReturns`, a.s. uniqueness (`pricingFactor_ae_eq`), Ross bridge
  (`rossPremia_eq_covariance`, `rossPremia_iff_covariance`, `exists_ne_premia_of_dependent_loadings`),
  tangency bridges.
- `ArbitragePricingTheory.lean`: Ross preserved; `exists_rossPremia_of_excessArbitrageFree`.
- `TangentPortfolio.lean`: `mulVec_smul_eq_of_isTangentPortfolioN`, `isTangentPortfolioN_of_mulVec_eq`.
- `CAPMEquilibrium.lean`: `MarketFactor` section (`isPricingWeights_smul_iff`,
  `capm_pricingFactor_of_market_clearing`, `exists_marketFactor_iff_tangency`,
  `exists_smul_isPricingWeights_iff_isTangentPortfolioN`).
- `MarketPricingFactor.lean`: `IsPricingMeasure.measure_eq_zero_iff`, `.excessArbitrageFree`
  (no L² density), `.exists_isPricingWeights`, `exists_isPricingWeights_of_signedSDF` (HJ bridge,
  currently needs a nonzero premium hypothesis).
- Example `MathFinLibExamples/Applications/SinglePricingFactor.lean` (Z1/Z2, SML fails, Bernoulli
  arbitrage, negative-SDF example; independence of Z1,Z2 not formalised, only product structure).
- Integration done at `b2657f57f`: benchmark `mf-single-pricing-factor`, Blueprint
  `thm:single-pricing-factor`, coverage, AxiomAuditGen, README counts.

## 4. Architecture decisions
- `PricingFactor.lean` is a standalone foundation (no APT, no CAPM equilibrium).
- Ross and the general theorem share the neutral duality lemma, not an artificial
  `ExactFactorNoArbitrage` instance with zero prices.
- Existing public names kept; no import cycles (`CAPMEquilibrium` imports `PricingFactor`).
- Pricing measure ⇒ no-arbitrage needs only mutual absolute continuity on `𝓕 T`.

## 5. Verification status (exact SHAs)
| Commit | What | Status |
|---|---|---|
| `d9b66bbbf` | worklog + Roll1977 only (no Lean change vs b2657f57f) | not separately built |
| `b2657f57f` | full build `MathFinLib MathFinLib.AxiomAudit MathFinLib.Blueprint` + example, run 53140951696 | SUCCESS, 13282 jobs, no errors/warnings in project modules (only upstream BrownianMotion `sorry`) |
| `43ba21ddd` | narrow build, run 53139583683 | success (modules + example, before rename/umbrella import) |
| older | run 53124278689, lint 53124665674 | success on early single-factor section only |
- NOT yet run on any commit: `lint`, ledger sweep, values review. Ledger row for
  `mf-single-pricing-factor` missing (`tests/test_ledger.py::test_every_benchmark_entry_has_a_ledger_row`
  fails); 39 other entries STALE. Never fabricate receipts.
- 19 python tests fail in this sandbox independent of the branch (`test_catedra_deliver`,
  `test_solver_land`, ...), environment related.

## 6. Running CI
(see below; updated as runs start)
- Work in progress: new module `MathFinLib/Choice/Portfolio/PricingFactorSDF.lean` (IsExcessSDF, normalisedKernel m=1+E[F]-F, pricingKernel D=m/Rf, iff SDF<->pricing factor<->ZeroVarianceZeroPremium, positive SDF => no arbitrage, Pythagoras Var D = Var K + Var(D-K)). Not yet compiled; first narrow CI dispatch pending.

## 7. Known errors / pending corrections
- `MarketPricingFactor.lean` docstring wrongly says pricing weights don't give a signed SDF (task 5).
- `exists_isPricingWeights_of_signedSDF` still assumes a nonzero premium (task 5).
- Coverage/benchmark text of `mf-apt-pricing` may still say `ExactFactorNoArbitrage` lives in
  `ArbitragePricingTheory.lean` (now `NoArbitrageDuality.lean`).

## 8. Next steps (priority)
1. Commit this file + Roll1977 (push).
2. Roll citations in `PricingFactor.lean`, `CAPMEquilibrium.lean`, `CAPM.lean`, `ISSUE_DRAFT.md`.
3. New Lean section (PricingFactor or new `PricingFactorSDF.lean`): `m = 1 + E[G] - G`, iff with SDF.
4. SML-with-reference-portfolio lemmas; zero-premia case.
5. A⇒B, B⇔C⇔D chain + examples for failed converses.
6. HJ coherence; fix docstring; simplify `exists_isPricingWeights_of_signedSDF`.
7. Integration (blueprint, audit, benchmarks, coverage, ledger), full build, lint, sweep, values review.
8. German final report (section 9).

## 9. Final report (German)
(not yet written)


## 10. Status update (latest)
- `PricingFactorSDF.lean` compiles (narrow CI run 53153584990, success; run 53153321130 failed with 7 rewrite errors, fixed). Module-level verification only, not final commit.
- Remaining, in priority order: (1) MarketPricingFactor: docstring fix, import PricingFactorSDF, drop `hpremium` in `exists_isPricingWeights_of_signedSDF`, HJ min-variance bridge; (2) SML reference-portfolio lemmas in CAPMEquilibrium; (3) Roll citations in PricingFactor/CAPM/CAPMEquilibrium/ISSUE_DRAFT; (4) example additions (positive SDF for NegativeSDF); (5) integration (benchmark, blueprint, coverage, AxiomAudit regen, README counts, ledger); (6) full CI + lint + ledger sweep + values review; (7) German final report in section 9.

## 11. Additional instruction (received after commit 974449e37) — verbatim summary in German

**Übergeordnetes Ziel:** Arbitragefreiheit, FTAP und verallgemeinerte Wertpapiermarktlinie (SML) als unterschiedliche Formulierungen desselben Sachverhalts über ein Preissystem herausarbeiten; zusammenfassende Äquivalenzsätze auf bereits bewiesenen Ergebnissen aufbauen.

**FTAP einbeziehen** (`MathFinLib/Pricing/FTAP/FTAPOnePeriodVector.lean`: `OnePeriodVector.ftap_one_period_vector`, `exists_isEMM_of_noArbitrage_integrable`, `exists_forall_potential_le_iff_noArbitrage`, `forall_potential_le_iff_isCentringMeasure`): prüfen, ob aus der beschränkten, strikt positiven normierten logistischen Dichte ein strikt positiver L²-SDF im Sinne von `IsExcessSDF` folgt. `ExcessArbitrageFree` mit `OnePeriodVector.NoArbitrage` verbinden (messbare Repräsentanten beachten). FTAP nicht neu beweisen, nicht auf endliche Zustände beschränken.

**SML-Äquivalenz:** Für gehandeltes Bezugsportfolio Z, Var Z > 0: `E[X_i] = Cov(X_i,Z)·E[Z]/Var Z` ∀i  ⇔  `G = Z·E[Z]/Var Z` ist normierter Bewertungsfaktor. Ist mindestens eine Risikoprämie ≠ 0, folgt aus Eindeutigkeit: Z und G f.s. proportional. Zentrale Aussage: SML gilt für ein gehandeltes Bezugsportfolio genau dann, wenn dessen nichtentartete Auszahlung eine Linearkombination aus Preisportfolio m und risikoloser Anlage ist (beide Richtungen; Auszahlung/Preis/Brutto-/Überschussrendite unterscheiden; Preis ≠ 0 voraussetzen, wenn dividiert wird). Nullprämien-Fall separat.

**Erster Äquivalenzsatz:** ZeroVarianceZeroPremium ⇔ ∃ Kovarianz-Bewertungsfaktor ⇔ ∃ normierter L²-signed SDF ⇔ ∃ Bezugsportfolio mit SML (nichtdegenerierter Fall); auch als Bewertung sämtlicher gehandelter Zahlungen.

**Zweiter Äquivalenzsatz:** Arbitragefreiheit (MathFinLib) ⇔ ∃ Pricing/Centring Measure ⇔ (unter Voraussetzungen) ∃ strikt positiver SDF. Verbindung zum ersten Satz. Alle L²-SDFs: `D = K + H`, E[H]=0, E[H X_i]=0 ∀i (K varianzminimal, f.s. eindeutig). Arbitragefreiheit ⇔ ∃ solches D > 0 f.s. Vollständiger Markt: H = 0. SML allein impliziert keine Arbitragefreiheit.

**Dokumentation:** allg. Satz braucht weder CAPM-Gleichgewicht noch Ross-Faktormodell; SML = alternative Darstellung der Preisportfoliobewertung; Bezugsportfolio muss nicht Marktportfolio sein (Kombination aus Preisportfolio und risikoloser Anlage); CAPM-Zusatz: Marktportfolio ist unter Gleichgewicht ein solches Bezugsportfolio; Roll (1977) erläutern/zitieren, ohne ihm den Existenzsatz zuzuschreiben. APT-, CAPM-, SDF- und FTAP-Doku aufeinander abstimmen.

**Abschluss:** offene Worklog-Punkte ergänzen; Lint, Axiomenprüfung, Ledger-Sweep, Values Review auf finalem Stand; bei Unterbrechung Aufgaben/Commit/CI/Wiederaufnahme in diesem Worklog festhalten; kein PR, kein Issue.

## 12. PricingFactorEquivalence.lean (new, in progress)
New module `MathFinLib/Choice/Portfolio/PricingFactorEquivalence.lean` (imports CAPMEquilibrium, PricingFactorSDF, FTAPOnePeriodVector): `pricingFactor_equivalence` (TFAE ZVZP/pricing weights/IsExcessSDF), `IsSML`, `isSML_iff_isPricingWeights`, `isSML_smul_iff`, `isSML_of_premia_zero`, `isSML_iff_exists_smul`, `isSML_iff_exists_smul_normalisedKernel`, `not_exists_smul_of_premia_zero`, `exists_isSML_iff`, `excessVector`, `noArbitrage_excessVector_iff`, `exists_pos_isExcessSDF_of_excessArbitrageFree` (uses logistic density of FTAP, bounded => L²), `excessArbitrageFree_iff_exists_pos_isExcessSDF`, `noArbitrage_equivalence` (TFAE NoArb / centring measure / positive SDF), `isExcessSDF_iff_exists_orthogonal` (D=K+H), `excessArbitrageFree_iff_exists_pos_kernel_add`, `excessArbitrageFree_iff_pricingKernel_pos_of_complete`.
Status: written, NOT yet compiled at the time of this entry; first narrow CI run follows (see section 13 for the run id).


## 13. Status update (latest)
- `PricingFactorEquivalence.lean`: compiled, CI run 53157562854 (module-level only).
- `MarketPricingFactor.lean` reworked (docstring fixed, `exists_isPricingWeights_of_signedSDF` without premium
  hypothesis, `IsSignedSDF.isExcessSDF`, `IsSignedSDF.ae_eq_pricingKernel_of_minimal`,
  `IsSignedSDF.excessArbitrageFree_of_pos`): compiled, CI run 53158278830 (module-level only; not full build).
- Still open, in priority order: (1) Roll citations + "beta relation not CAPM-specific" in PricingFactor,
  CAPMEquilibrium, CAPM, ISSUE_DRAFT; (2) example: positive D = ![8,5/4,1] for NegativeSDF + lemma uses;
  (3) integration (benchmark, blueprint, coverage, AxiomAudit regen, README counts, ledger);
  (4) full lean-build + lint + ledger sweep + values review on final commit; (5) German final report (section 9).
- Resume: read this file, `git log`, compile narrow targets via `gh workflow run lean-build.yml`.

## 14. Docs/Roll package (done, docs only, NOT compiled — comments only)
- Roll1977 cited in `PricingFactor.lean`, `CAPMEquilibrium.lean`, `CAPM.lean`, `ISSUE_DRAFT.md`; both equivalence theorems,
  SML reference portfolio = price portfolio + riskless asset, "beta relation not CAPM-specific", signed-SDF vs FTAP,
  zero-premia and Var Z > 0 caveats documented. `ISSUE_DRAFT.md` updated to formalised results. Item (1) of §13 is DONE.
- Docstring-only edits: a CI compile of the three modules is still advisable (docstring syntax / `[Roll1977]` bib keys).
- REMAINING work packages: (A) example: positive D = ![8,5/4,1] for NegativeSDF + use new lemmas, compile
  `MathFinLibExamples.Applications.SinglePricingFactor`; (B) integration: benchmark, blueprint nodes, coverage,
  AxiomAudit regen (`python3 -m tools.verify.axiom_audit_gen --write`), formalization_yaml, README counts, ledger row;
  pytest gates; (C) final full `lean-build` + `lint` + ledger sweep + values review; (D) German final report in §9;
  (E) docs of `MarketPricingFactor` cross-check; `PricingFactorSDF` docstring mention of the equivalence module.
- Next concrete step: (A), then (B); start long CI only after updating this file.

## 15. Package A (example) - written, awaiting CI
- Added to SinglePricingFactor.lean: Bernoulli.sml_and_sdf_without_noArbitrage, NegativeSDF.negD, negD_pos, negD_mean, negD_prices, negD_isExcessSDF, neg_arbitrageFree_of_positive_sdf.
- Compile target MathFinLibExamples.Applications.SinglePricingFactor (result recorded below).
- Still open: B (integration), C (final verification), D (German report), E (doc cross-checks).

- Run 53160234336 (example target, ~45 min since it imports MathFinLib): 1 error, the TFAE .out call in sml_and_sdf_without_noArbitrage; replaced by exists_isExcessSDF_iff (commit follows). Rerun: run id recorded below.

- Run 53165322877 (example target, module-level, NOT the full final verification): SUCCESS. Package A DONE. Next: B (integration), C, D, E.

## 16. Package B1 — blueprint and benchmark integration (checkpoint, NOT verified)
- Base: `c6175e658738d23c97483fa4d0156129d1c3a399` on
  `feat/apt-single-pricing-factor`; package A's example passed narrow CI 53165322877.
  The last fully verified stand remains `b2657f57f` (CI 53140951696).
- Added five blueprint nodes in `MathFinLib/Blueprint.lean` and five one-theorem entries
  in `benchmarks/portfolio_and_performance.json`:
  - `pricingFactor_equivalence` — `mf-pricing-factor-equivalence`;
  - `exists_isSML_iff` — `mf-pricing-factor-security-market-line`;
  - `isSML_iff_exists_smul_normalisedKernel` — `mf-sml-reference-price-portfolio`;
  - `noArbitrage_equivalence` — `mf-pricing-factor-ftap-equivalence`;
  - `excessArbitrageFree_iff_exists_pos_kernel_add` — `mf-pricing-factor-positive-kernel-extension`.
- The source statements were checked against PricingFactorEquivalence.lean, the JSON parses
  (124 → 129 entries in this corpus file, old entries unchanged), and the bibliography keys
  exist. The snippets and blueprint attributes have not been elaborated. The distinction
  between signed and positive discount factors is explicit; Roll is background, not the
  source of the new equivalences. No existing theorem or proof has been changed.
- Added matching expected standard-axiom guards to the curated `AxiomAudit.lean`, required
  for the blueprint spine. These are assertions to be tested, NOT observed axiom results.
- Environment limitation: the GitHub connector can read and write the branch, but this
  environment has no full checkout or Lean/lake; an attempted GitHub git read failed
  certificate validation. Therefore the required generated audit, blueprint export/render,
  strict ledger status and the Python/Lean gates could not be run here. Generated files and
  verification receipts were not manually edited. B1 is a saved intermediate checkpoint,
  not a gate-complete contribution.
- Resume **B2** before the full build: regenerate
  `python3 -m tools.verify.axiom_audit_gen --write`, check/extend the curated audit for
  other load-bearing new results, regenerate blueprint with `lake exe blueprint_export`
  and `tools/blueprint_render.py` as specified by CLAUDE.md, update coverage/README and
  generate formalization.yaml (see its tool instructions). Run
  `python3 -m tools.verify.ledger status --strict` and the relevant Python gates;
  ledger receipts must come from real verification. Resolve any name/axiom/ratchet errors.
- Then **C**: final full build, lint, ledger sweep, Values Review (per repository protocol).
  **D**: German report. **E**: doc cross-checks from section 14 (before final verification).
  Keep each work package committed and this log current. No PR or issue; no long CI started.

## 17. B2a — coverage, README, generated formalization manifests, curated audit
- B1 commit `369eb1ebb616d36b35103db8bbe0ca62f0116232` saved and pushed.
  The maintainer started narrow Blueprint/AxiomAudit CI with blueprint export,
  run 53172690551 on B1 (in progress when this checkpoint was prepared). It will not
  check the new B2a guards. Do not cancel/restart it; record its final result and
  retrieve the blueprint-nodes artifact if successful.
- Coverage now maps all six pricing-factor corpus entries to their Lean results and
  explains the signed/positive SDF distinction, reference portfolio, kernel extension,
  complete-market specialization and the two worked counterexamples. README counts
  and main results adjusted. No existing mathematical proof was edited.
- The four `formalization.yaml` files were regenerated by the exact repository
  generator (root + Palomar/ADEH, FTAP, MartingaleRepresentation).
  All 29 benchmark JSON files, the generator and its editorial side-car were fetched
  from B1 and their Git blob hashes checked against the tree (31 files).
  `python3 -m tools.formalization_yaml --write` and `--check` succeeded in the
  materialized input snapshot. 1683 entries: 1645 full, 19 library_wrapper, 19 reduced_core,
  0 placeholders; portfolio corpus 129 full. Each YAML differs only in the three counts.
  These are classifications, not new verification receipts.
- Added nine expected curated axiom guards for the duality, pricing factor uniqueness,
  SDF variance and orthogonal decomposition, complete-market case and market SDF bridges.
  They have not been tested by Lean.
- **B2b still open:** run `python3 -m tools.verify.axiom_audit_gen --write` and
  `--check` in a full source checkout, and `python3 -m tools.verify.ledger status --strict`.
  The generator scans all 2033 Lean files; an archive/full checkout is needed because
  the environment has only connector access and no Lean toolchain. Do not reconstruct
  or hand-edit generated audit output or fabricate ledger evidence. The maintainer has
  been asked for a ZIP of the branch to allow these stdlib-only steps here.
  For blueprint: use the CI artifact `blueprint-nodes` from run 53172690551 if green,
  verify its head SHA, extract `blueprint_nodes.json`, and render the generated docs
  using `tools/blueprint_render.py` as documented in the repo. No manual diagram edits.
- **E before C:** clarify the function of `D` as the pricing weight for a future payoff
  (`p(Y)=E[D Y]` on the traded payoff space), before deriving normalization/positivity,
  and cross-check the remaining portfolio docstrings (see §14). Then full build,
  lint, ledger sweep, Values Review and German report (C/D).
- No new CI, no PR, no issue. Final build and ledger remain pending.

## 18. B2b — generated exhaustive audit and host-side integration gates
- Used the maintainer's GitHub ZIP for B2a (`59dc14b840c83d506f753108f32b54e6a991252f`).
  Verified the ZIP commit marker and all 2704 file blob hashes against the Git tree.
- Ran `python3 -m tools.verify.axiom_audit_gen --write` and `--check` successfully.
  The actual generated diff adds exactly the five benchmark-cited theorems
  (2925 MathFinLib constants + 30 upstream constants = 2955 guards).
  Generated audit blob: `17d4b9e8011ae6bc1b7fa89d2fe6b36d7a702894`.
  This is a generation/freshness check, not a Lean axiom-dependency result.
- `python3 -m tools.formalization_yaml --check` passed on the full input tree.
- Host-side source ratchet and doc-standard checks initially found a duplicate References
  section in CAPMEquilibrium, one long PricingFactor line, and missing FollmerSchied in
  PricingFactorEquivalence's References. Fixed those three docstring issues only,
  additionally making the nonzero-premium hypothesis explicit in CAPMEquilibrium's
  reference-portfolio sentence. No theorem statements or proofs were changed.
  `python3 -m tools.verify.ratchet check` (source metrics, not Lean declaration index),
  `python3 -m tools.verify.doc_standard`, both generator freshness checks all pass.
- Ran 26 parameterless test functions directly from `tests/test_values.py`,
  `tests/test_formalization_yaml.py` and `tests/test_generated_claims.py` using Python
  3.12 (pytest is not installed here). All 26 passed on the updated tree. The two
  Values Review cadence/backlog checks were explicitly excluded until C3; this is not
  a complete pytest suite. Blueprint spine audit coverage passes (868 tags).
- Ran `python3 -m tools.verify.ledger status --strict` on the updated tree:
  **1620 fresh, 57 stale, 6 missing**, exit 1, as expected before verification.
  All six missing rows correspond to `mf-single-pricing-factor` and the five new
  benchmark entries from §16. The verification ledger itself was not changed;
  63 entries currently require verification in C2 (`scope=stale`).
  Recalculate status after E and any final edits; receipts must come from the checker.
- B2 remaining **B2c**: CI run 53172690551 on `369eb1ebb` was still running when
  checked. When it finishes, read the result, obtain `blueprint-nodes` from that
  specific run, and regenerate `docs/blueprint_nodes.json` + marked graph/table in
  `docs/blueprint.md` with the repository renderer. The blueprint tags have not
  changed since that run. Recheck source ratchet after the regenerated graph.
  This environment can run the Python tools but still has no Lean or lake.
- Next: B2c (dependent on CI); E (introduce D explicitly as pricing weight and
  remaining doc cross-checks), then C1/C2/C3 and D as in §17. No new CI, no PR, no issue.

## 19. B2c — verified Blueprint export
- Maintainer CI `53172690551` on B1 `369eb1ebb616d36b35103db8bbe0ca62f0116232`
  completed successfully, including lake build, Blueprint export and artifact upload.
  Artifact `blueprint-nodes` (ID 18416576493) was downloaded and its ZIP SHA-256
  matched GitHub's published digest:
  `a736b0c6981c49b4d9d9b61d531fb1bddbbf3d90c75484d2dd6226839722458b`.
- Regenerated `docs/blueprint_nodes.json` from that artifact and
  `docs/blueprint.md` with `tools/blueprint_render.py`. Used the repository's
  `tools.solver.verifier.exported` normalizer to preserve existing node ordering
  and text, mapping fork-runner paths to the upstream canonical checkout prefix;
  verified that every semantic node field exactly matches the actual export.
- 868 proved/tagged nodes (previously 863), 562 frontier nodes; all five new
  nodes are Lean-ok, no prior node removed. Four existing nodes have changed
  source lines and/or dependency edges. In particular `thm:single-pricing-factor`
  no longer has a dependency on `thm:capm-equilibrium` (the dependency on portfolio
  variance remains). No dependency edges were added by hand.
- `test_exported_nodes_match_the_lean_tags`, `test_rendered_blueprint_is_current`
  and `python3 -m tools.verify.ratchet check` passed (host-side).
  The CI result is on B1, not the current branch; B2b and E doc changes may shift
  source line locations. Request a fresh Blueprint export with the final C1 build
  and normalize/render again if needed, before final verification.
- B2 integration complete except for final verification ledger receipts and
  final source-location refresh. No issue or PR opened. Next: E.

## 20. E — documentation aligned with the two equivalences
- Clarified in PricingFactorSDF and PricingFactorEquivalence why D is introduced:
  p(Y) = E[D Y] for traded terminal payoffs, with E[D] = 1/Rf and E[D X_i] = 0.
  Distinguished the signed SDF from the normalized traded kernel m and K = m/Rf,
  positivity from signed pricing, and the orthogonal extension D = K + H from
  completeness. Added the precise connection to the centring measure and FTAP.
- Aligned PricingFactor, MarketPricingFactor, CAPM and CAPMEquilibrium docstrings
  with the hypotheses of the proved statements (nonzero risk premium for the
  SML characterization, nonzero reference variance, positive riskless gross return
  for the FTAP equivalence). Clarified Z = cG = c(1 + E[G] - m), the excess payoff
  and gross return of the reference portfolio, and the role of the market position.
  Checked the Roll attribution and kept prices distinct from return-generating models.
- Updated ISSUE_DRAFT.md with the two equivalences, counterexamples, precise scope
  and verification status. Compared all six Lean modules against the exact
  B2c parent after removing comments: all non-comment tokens unchanged.
- Host-side checks: doc_standard, source ratchet, axiom_audit_gen --check,
  formalization_yaml --check and 18 selected direct Python test functions passed
  (no full pytest run; pytest and Lean are unavailable in this environment).
  All six edited Lean files have at most 100 characters per line.
- Strict ledger status: 1620 fresh, 57 stale, 6 missing. No receipts were generated
  or edited in E. B1 CI passed; no Lean compilation was performed on the E commit.
- **Next C1:** maintainer starts lean-build.yml on feat/apt-single-pricing-factor
  with targets left blank (full build) and blueprint=true. Record the run ID and
  exact head SHA. Use the genuine exported blueprint-nodes artifact to refresh
  any source positions; run the renderer and check both generated files. Do not
  cancel a running build unnecessarily. Run lint on the resulting final source.
- **Then C2:** run Verification Ledger Sweep (scope=stale, which includes missing)
  after source changes; check receipts, strict status and upstream baseline
  differences. Do not fabricate receipts or conflate old CI with the final commit.
- **C3:** Values Review under repository rules and any necessary corrections/
  re-verification. **D:** German final report recording the actual verification
  status and remaining limitations. Save every checkpoint and next task here.
- No new CI launched, no PR and no issue opened.

## 21. C1 — full build and final-source Blueprint export
- Maintainer-dispatched lean build #31 (run 53180574784) on the E commit
  `c23f260e447b50dfecc711a5224094460f680b6e` succeeded. The job log confirms
  TARGETS was empty, not a narrow target; lake build completed 23043 jobs.
  The new portfolio modules, MathFinLibExamples.Applications.SinglePricingFactor,
  MathFinLib.AxiomAuditGen and MathFinLib.AxiomAudit were built. Blueprint export
  and artifact upload succeeded. No Lean compilation error was reported.
- Eight distinct warnings in PricingFactorSDF.lean (repeated in the Blueprint
  build): unused [IsProbabilityMeasure P] at lines 107 and 120; unused
  [Fintype ι] at lines 166, 179 and 194 (both unused-section-variable and
  unused-Fintype-in-type warnings); unused hRf at line 321 in
  isExcessSDF_pricingKernel. No warnings in the other new/changed portfolio
  modules or example were found. The full log also contains baseline-library
  warnings. Address these eight together with the environment-linter findings
  in one correction stage; do not silence warnings without mathematical reason.
- Artifact blueprint-nodes ID 18418809404 from that exact run; ZIP SHA-256
  verified against GitHub: ab13472dd9213ad4b0f542ec1e6f84f7b9a936bcce309ff5c04fdcebf70a20fe.
  Normalized fork runner paths with tools.solver.verifier.exported, checked
  equality of all 868 semantic node records to the export, updated seven
  declaration line positions (no declarations or dependency edges changed).
  Re-rendered docs/blueprint.md (byte-identical), passed source ratchet and
  both Blueprint freshness tests. The only generated file change is
  docs/blueprint_nodes.json. No Lean file changed at this checkpoint.
- Next: maintainer runs lint.yml on feat/apt-single-pricing-factor.
  Read its log and separate our findings from upstream findings. Then correct
  the new warnings/unused hypotheses and other lint findings as appropriate,
  check dependent calls and axiom/benchmark integration, and recompile any
  changes; refresh exported locations if necessary. Preserve the verified
  mathematical statements and document any changes to their hypotheses.
- C2 ledger sweep scope=stale after Lean source corrections are compiled
  (57 stale, 6 missing before this checkpoint; no receipts written yet).
  C3 Values Review and D German report remain open. No PR or issue opened.

## 22. C1 — environment lint #31 and correction of unused hypotheses
- Run 53187323958 on `60e7527438a47eb3a85294906985d5f800f626d2`, job
  164704461927: full lake build passed (23043 jobs); lake lint failed.
  The environment linter checked 26895 declarations and 14342 automatically
  generated declarations with 15 linters. Exactly six findings, all
  unusedArguments in PricingFactorSDF; no findings elsewhere.
- Removed the unused probability-measure instance from
  integral_mul_portfolio_eq_zero and integrable_mul_portfolio, and unused
  Fintype instances from IsExcessSDF.covariance_eq, IsExcessSDF.integral_mul_gross
  and isExcessSDF_of_gross with the repository's `omit ... in` convention.
- Removed the unused Rf ≠ 0 parameter from isExcessSDF_pricingKernel and
  propagated the generalization through its dependent variance, least-variance
  and orthogonal-decomposition results and the market least-variance bridge.
  Updated every call site; gave Rf explicitly by name when it is not inferred
  by another argument. Documented that the algebraic identities also hold at
  Rf = 0 under Lean's totalized division, without an economic interpretation.
  The principal equivalences still require Rf ≠ 0 and Rf > 0 respectively;
  no conclusion weakened, no proof replaced with sorry, no nolint added.
- Three Lean files modified: PricingFactorSDF, PricingFactorEquivalence,
  MarketPricingFactor. Static checks passed: doc_standard, source ratchet,
  axiom_audit_gen --check, formalization_yaml --check, 100-character line limit.
  The theorem identifiers and the axiom audit and benchmark entries are
  unchanged. Ledger strict status: 1620 fresh, 57 stale, 6 missing.
- This correction is NOT compiled locally (Lean unavailable). Next: maintainer
  runs lint.yml on the corrected feat/apt-single-pricing-factor. Its build first
  checks all changed and dependent modules (including AxiomAudit). After green,
  export Blueprint from this corrected Lean source using lean-build.yml with
  blueprint=true and appropriate targets; update generated line locations from
  that artifact. Do not treat the old export as current after these edits.
- Then ledger sweep scope=stale, C3 Values Review, D German report. Each step
  is checkpointed here. No PR or issue opened; no CI started by the assistant.

## 23. C1 — lint #32: one cascading unused instance
- Run 53194318907 on `368a18ca7e24bbbdf95d3a0cb73e41659fd006d8`, job
  164726666485: full lake build passed (23043 jobs). All six lint findings
  from run #31 disappeared. The second lint found exactly one new
  unusedArguments error: [IsProbabilityMeasure P] in
  excessArbitrageFree_of_isExcessSDF_pos (PricingFactorSDF.lean).
  The full build log also has the corresponding unusedSectionVars warning.
- The instance was previously used only through the two portfolio-integral
  lemmas generalized in §22. The proof now applies to any measure P, with
  the stated L², pricing and almost-sure strict-positivity conditions.
  Added `omit [IsProbabilityMeasure P] in` before its docstring, without
  changing the result or proof. No explicit call arguments need changing.
  Checked both direct callers: the positive-SDF equivalence still uses the
  probability instance for existence, and the finite-market bridge uses it
  for MemLp.of_discrete and IsSignedSDF.isExcessSDF. Thus no further
  transitive removal is indicated by these call sites.
- The two principal equivalences are unchanged. No nolint, sorry or new axiom.
  Static checks passed. Correction not yet compiled; run a NEW lint workflow
  on the corrected branch. Do not rerun the previous SHA. Following a green
  lint, obtain a fresh Blueprint export and start ledger-sweep.yml scope=stale;
  C3 Values Review and D German report remain open. No PR or issue opened.

## 24. Review corrections resumed (2027-01-02; initial head 49ff15883)
- Exact current feature branch and previous history checked; official Lean 4.36.0 and every
  pinned dependency installed in a separate scratch checkout. Mathlib cache retrieval initiated
  for the transitive imports of the portfolio modules. No toolchain or workflow pins changed.
- Repository-wide caller search on the actual branch found the Ross bridge and curated
  audit; the pinned Mathlib has no covariance_congr. Replaced that invalid reference by a
  direct almost-sure congruence lemma, shared by factor pricing and the reference-portfolio
  results. Used the pinned memLp_congr_ae iff for the Ross L² derivation.
- Moved scaling of portfolio payoffs and pricing weights into PricingFactor; remove the
  artificial dependency of PricingFactorEquivalence on CAPMEquilibrium. Updated the
  benchmark import that previously relied on the transitive re-export.
- Reused the zero-variance/zero-premium equivalence for kernel portfolios, variance_congr
  for the reference portfolio, and sub_moments in both SDF decomposition and uniqueness.
  Removed the unused L² hypothesis in the algebraic SML scale invariance.
- Added an existence-to-beta theorem using the public moment and positivity results.
  Source changes are pending targeted compilation. Exact three-state rational calculations
  checked independently: all supplied means, variances, residual and weights are correct.
- Three read-only values reviewers examining scientific, technical and architecture lenses.
  Review record and final result still pending actual compilation/verification.

## 25. Targeted verification and final review draft (2027-01-02)

- Lean 4.36.0, exact dependency pins: `lake build MathFinLib.Choice.Portfolio.ArbitragePricingTheory MathFinLib.Choice.Portfolio.MarketPricingFactor MathFinLib.Choice.Portfolio.CAPMEquilibrium` completed all 6,558 jobs. No new warnings in the modified library modules. Existing MarketSDF simp warnings are not touched.
- Both expanded example sources elaborated with direct portfolio/PMF imports in temporary
  scratch copies; original source is unchanged apart from the import substitution in the scratch
  copies. No warnings/errors after the final example fixes (exit 0). This does not certify
  the umbrella import, all example dependencies, or the compiled dependency gate.
- `#print axioms` on exists_pricingFactor, exists_pricingFactor_beta, rossPremia_eq_covariance,
  exists_rossPremia_of_excessArbitrageFree, pricingFactor_equivalence, exists_isSML_iff,
  isSML_iff_exists_smul_normalisedKernel, noArbitrage_equivalence,
  excessArbitrageFree_iff_exists_pos_kernel_add, IsExcessSDF.variance_eq_add,
  capm_pricingFactor_of_market_clearing and covariance_congr_ae:
  each only [propext, Classical.choice, Quot.sound]. Regenerated exhaustive audit metadata,
  no generated changes. The full audit has not been built on this revision.
- Source ratchet fixed by removing the artificial CAPM dependency; no baseline relaxation.
  Strict ledger: fresh 1638, stale 45, missing 0; old receipts have not been fabricated or reused.
- Full history fetched. Merge-base 2ded8a731433310ec04f1b3f7fa8bda52c298f8f;
  upstream/main d3e38c603 is 1,106 commits ahead of the common history, with 50 unique
  feature-side commits before this checkpoint. The dry merge reports eight conflicts:
  MathFinLib/AxiomAuditGen.lean, Palomar/{ADEH,FTAP,MartingaleRepresentation}/formalization.yaml,
  README.md, docs/{blueprint.md,blueprint_nodes.json}, formalization.yaml. No merge or edits
  to unrelated upstream contributions were made. A separately verified integration and fresh
  generated artifacts are required before the actual submission.

### Draft Values Review — corpus 1683 — traded covariance pricing across Ross, SDF and CAPM

All three full original reports on 9c8783f were made available to the corresponding
independent read-only reviewers; the scientific, technical and architecture reviewers
read the complete reports and re-inspected the current sources. The panel was split
according to the repository protocol. This is a draft for maintainer adjudication,
not a completed review-log entry with fabricated issue links.

| Lens | Exemplar | Problem and executed upgrade / evidence | Next gradient |
|---|---|---|---|
| Inspired math quality | range = orthogonal complement of covariance kernel | PricingFactor.exists_isPricingWeights_iff and new exists_pricingFactor_beta show existence, uniqueness and positive variance under nonzero premia; targeted build and axioms | projection formulation |
| Mathlib/BrownianMotion coherence | MemLp and covariance API | derive return L² from factor L² and a.s. identity with memLp_congr_ae; covariance congruence using pinned Mathlib API; actual target build | evaluate whether the congruence helper belongs upstream |
| Zero slop | IsExcessSDF.sub_moments | shared residual/uniqueness moments, weaker scaling and kernel assumptions; removed redundant CAPM import, target build and ratchet check | share remaining a.s. constant portfolio helper and shorten integrable_mul_portfolio if worthwhile |
| Architectural ingenuity | NoArbitrageDuality / PricingFactor / PricingFactorSDF / PricingFactorEquivalence | scaled tangent direction and covariance congruence in lower layers; CAPM identification stays in CAPMEquilibrium; target build | reuse generic tangent proof in CAPM_from_market_equilibrium and generic market bridge in MarketSharpeBound |
| First principles | no arbitrage implies ZVZP, not its converse | explicit Bernoulli and three-state examples distinguish signed, nonnegative and strictly positive kernels, singular example derives Ross premia and factor uniqueness; example elaboration | direct density construction for a prescribed positive SDF (existing FTAP constructs a suitable law) |
| Idiomatic register | public finite-asset L² statements with a.s. equality | fixed invalid pinned API, removed unused instance and unnecessary hX; proof of covariance congruence uses integral_congr_ae; targeted compilation | full environment lint and remaining redundant internal proof contractions |
| Concept clarity | G in the traded span, not a one-factor return model | report/PR scope distinguish arbitrary reference from SML, positive variance, signed vs positive SDF, Ross factor count; application theorem sources inspected | clarify totalized gross return and rf=0 cases in remaining pre-existing prose |
| Beautiful/elegant math | affine solution space and orthogonal square decomposition | reuse kernel uniqueness, variance_congr, sub_moments, and examples with exact residual; target build and axiom checks | general Hilbert-space projection and complete parameterization of permissible Ross premia |

Public-use source checks: SinglePricingFactor.lean invokes the six benchmark theorem
families, has singular and explicit signed/positive-kernel applications and a Ross bridge.
TwoInvestorCAPM.sample_pricing_factor calls the market-clearing identification theorem.
The direct-import example elaborations establish mathematical application correctness;
compiled umbrella dependency check is still needed. Additional direct Ross existence
and gross-return beta corollary are optional follow-ups, not new mathematical assumptions.

Ranked prospective backlog / issue drafts (not published):
1. **Shared finite-portfolio proof contractions.** Share the a.s. constancy helper,
   replace repeated tangency algebra and residual proof boilerplate by existing public lemmas;
   owner: next portfolio maintenance session.
2. **Hilbert projection and full covariance-factor/Ross-premia parameterization.**
   Generalize finite covariance linear algebra only where it improves the public API;
   owner: follow-up mathematical development.
3. **Positive SDF to its own equivalent centring law.** Derive directly using the
   density and normalization, and relate it to existing finite-vector FTAP;
   owner: follow-up FTAP development.
4. **Market bridges and compiled application coverage.** Reuse the generic signed
   SDF minimum-variance bridge in the frontier and check public dependencies on the
   full build; owner: integration session.
Existing upstream issues found by query APT / pricing factor / Hansen-Jagannathan:
#71, #450, #458, all closed; none verified as an open issue covering these drafts.
Do not invent outcome tags or publish upstream issues without authorization.
The canonical review entry requires maintainer adjudication and linked backlog;
therefore leave `docs/values-review.md` untouched until that procedural step is possible.

German report: APT_REPORT_DE.md. English submission draft: PR_DRAFT.md.
No PR or upstream issue was opened.

## 26. Upstream integration resumed (2027-01-02)

- Preserved the original feature tip `ba10573b523232af0008239a764e4ebbbd9af0cb` in
  the local checkpoint `apt-pre-integration-checkpoint`. Merged the fetched `upstream/main`
  snapshot `d3e38c603` without rewriting feature history. All eight conflicts resolved:
  README counts, regenerated exhaustive audit and four formalization manifests; the prior
  six exported feature nodes are combined provisionally with the upstream blueprint, then
  rendered. The Blueprint export is **not** fresh: it must be replaced with output of
  `lake exe blueprint_export MathFinLib.Blueprint` for the integrated source.
- Reconciled the verification ledger from the upstream receipts and six genuine feature-only
  rows. Exact `ledger adopt HEAD upstream/main` recovered nine additional valid receipts;
  `ledger status --strict`: 1691 fresh, 57 stale, 0 missing (1748 entries). No receipts
  fabricated or rehashed. `formalization_yaml --check` and `axiom_audit_gen --check` pass.
- The staged change versus upstream is confined to the APT contribution and its metadata;
  none of the unrelated upstream modifications were replaced. README scope now explicitly
  separates the nonzero and positive riskless gross return assumptions.
- Full verification and final blueprint export are still pending. The local GitHub CLI
  has no authenticated account; use the authorized GitHub connection or a user-authorized
  CI dispatch. No PR or upstream issue opened; the prior review draft needs maintainer
  adjudication and linked backlog.

## 27. Integrated revision published and verification started (2027-01-02)

- Remote feature tip `7464a52982f92bbe88cef9f375ca608e0d17805e`, parents
  `ba10573b523232af0008239a764e4ebbbd9af0cb` and `d3e38c603e10d079c1f6f53d51f34116cf25231a`.
  GitHub connector published the exact local tree `fbbc6a1b2693f6bc2d87c95f950890c7ddc6351a`;
  the remote commit is authored and committed by andreasloe. Local feature branch is synchronized
  to the remote. Local `apt-local-integration-copy` preserves the equivalent original merge commit.
- Integrated target build succeeded: 6,560 Lake jobs, `ArbitragePricingTheory`, `MarketPricingFactor`,
  `CAPMEquilibrium` and all their dependencies; upstream-only warnings remain. Targeted host gates
  (attribution, values, architecture, blueprint, generated claims, formalization YAML, ratchet,
  ledger) 112 passed, 1 skipped. Full host test lane and integrated axiom checks in progress.
- GitHub Actions for the EXACT remote revision: full default lake build with `blueprint=true`,
  `index=true` (includes lint), [Run 34](https://github.com/andreasloe/formal-mathfin/actions/runs/53302331118);
  `ledger-sweep.yml`, `scope=stale`, [Run 29](https://github.com/andreasloe/formal-mathfin/actions/runs/53302508852).
  Both confirmed via GitHub workflow-dispatch lookup for this SHA. At dispatch, both in progress.
- Keep remote head unchanged while these jobs run. On success, download exact revision's
  `blueprint-nodes`, `branch-index` and `ledger-fragment-build` artifacts. Render blueprint, replay
  `ledger merge-fragments --scope stale` on exact checked-out SHA, run strict ledger status,
  compiled worked-application gate and public API/ratchet comparisons; check any failing jobs.
  Then commit generated artifacts and the updated worklog/report/draft, verify resulting final head.
- This local worklog append is intentionally not pushed until the artifacts are collected, so
  the active CI run hashes remain aligned with the published feature tip. No PR or issue opened.
- Integrated axiom run returned exit 0: all 12 named checks list exactly `propext`,
  `Classical.choice`, `Quot.sound` (integration-axioms.log). Both direct-import example rechecks
  returned exit 0; source differences are exclusively the five direct imports replacing the umbrella.
- Full pytest discovery (without compiled build environment): 602 passed, 5 skipped, 1 pytest
  plugin deprecation warning. The canonical `-m 'not compiled' --strict-skips` lane was started
  separately to ensure that no unexpected host skips remain. Compiled lane still requires index/build.
- Prior commit `ba10573b5` has a confirmed successful GitHub Run 33, both `lake build` and
  blueprint export passed (53274525431, artifact 18457789154); not evidence for the integrated revision.
- Exact upstream base `d3e38c603` rechecked against current main. Its canonical build run 53240003699
  succeeded; declaration index artifact 18443247853 downloaded and unpacked under
  `../ci-artifacts/upstream` (includes api-index.json, decl-index.json, examples-index.json,
  frontier-index.json), ready for exact public API and ratchet comparison.
- All six blueprint theorem families have direct named proof clients in SinglePricingFactor:
  lines 145/423, 350, 348, 189, 538, 474/524 respectively. TwoInvestorCAPM line 232 directly
  uses `capm_pricingFactor_of_market_clearing`. The PR draft checklist was expanded locally to match
  the current upstream template; do not mark the compiled checks complete until artifacts arrive.
- The canonical host lane `pytest tests/ -q -m 'not compiled' --strict-skips` passed:
  **602 passed, 5 deselected, 0 skipped**, one pre-existing pytest plugin deprecation warning.
- Compiled the actual upstream public API index tool locally and indexed
  `MathFinLib.Choice.Portfolio.NoArbitrageDuality` on `7464a52982`. Both the upstream
  and integrated type fingerprints for `MathFinLib.ExactFactorNoArbitrage` are
  `14264985947898884654`, legacy hash `1878057079`. The defining module moved from
  `ArbitragePricingTheory` to `NoArbitrageDuality`; added the precise transition in
  `docs/api-changes.toml` to the pending documentation checkpoint. Existing imports are
  preserved through public re-export. Full API comparison still requires the umbrella index.
- Added missing AI-assistance provenance disclosures for the six APT benchmark entries; the
  earlier model versions cannot be verified and are explicitly not guessed. Clarified
  algebraic tangency vs. market equilibrium in the benchmark scope. No snippet bytes, Lean
  code or pins changed; strict ledger remains 1691 fresh, 57 stale, 0 missing and both
  generated-file freshness checks pass. These changes and the expanded PR checklist / updated
  report are prepared in a local checkpoint, to combine with the true workflow artifacts.
  They must not be used to imply that the current final-revision checks have finished.


### Post-build verification and local architecture follow-up (2027-01-02)

- Run 34, 53302331118, completed successfully for `7464a52982`: total build,
  lint, blueprint export and branch declaration/API/example/frontier indexes.
  Downloaded the exact revision's artifacts 18468669751 and 18468623532 into
  `../ci-artifacts/integrated/`; imported the genuine 945-node blueprint and rendered
  the graph. The public API check against the upstream d3e38c603 index passed
  (27,181 old declarations, 103 added, 2,174 old import paths and 5 added); the
  compiled downstream check, landmark/consumer requirement and declaration/frontier
  index checks completed successfully. Logs are `../integrated-*.log`.
- The compiled-index ratchet did not pass on this exact revision: one unclassified
  pricing-vocabulary name, `MathFinLib.ZeroVarianceZeroPremium`, and
  `chain_beyond_r3_indexed_permille` = 182 > 181. All 19 new out-of-reach theorems
  were identified; there was no change from within to outside three hops among
  the existing theorems. Exact base: 1,583/8,723; exact integrated: 1,602/8,814.
- Local follow-up (not pushed while ledger Run 29 is active): explicitly classify
  the existence predicate as a pricing condition; extract four reusable mathematical
  facts (`integral_portfolio_eq`, `isSymm_covariance`, `sum_smul_smul`,
  `covariance_congr_ae`) into `Probability/Analysis/FiniteFamilyMoments.lean`.
  Preserve the name, statement, proof, public re-export and all original call sites.
  No ratchet baseline, test or gate changed. The new module and all affected APT/CAPM
  targets built successfully (6,562 jobs; upstream-only warnings).
- Exact locally compiled NEW-module index `../ci-artifacts/finite-family-moments-index.json`
  compared against Run 34: identical type strings, type hashes, statement dependencies
  and proof dependencies for all four declarations. Combining those four actual new
  declarations with the prior exact full index gives 1,598/8,810, or 181 per mille.
  Applying the explicit role to the old exact inventory yields no unclassified names.
  This is a targeted diagnostic, not a new complete umbrella declaration-index check.
- Strict ledger status on the local follow-up remains 1,691 fresh, 57 stale, 0 missing.
  A moved definition changes the source dependency hashes of affected benchmarks even
  where the Lean type is unchanged; do not silently reuse the old ledger receipts.
  Wait for Run 29, merge receipts on their exact input revision, then reconcile the
  follow-up and verify only entries whose current receipts no longer match. Re-export
  the blueprint from the final source and rerun full compiled verification including
  ratchet. No PR or upstream issue created, no remote head changes during sweep.

- After the relocation, the architecture, ratchet-source, values and attribution host test selection passed: 32 tests, no failures or skips (one pre-existing pytest plugin deprecation warning).
- Ledger Run 29 completed all four shards; retrieved the merged artifact
  18469782732 (`../ci-artifacts/ledger-integrated/fragment-build.json`).
  In a detached worktree on the exact producer commit `7464a52982`,
  the official merge command validated and merged all 57 rows. Strict status:
  1,748 fresh, 0 stale, 0 missing. Receipt-only commit `f957d16cc`.
  Cherry-picked that receipt commit into the local preparation branch
  (`499bacfb4`). Exact before/after plan comparison
  (`../ledger-original-plan.json` and `../ledger-final-local-plan.json`)
  showed 46 affected input hashes, 11 identical. The new strict status is
  1,702 fresh, 46 stale, 0 missing; no old receipt was rewritten or relabelled.
  This resolves the original ledger sweep; the follow-up must re-verify only
  those 46 inputs and obtain a fresh compiled umbrella index.
