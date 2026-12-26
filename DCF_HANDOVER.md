# DCF Continuous-Time Handover

## 1. Repository and Git state

- Repository: `/root/mathfinlib`
- Remote: `andreasloe/formal-mathfin`
- Branch: `feat/dcf-continuous`
- Local HEAD: `55d67b591cf4993656bc82c7d0d79b0e9d6d9884`
- Local HEAD subject: `Record verified GBM payout regularity status`
- Local parent: `e1e33dbe9bc8ffdd182974e82aa18b806367fc89`
- Remote tip from the latest fetch: `65cd2038dbff4406db37ddfbfc9ef442a30d`
- Remote tip subject: `Record merged-branch verification blocker`
- Branch relationship: local is 1 commit ahead and 691 commits behind the fetched remote merge tip.
- The remote tip includes upstream merge `c21ff3b28bc9db8e067fe3253b2b4da2fd4ad892`.
- Worktrees:
  - `/root/mathfinlib`: branch `feat/dcf-continuous`, HEAD `55d67b591`.
  - `/tmp/mathfinlib-dcf-documentation`: detached HEAD `65cd2038d`, synchronized to pushed remote tip.
- Filesystem: 19 GB total, 18 GB used, 165 MB available.
- Inodes: 24% used.
- No uncommitted source changes were present when this handover was created.

## 2. Last successfully verified state

- Last successfully verified code commit: `e1e33dbe9bc8ffdd182974e82aa18b806367fc89`
- Successful workflow: `51774793727`
- Workflow name: `Continuous DCF research check`
- Repository: `andreasloe/formal-mathfin`
- Ref: `feat/dcf-continuous`
- Head SHA: `e1e33dbe9bc8ffdd182974e82aa18b806367fc89`
- Result: success
- Verification scope: all eight continuous DCF Lean files and their axiom reports.
- Axiom reports: all 74 reports depend only on `propext`, `Classical.choice`, and `Quot.sound`.
- The later upstream merge at `c21ff3b28` is not verified.
- Failed merged-branch run: `51776118067`
- Failure site: the pricing-import build, before the eight DCF files were checked.
- Exact blocker: `MathFinLib/Probability/Brownian/Ito/ItoFormulaGBM.lean` and its import `MathFinLib/Probability/Brownian/Ito/ItoFormulaItoProcess.lean` were deleted in the merge.

## 3. Current work package

This handover package establishes persistent recovery and protocol state only.

No new mathematical proof, Lean implementation, dependency restoration, full build, or CI operation is part of this package.

## 4. Exact Lean declarations and hypotheses

### General martingale equivalence

`stopped_discounted_gains_iff_reinvested_wealth` in
`FiniteLiquidation.lean:521` has hypotheses:

- adapted discounted value and cumulative-payment processes up to `T`;
- integrability of discounted value and cumulative payments;
- cumulative-payment increments on `[s,u]`;
- interval-flow integrability;
- `hFubini`: conditional expectation exchanges with the deterministic time integral;
- `hcondCont`: continuous version of the conditional discounted value;
- `hFlowCond`: the conditional flow equals
  `∫ d * exp(-d*(z-s)) * exp(-a*(s-t?)?) * V_s dz`.

Conclusion:

```lean
IsEMM F P
  (fun u ω => Real.exp (-a * (u : ℝ)) * V u ω + A u ω) T Q ↔
Martingale
  (fun u : ℝ≥0 =>
    fun ω => Real.exp (-(a-d)*((min u T : ℝ≥0):ℝ))*V(min u T)ω) F Q
```

The exact source signature is the authoritative statement.

### Common-market finite-liquidation theorem

`finite_liquidation_from_gains_nnreal` in `FiniteLiquidation.lean:1045`
assumes:

- common `P` and `Q` on `F`;
- `hQmarket`: `IsEMM` for both levered and unlevered discounted gains;
- unlevered cumulative-payment representation;
- adapted and integrable unlevered value;
- adapted and integrable unlevered payments;
- pathwise flow integrability;
- integrated-flow Q-integrability;
- conditional payout-flow Fubini;
- continuous conditional Q versions;
- levered cumulative-payment representation with `τ*r*l`;
- levered path, integrability, and conditional-Fubini hypotheses;
- P-side and Q-side conditional-value versions;
- common terminal equality `L T = V T` under `Q`;
- real-time fixed-date regularity hypotheses.

The full exact signature is in `FiniteLiquidation.lean:1045`.

### Continuous-coefficient Brownian regularity declarations

`gbmValue_flow_path`, `ConstantCoefficientP.lean:57`:

- assumes `∀ω, Continuous (fun t : ℝ≥0 => X t ω)`;
- conclusion: each payoff interval is `IntervalIntegrable`.

`gbmValue_flow_joint`, `ConstantCoefficientP.lean:73`:

- assumes measurable sections `∀t, Measurable (X t)` and continuous paths;
- conclusion: the discounted payout is jointly measurable on `Ω × ℝ`.

`gbmValue_payments_adapted`, `ConstantCoefficientP.lean:85`:

- assumes strong adaptedness and continuous paths;
- conclusion: cumulative discounted payouts are strongly measurable in `F t`.

`gbmValue_abs_moment_of_martingale`, `ConstantCoefficientP.lean:115`:

```lean
theorem gbmValue_abs_moment_of_martingale
    {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (V₀ μ σ ρ : ℝ) {T s : ℝ≥0} (hs : s ≤ T)
    (hX0 : ∀ᵐ ω ∂Q, X 0 ω = 0)
    (hM : Martingale
      (fun u : ℝ≥0 => fun ω =>
        Real.exp (-ρ * ((min u T : ℝ≥0):ℝ)) *
        gbmValue 1 μ σ X (min u T) ω) F Q) :
    (∫ ω, |gbmValue V₀ μ σ X s ω| ∂Q) =
      |V₀| * Real.exp (ρ * (s : ℝ))
```

`gbmValue_integrable_of_martingale`, `ConstantCoefficientP.lean:153`:

- derives integrability of signed `gbmValue V₀ μ σ X s` from the stopped unit-value discounted martingale.

`gbmValue_flow_integrable_prod`, `ConstantCoefficientP.lean:179`:

- assumptions include continuous paths, measurable sections, finite-horizon value integrability, and the absolute-moment formula;
- conclusion: payout on the product space is integrable with respect to `Q.prod (volume.restrict Ioc)`.

`gbmValue_flow_integrable_of_martingale`, `ConstantCoefficientP.lean:221`:

- derives Q-integrability of each finite-horizon interval payout from the unit-value discounted martingale.

`gbmValue_flow_abs_integral`, `ConstantCoefficientP.lean:245`:

```lean
theorem gbmValue_flow_abs_integral
    {Ω : Type*} {m : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (V₀ μ σ d r : ℝ) (T : ℝ≥0)
    (hXm : ∀ t, Measurable (X t))
    (hXc : ∀ ω, Continuous fun t => X t ω)
    (hX0 : ∀ᵐ ω ∂Q, X 0 ω = 0)
    (hM : Martingale
      (fun u : ℝ≥0 => fun ω =>
        Real.exp (-(r-d)*((min u T : ℝ≥0):ℝ)) *
        gbmValue 1 μ σ X (min u T) ω) F Q) :
    (∫ ω, (∫ z in (0 : ℝ)..(T : ℝ),
      |Real.exp (-r*z) *
        (d * gbmValue V₀ μ σ X z.toNNReal ω)|) ∂Q) =
    |d| * |V₀| *
      ∫ z in (0 : ℝ)..(T : ℝ), Real.exp (-d*z)
```

`gbmValue_abs_moment_Q_nonneg`, `ConstantCoefficientP.lean:405`:

- applies the absolute-moment theorem to the Girsanov-constructed Q;
- permits arbitrary signed `V₀`;
- conclusion:
  `E^Q |V_s| = |V₀| exp((r-d)s)`.

`gbmValue_discounted_gains_isEMM_Q_of_continuous_paths`,
`ConstantCoefficientP.lean:577`:

- assumes P, filtration, pre-Brownian Brownian class, continuous paths, GBM coefficients, hσ, finite T, and explicit Girsanov measure Q;
- assumes cumulative-payment representation;
- assumes `hQflowCond`, the conditional payout-flow identity;
- derives adaptedness and integrability of cumulative payouts and interval payouts;
- conclusion: stopped discounted unlevered gains are IsEMM relative to P/Q;
- does not claim a levered EMM or common EMM.

The exact signature is authoritative in `ConstantCoefficientP.lean:577`.

## 5. Source files and existing declarations

- `MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean`
- `MathFinLib/Pricing/DCF/Continuous/FiniteLiquidation.lean`
- `MathFinLib/Pricing/DCF/Continuous/ConditionalPayments.lean`
- `MathFinLib/Pricing/DCF/Continuous/README.md`
- `MathFinLib/Pricing/DCF/Continuous/PR_DRAFT.md`
- `.github/workflows/dcf-continuous.yml`
- Existing reusable declarations include `Filtration`, `IsEMM`, `Martingale`, `gains`, `uplift`, `conditional_payment_integral`, `discountedGBM_isMartingale`, `bs_discounted_isEMM`, `gbmValue_reinvested_martingale_Q_nonneg`, and `discounted_price_nnreal`.

## 6. Mathematical proof strategy

For payout/G-path integrability:

1. Use continuous paths and measurable sections to prove joint measurability.
2. Use continuity in real time to prove interval integrability.
3. Stop the Brownian process at time `t` to prove cumulative-payment adaptedness.
4. Use the existing stopped unit-value Q martingale and `X₀=0` Q-a.e. to derive:
   `E^Q |V_s| = |V₀| exp((r-d)s)`.
5. Use Tonelli/Fubini-type product integrability to derive:
   `E^Q ∫₀ᵀ |exp(-rs)dV_s| ds = |d||V₀|∫₀ᵀ exp(-ds)ds`.
6. Derive interval-flow integrability and cumulative-payment integrability.

The remaining conditional-payout step is:

```math
E^Q[∫_s^u exp(-rz)dV_z dz | F_s]
= ∫_s^u d exp(-d(z-s)) exp(-r s)V_s dz.
```

Mathematically, this should follow from:

```math
E^Q[ exp(-rz)V_z | F_s]
= exp(-d(z-s)) exp(-rs)V_s
```

combined with conditional Fubini and restricted-product integrability.

## 7. Completed proof steps and verification

- Continuous payout path integrability: implemented and CI-verified.
- Joint payout measurability: implemented and CI-verified.
- Cumulative payout adaptedness: implemented and CI-verified.
- Signed-initial-value absolute moment: implemented and CI-verified.
- Girsanov-measure absolute moment: implemented and CI-verified.
- Q value and interval-flow integrability: implemented and CI-verified.
- Exact absolute discounted-payout integral formula: implemented and CI-verified.
- All 74 axiom reports from the successful run contain only the standard axioms.
- Local scratch proofs exist only in `/tmp/mathfinlib-dcf-olean` and are not the basis for the verified CI result.

## 8. Remaining proof obligations

The only main constant-coefficient Brownian obstruction reported for the gains theorem is conditional payout Fubini:

```lean
hQflowCond : ∀ s u, s ≤ u → u ≤ T →
  Q[(fun ω => ∫ z in (s : ℝ)..(u : ℝ),
    Real.exp (-r * z) *
      (d * gbmValue V₀ μ σ X z.toNNReal ω)) | 𝓕 s] =ᵐ[Q]
  fun ω => ∫ z in (s : ℝ)..(u : ℝ),
    d * (Real.exp (-d * (z - (s : ℝ))) *
      (Real.exp (-r * (s : ℝ)) * gbmValue V₀ μ σ X s ω))
```

Exact supporting obligations:

- conditional version of `E^Q[V_z | F_s] = exp((r-d)(z-s)) V_s`;
- restricted-product integrability on `(Q.restrict A).prod (volume.restrict [s,u])`;
- measurability of the integrated conditional-payout version;
- integrability of the conditional integrated quantity;
- suitable conditional-Fubini swap;
- continuous conditional payout version where required by the general equivalence theorem.

The general common-market theorem also retains independent market, levered-payment, terminal, conditional-version, and fixed-date regularity hypotheses.

The upstream merge failure must be resolved before the merged branch can be CI-verified.

## 9. Relevant library lemmas already identified

- `MeasureTheory.integrable_prod_iff'`
- `MeasureTheory.Integrable.integral_prod_left`
- `MeasureTheory.integral_integral_swap`
- `MeasureTheory.Martingale.condExp_ae_eq`
- `MeasureTheory.Martingale.setIntegral_eq`
- `MeasureTheory.Martingale.integrable`
- `MeasureTheory.ae_restrict_mem`
- `continuous_real_toNNReal`
- `measurable_uncurry_of_continuous_of_measurable`
- `IntervalIntegrable`
- `ProbabilityTheory.IsPreBrownianReal.eval_zero_ae_eq_zero`
- `conditional_payment_integral`
- `discounted_gains_reinvested_martingale`
- `reinvested_martingale_discounted_gains_emm`
- `stopped_discounted_gains_iff_reinvested_wealth`

## 10. Failed approaches

- The absolute-moment proof cannot assume `V₀ > 0`; the implemented proof scales a unit-initial-value martingale and handles signed `V₀` through absolute value.
- Continuity cannot be inferred from `IsFilteredPreBrownian`; that class supplies adaptedness and Brownian laws but not an explicit continuous-path condition.
- The continuous modification supplied by Mathlib cannot be substituted inside original path integrals without a justified modification identity.
- No substantial general-purpose extension was added.
- No conditional-Fubini proof was completed or claimed.

## 11. Smallest next actionable step

Before another proof package, a future assistant should inspect the exact
`conditional_payment_integral` signature and the exact conditional mean
identity already supplied by the constructed Q. The first implementation
step would be to formulate eventwise product integrability for the
`Q.restrict A` measure and apply existing conditional-Fubini infrastructure.
It should not proceed to levered drift, WACC, APV, FTE or time-dependent work.

## 12. Uncommitted changes and unresolved Git divergence

- This handover file is the only pending work-package change at creation time.
- Main worktree HEAD: `55d67b591`.
- Pushed remote tip: `65cd2038d`.
- The remote merge is unrelated to this handover and must not be force-resolved.
- Do not rewrite remote history or open a PR.
- The handover file should be preserved in the working branch before any future package.

## 13. Work package 0 — repository and verification status (2026-12-25)

This section is the result of a read-only investigation. No dependency,
source, merge, rebase, force-push, build, or CI operation was performed.

### 13.1 Current local and remote HEAD

- Original/local checkout HEAD:
  `55d67b591cf4993656bc82c7d0d79b0e9d6d9884`
- Local HEAD subject:
  `Record verified GBM payout regularity status`
- Fetched remote branch:
  `origin/feat/dcf-continuous`
- Remote HEAD:
  `65cd2038dbff4406db37ddfb82f55dbef442a30d`
- Remote HEAD subject:
  `Record merged-branch verification blocker`
- Merge-base with local HEAD and remote HEAD:
  `e1e33dbe9bc8ffdd182974e82aa18b806367fc89`
- Exact divergence in `HEAD...origin/feat/dcf-continuous`:
  `1 commit ahead, 691 commits behind`.
- The sparse worktree at `/tmp/mathfinlib-dcf-documentation` is detached at
  remote HEAD `65cd2038d`.
- The original worktree at `/root/mathfinlib` remains at local HEAD
  `55d67b591`.

### 13.2 Divergence between worktrees

- Original checkout: local handover/documentation commit
  `55d67b591` only, which is not the sparse worktree tip.
- Sparse worktree: remote merge tip plus documentation integration commits,
  at `65cd2038d`.
- Merge-base: `e1e33dbe9`.
- The remote merge containing the upstream changes is
  `c21ff3b28bc9db8e067fe3253b2b4da2fd4ad892`.
- The divergence is real Git history divergence, not a worktree-only
  difference: the original checkout has one post-verified commit and the
  remote has 691 commits in the opposite direction since the merge-base.

### 13.3 Removal classification

The removals were intentional deletions, not renames or moves.

- Deletion commit:
  `7a8c4e464a2be9758b767cc893812d23464f705a`
- Parent commit:
  `0ad1db4a697afa602f8649e7c031dcc8b9532a5d`
- Commit title:
  `State Itô's formula once, on the general theory, and delete the formulas for one Brownian motion on its own filtration`
- Deleted file:
  `MathFinLib/Probability/Brownian/Ito/ItoFormulaGBM.lean`
- Deleted file:
  `MathFinLib/Probability/Brownian/Ito/ItoFormulaItoProcess.lean`
- Classification: both are removed in one intentional upstream commit and
  are not moved to same-name replacement paths.
- Commit `7a8c4e464` is an ancestor of both
  `c21ff3b28` and `origin/feat/dcf-continuous`.
- The commit adds general filtered-Ito infrastructure and deletes many
  old filtered/GBM/Itô modules, so this is a broad consolidation rather
  than a two-file rename.

The old `ItoFormulaGBM.lean` exported:

- `ito_formula_expBrownian`
- `ito_formula_gbm`
- `discountedGBM_eq_itoIntegral`

The old `ItoFormulaItoProcess.lean` exported:

- `ito_formula_itoProcess`

The remote does not preserve `ito_formula_gbm` under that name.

Relevant replacement declarations at the remote tip are in:

- `MathFinLib/Probability/Brownian/Ito/Filtered/LocalItoFormulaScalar.lean`
  - `ito_formula_brownian_localItoMod`
  - `ito_formula_brownian_contDiff`
  - `ito_formula_brownian_itoProcessCLM`
- `MathFinLib/Probability/Brownian/Ito/Filtered/CommonItoFormula.lean`
  - `ito_formula`
- `MathFinLib/Probability/Brownian/Ito/Filtered/CommonItoLocal.lean`
  - `ito_formula_localised`
- `MathFinLib/Probability/Brownian/Ito/Filtered/CommonItoTime.lean`
  - `ito_formula_at`
  - `ito_formula_all`
  - `ito_formula_random_time`
  - `ito_formula_stopped`

### 13.4 DCF and CI dependencies

Current remote references to the deleted module names are:

- `MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean:9`

  ```lean
  import MathFinLib.Probability.Brownian.Ito.ItoFormulaGBM
  ```

  The same remote file later refers to `ito_formula_gbm` in
  `gbmValue_relative_drift`.

- `.github/workflows/dcf-continuous.yml:28`

  ```yaml
  run: lake build MathFinLib.Pricing.ContinuousMarket MathFinLib.Init MathFinLib.Pricing.FTAP.ContinuousFTAP MathFinLib.Pricing.Girsanov MathFinLib.Probability.Brownian.Ito.ItoFormulaGBM
  ```

  This target does not exist at the remote tip.

In the remote-tip source and workflow search, no additional remaining
references to `ItoFormulaGBM` or `ItoFormulaItoProcess` were found.
This means the direct DCF and CI migration is limited to one import,
one DCF auxiliary proof, and one workflow build target. Other upstream
files may have been changed as part of the broad consolidation, but they
are outside the DCF package and were not modified for this investigation.

### 13.5 Smallest proposed resolution

Preferred resolution: migrate the DCF code to the replacement general
filtered-Ito API. Do not restore the deleted one-Brownian modules merely
as compatibility files.

Proposed changed files:

1. `MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean`
   - replace the deleted import with:
     `import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar`
   - in `gbmValue_relative_drift`, replace `ito_formula_gbm` with an
     instantiation of `ito_formula_brownian_itoProcessCLM`
     for
     `f(t,x) = V₀ exp((μ-σ²/2)t+σx)`.
   - adapt the resulting stochastic-integral representation to the exact
     output form currently used by `gbmValue_relative_drift`.
   - preserve `gbmValue_relative_drift` if downstream declarations rely on
     that exact theorem; do not silently delete the declaration.

2. `.github/workflows/dcf-continuous.yml`
   - remove `MathFinLib.Probability.Brownian.Ito.ItoFormulaGBM` from the
     pricing-import build command.
   - optionally replace it with the exact replacement module that hosts
     the migrated declaration, once that import is known to be sufficient;
     this should be decided only after source migration.

3. No revert or merge of unrelated upstream development.
   - no merge, rebase, force-push, or restoration of removed files.
   - no change to dependency pins or Lean toolchain.
   - no PR.

Alternative compatibility approach:

- re-add `ItoFormulaGBM.lean` and `ItoFormulaItoProcess.lean` as wrappers
  around the general filtered-Ito API;
- retain the old DCF import and old CI target.

This would make the proof migration smaller but would contradict the
intentional upstream consolidation and would add compatibility modules.
It is not the preferred smallest resolution.

The preferred migration is smaller in repository architecture, but requires
an implementation package to prove or adapt `gbmValue_relative_drift`.
The remaining DCF results do not themselves depend on the deleted theorem
name except through this one auxiliary declaration and import.

## 14. Work package 1 — conditional payout-flow obligation (2026-12-25)

This is a source-inspection and documentation-only package. No Lean source
was edited, and no build, dependency restoration, or CI run was performed.
The target theorem text is identical between local `HEAD` `55d67b591` and
remote `origin/feat/dcf-continuous` `65cd2038d` for:

- `MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean`
- `MathFinLib/Pricing/DCF/Continuous/FiniteLiquidation.lean`
- `MathFinLib/Pricing/DCF/Continuous/ConditionalPayments.lean`

### 14.1 Complete current Lean statement

Source: `MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean:444`.
This is the theorem statement, including every explicit and typeclass
hypothesis and the conclusion; the proof body is omitted.

```lean
theorem gbmValue_discounted_gains_isEMM_Q_nonneg
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [SigmaFiniteFiltration P 𝓕]
    {X : ℝ≥0 → Ω → ℝ} [IsFilteredPreBrownian X 𝓕 P]
    (V₀ μ σ d r : ℝ) (hσ : σ ≠ 0) (T : ℝ≥0)
    (Q : Measure Ω)
    (hQ : Q = P.withDensity fun ω => ENNReal.ofReal
      (Real.exp (-((μ - (r - d)) / σ) * X T ω -
        ((μ - (r - d)) / σ) ^ 2 * (T : ℝ) / 2)))
    (A : ℝ≥0 → Ω → ℝ)
    (hAform : ∀ u ω, A u ω = ∫ z in (0 : ℝ)..(u : ℝ),
      Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω))
    (hAadapt : ∀ s ≤ T, StronglyMeasurable[𝓕 s] (A s))
    (hAint : ∀ s ≤ T, Integrable (A s) Q)
    (hQflowPath : ∀ s u, s ≤ u → u ≤ T → ∀ ω,
      IntervalIntegrable
        (fun z => Real.exp (-r * z) *
          (d * gbmValue V₀ μ σ X z.toNNReal ω)) volume (s : ℝ) (u : ℝ))
    (hQflowInt : ∀ s u, s ≤ u → u ≤ T →
      Integrable (fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω))
        Q)
    (hQflowCond : ∀ s u, s ≤ u → u ≤ T →
      Q[(fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω)) | 𝓕 s] =ᵐ[Q]
      fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        d * (Real.exp (-d * (z - (s : ℝ))) *
          (Real.exp (-r * (s : ℝ)) * gbmValue V₀ μ σ X s ω))) :
    IsEMM 𝓕 P
      (fun u ω => Real.exp (-r * (u : ℝ)) * gbmValue V₀ μ σ X u ω + A u ω)
      T Q
```

### 14.2 Exact remaining conditional payout-flow hypothesis

For each pair of nonnegative-real times `s,u` satisfying `s ≤ u ≤ T`, the
assumption `hQflowCond` is exactly:

```lean
Q[(fun ω => ∫ z in (s : ℝ)..(u : ℝ),
  Real.exp (-r * z) *
    (d * gbmValue V₀ μ σ X z.toNNReal ω)) | 𝓕 s] =ᵐ[Q]
(fun ω => ∫ z in (s : ℝ)..(u : ℝ),
  d * (Real.exp (-d * (z - (s : ℝ))) *
    (Real.exp (-r * (s : ℝ)) * gbmValue V₀ μ σ X s ω)))
```

The left conditional expectation is of an `Ω → ℝ` random variable under
the probability measure `Q`, conditioned on the sigma-algebra `𝓕 s`.
The equality is almost everywhere with respect to `Q`.

In conventional notation, with `V_z = gbmValue V₀ μ σ X z.toNNReal`,
the obligation is

```math
E^Q\!\left[
  \int_s^u e^{-rz}\,d V_z\,dz
  \,\middle|\,\mathcal F_s
\right]
=
\int_s^u d\,e^{-d(z-s)}e^{-rs}V_s\,dz,
\qquad 0\le s\le u\le T,
```

where the left `d` in `d V_z` is the constant payout-yield coefficient,
not a differential. Equivalently, the integrand is `e^{-rz}(d V_z)`.
The RHS is an `Ω → ℝ` random variable determined by the time-`s` value.

### 14.3 Exact process, space, measure and time types

- `Ω : Type*`: outcome space.
- `m : MeasurableSpace Ω`: ambient measurable space.
- `P Q : Measure Ω`: physical and constructed measures on that same space.
- `P` has an `IsProbabilityMeasure` instance in the theorem signature.
- `Q` is explicitly the finite-horizon Girsanov density from `hQ`; the proof
  obtains its probability instance from the EMM result.
- `𝓕 : Filtration ℝ≥0 m`: filtration indexed by nonnegative real time.
- `[SigmaFiniteFiltration P 𝓕]` is assumed.
- `X : ℝ≥0 → Ω → ℝ`: Brownian process, indexed by nonnegative real time;
  `[IsFilteredPreBrownian X 𝓕 P]`.
- `gbmValue V₀ μ σ X : ℝ≥0 → Ω → ℝ`: the same nonnegative-time value
  process on the same outcome space.
- `A : ℝ≥0 → Ω → ℝ`: cumulative discounted payout process.
- `T,s,u : ℝ≥0`. The conditional-flow identity is required for every
  `s ≤ u ≤ T`.
- `z : ℝ`: integration variable for deterministic calculus. The occurrence
  `z.toNNReal` converts nonnegative integration dates to the process index.
- `volume`: Lebesgue measure on `ℝ`.
- Each interval integral is a real `intervalIntegral` on `(s:ℝ)..(u:ℝ)`.
- Conditional expectation syntax
  `Q[f | 𝓕 s]` is `condExp (𝓕 s) Q f`; its type here is
  `Ω → ℝ`.
- The equality notation `=ᵐ[Q]` means equality almost everywhere under `Q`.
- `hQflowPath` assumes pathwise interval integrability of the discounted
  payout integrand.
- `hQflowInt` assumes Q-integrability of the random interval-integral.
- The displayed theorem still accepts `hQflowCond` as an independent
  hypothesis; the result does not derive it.

### 14.4 Results already available for an attempted derivation

1. `gbmValue_reinvested_martingale_Q_nonneg`,
   `ConstantCoefficientP.lean:335`, constructs the same finite-horizon Q.
   It proves:

   ```lean
   Martingale
     (fun u : ℝ≥0 =>
       (uplift (-(fun _ : ℝ => r)) t ((min u T : ℝ≥0) : ℝ) /
        uplift (-(fun _ : ℝ => d)) t ((min u T : ℝ≥0) : ℝ)) •
       gbmValue V₀ μ σ X (min u T))
     𝓕 Q
   ```

   and an `IsEMM` conclusion. At `t=0`, exponent simplification gives the
   stopped reinvested-wealth martingale
   `u ↦ exp(-(r-d)*((min u T):ℝ))*gbmValue ... (min u T)`.

2. `gbmValue_discounted_gains_isEMM_Q_nonneg` itself derives a value-process
   martingale `hM` from that Q result before invoking the general
   `reinvested_martingale_discounted_gains_emm`. For each `s ≤ z ≤ T`, the
   martingale identity available from
   `MeasureTheory.Martingale.condExp_ae_eq` is:

   ```math
   E^Q[e^{-(r-d)z}V_z\mid\mathcal F_s]
     =e^{-(r-d)s}V_s.
   ```

   Pulling out the deterministic scalar `e^{-dz}` using
   `MeasureTheory.condExp_smul` yields the pointwise discounted-flow
   conditional mean:

   ```math
   E^Q[e^{-rz}(dV_z)\mid\mathcal F_s]
     =d\,e^{-d(z-s)}e^{-rs}V_s.
   ```

   This is the pointwise-in-time identity needed as the `hs` premise of
   `conditional_payment_integral`; the conditional integral identity itself
   is not already proved by this pointwise martingale fact.

3. `gbmValue_abs_moment_Q_nonneg`,
   `ConstantCoefficientP.lean:405`, proves for `s ≤ T`:

   ```math
   E^Q[|V_s|]=|V_0|e^{(r-d)s}.
   ```

   It allows signed `V₀`.

4. `gbmValue_flow_joint`, `gbmValue_flow_path`,
   `gbmValue_payments_adapted`, and
   `gbmValue_flow_integrable_of_martingale` establish payout measurability,
   pathwise interval integrability, cumulative-payment adaptedness, and
   Q-integrability of interval payments under the explicit continuous-path
   condition and the Q martingale.

5. `gbmValue_flow_integrable_prod`,
   `ConstantCoefficientP.lean:179`, establishes integrability of the
   discounted payout integrand on the full product
   `Q.prod (volume.restrict (Set.Ioc (s:ℝ) (u:ℝ)))`, given its stated
   absolute-moment and continuity inputs. This is relevant to the
   event-restricted product premise of the generic conditional-integration
   theorem. A proof still has to transfer full-product integrability to
   `(Q.restrict A).prod ν` for every `𝓕 s`-measurable event `A`, and establish
   the corresponding product integrability for the conditional-mean
   integrand.

6. `hQflowInt` is derivable in the continuous-path Brownian corollary from
   `gbmValue_flow_integrable_of_martingale`; it supplies integrability of
   the integrated left-hand payout. It does not by itself establish the
   conditional-flow equality.

### 14.5 Existing conditional-integration API

Source: `MathFinLib/Pricing/DCF/Continuous/ConditionalPayments.lean:23`.
The generic theorem already available is:

```lean
theorem conditional_payment_integral
    {Ω : Type*} {I : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hI : I ≤ m)
    (x p : ℝ → Ω → ℝ)
    (hs : ∀ᵐ s ∂ν, Integrable (x s) Q ∧
      p s =ᵐ[Q] Q[x s | I])
    (hx : Integrable (fun ω => ∫ s, x s ω ∂ν) Q)
    (hp : Integrable (fun ω => ∫ s, p s ω ∂ν) Q)
    (hm : AEStronglyMeasurable[I]
      (fun ω => ∫ s, p s ω ∂ν) Q)
    (hprod : ∀ A, MeasurableSet[I] A →
      Integrable (fun z : Ω × ℝ => x z.2 z.1)
        ((Q.restrict A).prod ν) ∧
      Integrable (fun z : Ω × ℝ => p z.2 z.1)
        ((Q.restrict A).prod ν)) :
    Q[(fun ω => ∫ s, x s ω ∂ν) | I] =ᵐ[Q]
      fun ω => ∫ s, p s ω ∂ν
```

For a fixed `s ≤ u`, the intended specialization is:

```lean
I := 𝓕 s
ν := volume.restrict (Set.Ioc (s : ℝ) (u : ℝ))
x z ω := Real.exp (-r * z) *
  (d * gbmValue V₀ μ σ X z.toNNReal ω)
p z ω := d *
  (Real.exp (-d * (z - (s : ℝ))) *
    (Real.exp (-r * (s : ℝ)) * gbmValue V₀ μ σ X s ω))
```

Since `s ≤ u`, interval integration from `s` to `u` agrees with integration
against `volume.restrict (Set.Ioc (s:ℝ) (u:ℝ))`. This `ν` is finite.
The generic theorem assumes `I ≤ m`, which is supplied by the filtration
property `𝓕 s ≤ m`.

The helper uses eventwise restricted-product Fubini: for every event `A`
measurable in `I`, it swaps the time and probability integrals under
`(Q.restrict A).prod ν`, then uses `setIntegral_condExp`.
Its documentation explicitly states that the measurability of the
integrated conditional version is assumed rather than inferred from
pointwise versions.

The underlying Mathlib theorem used for the swap is
`MeasureTheory.integral_integral_swap` in
`Mathlib/MeasureTheory/Integral/Prod.lean:481`:

```lean
theorem integral_integral_swap ⦃f : α → β → E⦄
    (hf : Integrable (uncurry f) (μ.prod ν)) :
    ∫ x, ∫ y, f x y ∂ν ∂μ =
      ∫ y, ∫ x, f x y ∂μ ∂ν
```

The interval-specific variant immediately below it assumes integrability on
`(volume.restrict (Set.uIoc a b)).prod μ`.
The conditional expectation identity available from a martingale is
`MeasureTheory.Martingale.condExp_ae_eq` in
`Mathlib/Probability/Martingale/Basic.lean:91`. Deterministic scalar
pull-out is `MeasureTheory.condExp_smul` in
`Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean:314`.

### 14.6 Mathematical obligation versus missing library result

The remaining task is a mathematical instantiation/proof obligation:

- obtain the pointwise conditional payout identity for `ν`-almost every
  integration time from the stopped Q reinvested-wealth martingale;
- establish `hx`, `hp`, and `hm` for the chosen conditional-payments
  integrand;
- establish both restricted-product integrability statements for every
  `𝓕 s`-measurable event;
- instantiate `conditional_payment_integral`, then identify its interval
  integrals with the displayed `hQflowCond`.

There is no missing general-purpose conditional-Fubini library theorem:
`conditional_payment_integral` and Mathlib's product integral swap already
provide the required mechanism under explicit hypotheses. No theorem has
yet been supplied that packages the complete GBM-specific instantiation,
and not all its premises have yet been discharged in a formal proof. This
is a missing specialized proof, not evidence that the general Lean library
lacks conditional Fubini.

No attempt to solve this obligation was made in this work package.

## 15. Work package 1 persistence status

- The handover was committed on the original checkout as
  `efe021af510022f114208ead39d5286991c2d3c5`.
- That documentation-only commit was cherry-picked onto the then-current
  remote tip in the sparse worktree as `a6ec02193` and fast-forward-pushed.
- Latest verified remote ref after push:
  `origin/feat/dcf-continuous` → `a6ec02193`.
- No source-code files were changed by work package 1.
- No Lean compile or CI run was performed by work package 1.
- Do not treat the documentation commit as verification of the merged
  branch. The last successful code verification remains `e1e33dbe9` in
  workflow `51774793727`; merged-branch workflow `51776118067` failed before
  checking DCF files because the intentional Itô module deletions described
  in Section 13 remain unresolved for DCF imports and CI configuration.
- The original checkout at `/root/mathfinlib` remains on its divergent
  local branch. The sparse worktree is the pushed remote tip and is clean.

## 16. Permanent upstream preservation constraints

Authoritative upstream was fetched before this work package:

- Upstream repository: `formal-applied-math/mathfinlib`
- Upstream branch: `main`
- Fetched commit: `01eb42bab7bf56bebcf56877094f72120dc58a34`
- DCF branch tip before this documentation update:
  `3585afe893e1edafff3ac8241a7de7e5e5e9e681`
- Merge base: `01eb42bab7bf56bebcf56877094f72120dc58a34`
- Ancestry check: upstream `main` is an ancestor of the DCF branch.
- Divergence at fetch time: branch is 101 commits ahead and 0 commits behind.

The following constraints are permanent for continuous-time DCF work:

1. Fetch current `formal-applied-math/mathfinlib/main` before each new
   development task. Check ancestry of the development branch against the
   fetched main. If upstream is not contained, report the divergence and
   integrate safely before proceeding.
2. Keep continuous-time DCF changes within
   `MathFinLib/Pricing/DCF/Continuous/`, except for explicitly authorized
   integration, documentation, and build files.
3. Do not modify, delete, replace, or revert discrete-time DCF declarations,
   proofs, counterexamples, or documentation without explicit user approval.
   Preserve existing author attribution and documentation.
4. In particular, preserve the recently merged work on P/Q transversality
   and next-payment equivalence, uniform integrability of discounted values,
   bounded likelihood ratios, and exit-tree counterexamples formalized with
   Mathlib conditional expectations.
5. Never resolve conflicts by blindly choosing the local version over
   upstream. Inspect both sides and preserve upstream work.
6. Before every push or proposed pull request, inspect the complete diff
   against the current upstream main and verify that no existing
   discrete-time DCF result has been removed or altered.
7. Do not force-push or create a pull request without explicit user approval.

No source changes were made for this constraints-recording package. These
rules supplement the branch/worktree handling and verification-state notes
above; they do not mark the merged DCF branch as verified.

## 17. Work package 0a — Itô formula migration preparation (2026-12-25)

This is a source-inspection-only package. No mathematical Lean source was
changed, no build or CI was run, and no proof was attempted.

### 17.1 Refs inspected

- Current authoritative upstream `formal-applied-math/mathfinlib/main`:
  `01eb42bab7bf56bebcf56877094f72120dc58a34`
- Current pushed `feat/dcf-continuous` before this documentation update:
  `19033432db0b9c278e1eeed237192004ba955e2a`
- Upstream is an ancestor of the DCF branch: `0` commits behind, `102`
  commits ahead at that branch tip.
- The deleted old theorem was inspected at parent of deletion commit
  `7a8c4e464a2be9758b767cc893812d23464f705a`.
- `origin/main` on the fork was at
  `fddf6a255053c5fe99b3c03f35d20bea0bd52a88`; it is not the authoritative
  upstream ref.
- The full `origin/main...origin/feat/dcf-continuous` diff has 963 changed
  paths. Within `MathFinLib/Pricing/DCF/`, the only changes are 12 added files
  under `Continuous/`; no discrete-time DCF path is added, removed, or
  altered. The sparse documentation worktree is detached at the same commit
  as the remote feature branch.

The current branch continues to reference the deleted module, so it is not
yet build-compatible with the fetched upstream Itô refactor.

### 17.2 Existing `gbmValue_relative_drift` declaration

Source: `MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean:658`
on `feat/dcf-continuous`.

```lean
theorem gbmValue_relative_drift {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P)
    (hXmeas : ∀ t, Measurable (X t))
    (hXcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ X s ω)
    (T : ℝ≥0) (V₀ μ σ : ℝ) :
    ∃ gfx : Lp ℝ 2 (trimMeasureT (μ := P) T (natFiltration hXmeas)),
      (⇑gfx =ᵐ[trimMeasureT (μ := P) T (natFiltration hXmeas)] fun z ↦
        σ * gbmValue V₀ μ σ X z.1 z.2) ∧
      (fun ω ↦ gbmValue V₀ μ σ X T ω - gbmValue V₀ μ σ X 0 ω) =ᵐ[P]
        (fun ω ↦ (itoIntegralCLM hX T hXmeas gfx) ω +
          ∫ s in Set.Ioc 0 T, μ * gbmValue V₀ μ σ X s ω
            ∂ItoIntegralL2.timeMeasure)
```

This statement is currently implemented by calling the removed
`ito_formula_gbm`.

### 17.3 Removed `ito_formula_gbm` statement

Source before deletion:
`MathFinLib/Probability/Brownian/Ito/ItoFormulaGBM.lean:129`.
Its section variables include a probability measure `μ`, a process `B`,
and measurable time sections. The exact result is:

```lean
theorem ito_formula_gbm (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    (T : ℝ≥0) (S₀ m σ : ℝ) :
    ∃ gfx : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      (⇑gfx =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] fun z ↦
        σ * (S₀ * Real.exp
          ((m - σ ^ 2 / 2) * z.1 + σ * B z.1 z.2))) ∧
      (fun ω ↦
        S₀ * Real.exp ((m - σ ^ 2 / 2) * (T : ℝ) + σ * B T ω)
        - S₀ * Real.exp ((m - σ ^ 2 / 2) * (0 : ℝ) + σ * B 0 ω)) =ᵐ[μ]
        (fun ω ↦ (itoIntegralCLM hB T hBmeas gfx) ω
          + ∫ s in Set.Ioc 0 T,
            m * (S₀ * Real.exp
              ((m - σ ^ 2 / 2) * (s : ℝ) + σ * B s ω))
              ∂ItoIntegralL2.timeMeasure)
```

### 17.4 Replacement declaration on authoritative upstream `main`

Source:
`MathFinLib/Probability/Brownian/Ito/Filtered/LocalItoFormulaScalar.lean:220`
at authoritative upstream commit
`01eb42bab7bf56bebcf56877094f72120dc58a34`. Its contextual variables are:

```lean
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
variable {x : Ω → ℝ} {B a σ : ℝ≥0 → Ω → ℝ}
  {f f_t f_x f_xx : ℝ → ℝ → ℝ}
```

The exact theorem signature is:

```lean
theorem ito_formula_brownian_itoProcessCLM
    (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hf_t : ∀ t z,
      HasDerivAt (fun s ↦ f s z) (f_t t z) t)
    (hf_x : ∀ t z,
      HasDerivAt (fun u ↦ f t u) (f_x t z) z)
    (hf_xx : ∀ t z,
      HasDerivAt (fun u ↦ f_x t u) (f_xx t z) z)
    (hfc : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hf_tc : Continuous fun p : ℝ × ℝ ↦ f_t p.1 p.2)
    (hf_xc : Continuous fun p : ℝ × ℝ ↦ f_x p.1 p.2)
    (hf_xxc : Continuous fun p : ℝ × ℝ ↦ f_xx p.1 p.2)
    {C c : ℝ}
    (hgr : ∀ s ≤ T, ∀ x : ℝ,
      |f_x s x| ≤ C * Real.exp (c * |x|)) :
    ∃ gfx : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ),
      (⇑gfx =ᵐ[trimMeasureT (μ := μ) T ℱ] fun z ↦
        f_x z.1 (B z.1 z.2)) ∧
      ∀ t ≤ T,
        (fun ω ↦ f t (B t ω) - f 0 (B 0 ω)) =ᵐ[μ]
        fun ω ↦
          FilteredIto.CommonProcessGeneral.itoProcessCLM
            hB T t gfx ω
          + ∫ s in Set.Ioc 0 t,
              (f_t s (B s ω) + 1 / 2 * f_xx s (B s ω))
              ∂timeMeasure
```

The formula is in namespace `MathFinLib.FilteredIto.CommonIto`. Its Brownian
specialization needs a filtered Brownian motion on a filtration. For the
existing natural filtration, the instance is obtained from the existing
constructor `hX.isFilteredPreBrownian hXmeas`; the continuous-path condition
`hXcont` is already an explicit hypothesis of `gbmValue_relative_drift`.

### 17.5 Mathematical correspondence

Write

```math
\alpha=\mu-\frac{\sigma^2}{2},\qquad
f(t,x)=V_0 e^{\alpha t+\sigma x}.
```

For `B=X`, this gives exactly

```math
f(t,X_t)=V_t^U
=V_0 e^{(\mu-\sigma^2/2)t+\sigma X_t}.
```

The partial derivatives for the replacement theorem are

```math
f_t(t,x)=\alpha f(t,x),\qquad
f_x(t,x)=\sigma f(t,x),\qquad
f_{xx}(t,x)=\sigma^2 f(t,x).
```

Consequently its drift integrand is

```math
f_t+\tfrac12 f_{xx}
=\left(\mu-\tfrac12\sigma^2\right)f
 +\tfrac12\sigma^2f
=\mu f.
```

Its stochastic integrand is `f_x(t,X_t)=σV_t^U`, matching the old result's
`gfx =ᵐ σ * gbmValue ...`. At `t=T`, its value increment is the target
increment in `gbmValue_relative_drift`; `gbmValue_zero` and exponential
algebra identify the endpoint values. The time-integral measure is
`timeMeasure`, which the replacement file imports as
`MathFinLib.ItoIntegralL2.timeMeasure`, matching the old theorem's drift
integral.

The replacement theorem gives the formula for every `t ≤ T`, with an
almost-everywhere equality at each fixed `t`; the existing DCF theorem only
needs the fixed endpoint `T`.

### 17.6 Regularity / growth premises

The L² API in Section 17.4 adds the exponential-growth premise for
`f_x`, which is not an additional economic assumption. For `0 ≤ t ≤ T`, a
valid bound is

```math
|f_x(t,x)|
\le |\sigma V_0|e^{|\alpha|T}e^{|\sigma||x|}.
```

Thus one can choose

```lean
C := |σ * V₀| * Real.exp (|μ - σ ^ 2 / 2| * (T : ℝ))
c := |σ|
```

after proving the elementary exponential bound and coercion facts.

The derivative-existence and continuity hypotheses are deterministic
consequences of differentiability/continuity of `Real.exp` and
multiplication. The existing assumptions already supply a probability
measure, measurable Brownian sections, and continuous paths. The measurable
sections also induce the filtered Brownian instance for
`natFiltration hXmeas`.

### 17.7 Stochastic-integral API adaptation

The replacement formula concludes with
`itoProcessCLM hB T t gfx`, while the old result returns a terminal integral.
Upstream provides the endpoint bridge:

```lean
theorem itoProcessCLM_terminal_eq (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    itoProcessCLM hB T T φ = itoIntegralCLMT hB T φ
```

The current source location is
`MathFinLib/Probability/Brownian/Ito/Filtered/CommonProcessGeneral.lean:200`.
The current terminal integral map is named `itoIntegralCLMT` (not
`itoIntegralCLM`) and is defined in `Filtered/CommonIntegral.lean:167` as a
map from the horizon-trimmed L² integrands to `Lp ℝ 2 μ`. It is not the old
legacy call `itoIntegralCLM hB T hBmeas gfx`. Any migration must update the
terminal integral in `gbmValue_relative_drift` to
`itoIntegralCLMT hB T gfx`, or state the terminal `itoProcessCLM` directly,
and then use the current `itoProcessCLM_terminal_eq`.

### 17.8 Proposed minimal source and workflow changes

Proposed only; not implemented:

1. In `MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean`:
   - replace the deleted `ItoFormulaGBM` import with
     `MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar`;
   - open or qualify the current
     `MathFinLib.FilteredIto.CommonIntegral.itoIntegralCLMT` and
     `MathFinLib.FilteredIto.CommonProcessGeneral.itoProcessCLM` APIs;
   - preserve the theorem name and economic conclusion of
     `gbmValue_relative_drift`, updating only its integral API if required;
   - instantiate `ito_formula_brownian_itoProcessCLM` with the exponential
     `f`, its partial derivatives, and the finite-horizon growth bound;
     specialize at `T` and use `itoProcessCLM_terminal_eq`.
2. In `.github/workflows/dcf-continuous.yml:28`, replace the deleted target
   `MathFinLib.Probability.Brownian.Ito.ItoFormulaGBM` with
   `MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar`.
   This makes the CI prerequisite build the replacement module explicitly.

### 17.9 Unresolved technical points

- No compilation was run, so no part of the migration is verified.
- The GBM integrand must satisfy the theorem's exponential-growth bound.
  The finite-horizon bound in Section 17.6 is mathematically valid; the
  exact Lean proof and coercion details remain unverified.
- The equality of the endpoint process and `itoIntegralCLMT` is available
  via `itoProcessCLM_terminal_eq`; the exact theorem-level rewrites have not
  been checked by compilation.
- This migration is independent of and does not solve the conditional
  payout-flow obligation in Section 14.
- The failed merged-branch CI status described in Section 13 remains
  historical until the source and workflow migration are implemented and a
  later workflow succeeds.

### 17.10 Fork-only newer Brownian formula (not authoritative upstream)

At the fork's `origin/main` commit
`fddf6a255053c5fe99b3c03f35d20bea0bd52a88`, the relevant declaration is
`MathFinLib.FilteredIto.CommonIto.ito_formula_brownian_localItoMod` in
`MathFinLib/Probability/Brownian/Ito/Filtered/LocalItoFormulaScalar.lean:114`.
Its exact statement, with the file's contextual variables, is:

```lean
theorem ito_formula_brownian_localItoMod
    (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hf_t : ∀ t z, HasDerivAt (fun s ↦ f s z) (f_t t z) t)
    (hf_x : ∀ t z, HasDerivAt (fun u ↦ f t u) (f_x t z) z)
    (hf_xx : ∀ t z, HasDerivAt (fun u ↦ f_x t u) (f_xx t z) z)
    (hfc : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hf_tc : Continuous fun p : ℝ × ℝ ↦ f_t p.1 p.2)
    (hf_xc : Continuous fun p : ℝ × ℝ ↦ f_x p.1 p.2)
    (hf_xxc : Continuous fun p : ℝ × ℝ ↦ f_xx p.1 p.2)
    {g : ℝ≥0 → Ω → ℝ}
    (hg : PathwiseSquareIntegrable ℱ T g)
    (hgEq : ∀ᵐ ω ∂μ, ∀ s ≤ T, g s ω = f_x s (B s ω)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      f t (B t ω) =
        f 0 (B 0 ω)
          + ∫ s in Set.Ioc 0 t,
              (f_t s (B s ω) + 1 / 2 * f_xx s (B s ω))
              ∂timeMeasure
          + localItoMod hB hg t ω
```

This variant is not present on the feature branch or authoritative upstream
`main`. It uses the localized continuous stochastic integral
`localItoMod`, not an L² integral, and has no exponential-growth premise.
In the GBM specialization choose
`g s ω = f_x s (X s ω) = σ * gbmValue V₀ μ σ X s ω`.
The pathwise square-integrability and `hgEq` premises should follow from
the existing natural-filtration Brownian adaptedness, path continuity, and
continuity of the exponential integrand. The additional premise `h0` is
different: it requires all `P`-null sets in the time-zero σ-algebra, and is
not an explicit assumption in the current `gbmValue_relative_drift`
statement.

The fork's L² bridge is
`MathFinLib.FilteredIto.CommonIto.localItoMod_ae_eq_itoProcessCLM`
in `Filtered/PredictableItoFormula.lean:321`. Given
`h : MemLp (Function.uncurry g) 2 (trimMeasureT (μ := P) T ℱ)`, it identifies
the local integral at `T` almost surely with
`itoProcessCLM hB T T (h.toLp _)`. the terminal identity
`itoProcessCLM_terminal_eq` then identifies that with
`itoIntegralCLMT hB T (h.toLp _)`. The constructor
`PathwiseSquareIntegrable.ofContinuous` is available in
`Filtered/LocalItoIntegral.lean:73`; applying it still requires establishing
strong adaptedness and path continuity of the GBM integrand.

For this bridge, the Brownian GBM integrand additionally needs finite
second moment on the finite horizon. Mathematically this follows from the
finite exponential moments of Brownian motion; the proof must establish the
corresponding `MemLp 2` fact in the current library. The exact API route has
not been determined here.

The existing feature-branch `.github/workflows/dcf-continuous.yml`
still explicitly builds the deleted `MathFinLib.Probability.Brownian.Ito.ItoFormulaGBM`.
Replacing that build target with
`MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar` remains
the minimal workflow correction if the declaration is retained/migrated.

### 17.11 Work package completion and persistence

- Work package 0a is complete as a documentation-only migration analysis.
  No Lean source, workflow, dependency, or toolchain file was changed.
- The findings were committed and fast-forward-pushed to
  `feat/dcf-continuous` as commit
  `0bb38b9cd79fcb90c715c424cc47dd67da27457f`
  (`Document filtered Ito migration path`). The remote branch was at
  `19033432db0b9c278e1eeed237192004ba955e2a` before the push, and the push
  succeeded without force.
- Before pushing, current `main` was fetched at
  `fddf6a255053c5fe99b3c03f35d20bea0bd52a88`. It is an ancestor of the
  pushed branch. The full DCF-path diff against it contains only added
  files in `Continuous/`; existing discrete-time DCF files are unchanged.
- No local Lean build or GitHub Actions run was performed, as required for
  this inspection-only package. The current branch remains unverified:
  the last successful continuous DCF check is still commit `e1e33dbe9`
  (workflow `51774793727`), while workflow `51776118067` failed before DCF
  compilation because it tried to build the deleted `ItoFormulaGBM` module.
- No pull request was opened. The worktree was clean immediately after the
  successful push.
- Smallest next step, only when separately assigned: decide whether to
  retain and port the unused `gbmValue_relative_drift` theorem or remove it
  as an isolated result while restoring CI. The time-zero null-set issue
  recorded in Section 17.10 is not part of the authoritative upstream or
  feature-branch API.

## 18. Work package 0b — Is the Itô migration necessary? (2026-12-25)

This package is a read-only source/dependency investigation. No Lean source
or workflow file was modified, and no build or CI was run.

### 18.1 Corrected repository/API provenance

The authoritative upstream required by the permanent preservation rule was
fetched directly from `formal-applied-math/mathfinlib`:

- `upstream/main` = `01eb42bab7bf56bebcf56877094f72120dc58a34`
- Feature branch at start = `85b2f71658315776e4cda1568c8d2e11ce484242`
- Upstream is an ancestor; the feature branch is 104 commits ahead and 0
  behind.

`origin/main` is the fork's `andreasloe/formal-mathfin/main`, not the
authoritative upstream. Its tip `fddf6a255053c5fe99b3c03f35d20bea0bd52a88`
contains a later variant of the filtered Itô API that requires a time-zero
null-set premise. An earlier inspection mistakenly treated this fork ref as
the authoritative upstream; Section 17.10 now labels that formula as
fork-only. The feature branch and authoritative upstream use the API from
`01eb42b`. Do not use the fork's `origin/main` as the API authority for
this project.

On both authoritative `upstream/main` and the current feature branch,
`MathFinLib/Probability/Brownian/Ito/Filtered/LocalItoFormulaScalar.lean`
contains both `ito_formula_brownian_localItoMod` (line 121) and
`ito_formula_brownian_itoProcessCLM` (line 220). The latter is the L²
formula described in Sections 17.4–17.7. It has no
`nullsAlg mΩ μ ≤ ℱ 0` hypothesis. The former also has no `h0` parameter in
these refs. Therefore the time-zero completion issue is not an obstacle to
the migration against the actual project API. If a future task chooses the
fork-only `fddf6a2` local-integral variant, its `h0` premise must not be
assumed to follow from `IsFilteredPreBrownian`: the natural-filtration
constructor below proves only that filtered Brownian property.

### 18.2 Consumers of `gbmValue_relative_drift`

Repository-wide search on `feat/dcf-continuous` found the declaration only
in `MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean:658` and its
own `#print axioms` command at line 704. There are no Lean references to it
from any existing valuation theorem, martingale proof, or EMM construction.
The remaining mentions are documentation and handover text.

In particular:

- `gbmValue_discounted_price` uses
  `gbmValue_reinvested_martingale`; it does not use
  `gbmValue_relative_drift`.
- `gbmValue_discounted_gains_isEMM_Q_nonneg` and its continuous-path
  wrapper obtain their Q-side result from the constructed Girsanov measure,
  cumulative payouts, and the stated payout-flow/integrability premises.
  They do not use the P-side Itô decomposition.
- `finite_liquidation_from_gains_nnreal` keeps the P-side wealth martingale
  as a general theorem hypothesis. Its comment at
  `FiniteLiquidation.lean:1043` says that results in
  `ConstantCoefficientP.lean` can discharge a specialization; it is not an
  import or a proof dependency on `gbmValue_relative_drift`.

`ConstantCoefficientP.lean` is not imported by another DCF Lean source
file. It is one of the eight files explicitly checked by
`.github/workflows/dcf-continuous.yml`; `FiniteLiquidation.lean` mentions
the filename only in documentation.

### 18.3 Relevance to planned levered dynamics

There is no existing levered process-dynamics theorem or proof that consumes
`gbmValue_relative_drift`. The roadmap in `PR_DRAFT.md` lists process-level
value-ratio/drift relations as future work; that relation has not yet been
proved. The P-side GBM Itô identity could be a useful input once a future
task derives levered dynamics from a process-level relation, but it is not
currently required by the valuation or EMM architecture. In particular,
the current common-market theorem does not assume or derive a levered drift.

Thus the answer is:

- **Current theory:** the declaration is unused and not needed.
- **Future levered-dynamics proof:** potentially useful, but not yet a
  formal dependency; its necessity depends on the eventual derivation
  strategy and process-level proportionality result.

### 18.4 Can the DCF files compile without it?

The old Itô dependency is isolated:

- `ConstantCoefficientP.lean:9` is the only Lean import of the deleted
  `MathFinLib.Probability.Brownian.Ito.ItoFormulaGBM` module in the
  feature-branch source.
- `ito_formula_gbm` is called only in the body of
  `gbmValue_relative_drift` (line 669).
- No feature-branch Lean source imports the deleted
  `ItoFormulaItoProcess` module.
- The workflow still names the deleted `ItoFormulaGBM` module in its
  `lake build` command at `.github/workflows/dcf-continuous.yml:28`.

Therefore, by static dependency inspection, the eight DCF source files can
be checked without the obsolete formula **if** the isolated
`gbmValue_relative_drift` declaration and its `#print axioms` line are
removed along with the obsolete import, and the deleted `ItoFormulaGBM`
workflow build target is removed. No replacement Itô module needs to be
added for the remaining DCF declarations. This is a source-graph conclusion,
not a compilation result; this package deliberately did not build or run CI.
Removing the theorem would, however, drop a standalone previously
formalized result, so that tradeoff should be explicit in any implementation
package.

### 18.5 L² condition from the explicit GBM model

For

```math
V_s^U=V_0\exp\!\left((\mu-\tfrac12\sigma^2)s+\sigma X_s\right),
\qquad X_s\sim N(0,s),
```

the Brownian exponential moment gives

```math
\mathbb E^P[(V_s^U)^2]
=V_0^2 e^{(2\mu+\sigma^2)s}.
```

The diffusion integrand in the Itô formula is `g_s = σ V_s^U`, so on a
finite horizon

```math
\mathbb E^P\!\left[\int_0^T |g_s|^2\,ds\right]
=\sigma^2 V_0^2\int_0^T e^{(2\mu+\sigma^2)s}\,ds
<\infty.
```

This does not require `V₀ ≥ 0`; it uses only `V₀²`. It discharges the
mathematical finite-horizon L² requirement and supports the
`MemLp 2 (trimMeasureT ...)` premise of
`ito_formula_brownian_itoProcessCLM`. A formal Lean proof of this estimate
has not been attempted in this package. The theorem's exponential-growth
bound is also available for `f_x=σf` with
`C=|σV₀| exp(|μ-σ²/2|T)` and `c=|σ|`, subject to proving the routine
finite-horizon exponential inequality and coercions.

### 18.6 Time-zero null-set premise

The current feature-branch `ito_formula_brownian_itoProcessCLM` does not
require a time-zero null-set premise. The API it uses is directly
`IsFilteredPreBrownian B ℱ μ`, continuous paths, partial derivatives,
continuity of `f` and its derivatives, and the exponential-growth bound.

For completeness, the upstream natural filtration constructor in
`MathFinLib/Probability/Brownian/Ito/IntegralBase.lean:85–100` is:

```lean
noncomputable def natFiltration
    (hBmeas : ∀ t, Measurable (B t)) : Filtration ℝ≥0 mΩ :=
  Filtration.natural B (fun t ↦ (hBmeas t).stronglyMeasurable)

theorem IsPreBrownianReal.isFilteredPreBrownian_natFiltration
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t)) :
    IsFilteredPreBrownian B (natFiltration hBmeas) μ :=
  hB.isFilteredPreBrownian hBmeas
```

This constructor establishes the Brownian/filtration relationship, not
`nullsAlg mΩ μ ≤ natFiltration hBmeas 0`. The fork-only later local formula
that asks for `h0` would therefore need a separate completeness proof or a
completed filtration. That premise is neither implied by the constructor
nor needed by the current branch's L² Brownian formula.

### 18.7 Recommendation and status

Do not migrate `gbmValue_relative_drift` solely to support the current
valuation or EMM results: no such result consumes it. If the immediate
goal is restoring the eight-file CI check, the smallest dependency change
is to remove the isolated theorem, its obsolete import/axiom-report line,
and the deleted-module build target, while preserving the other
`ConstantCoefficientP` declarations. This should be a separately
authorized source/workflow increment because it removes a standalone
previously verified theorem. If retaining that theorem is desired for
future levered-dynamics work, use
`ito_formula_brownian_itoProcessCLM` from the actual branch/upstream API;
the supplied second-moment identity resolves the mathematical L²
obligation, and no `h0` completion assumption is needed.

No choice between dropping and migrating the standalone result was
implemented here. Last successful verification remains `e1e33dbe9`
(workflow `51774793727`); no claim of current branch verification is made.

### 18.8 Work package completion and persistence

- Work package 0b is complete. Only this handover document changed; no Lean
  source or workflow was modified.
- The findings were committed and fast-forward-pushed to
  `feat/dcf-continuous` as `ea0e862a8`
  (`Document Itô migration dependency analysis`). The push was not forced.
- Immediately before pushing, authoritative `formal-applied-math/mathfinlib`
  `main` was fetched at `01eb42bab7bf56bebcf56877094f72120dc58a34`; it
  remains an ancestor of the feature branch. The full DCF-path diff against
  that ref adds files only under `MathFinLib/Pricing/DCF/Continuous/`;
  existing discrete-time DCF results are unchanged.
- No Lean compile, local build, or GitHub Actions run was performed, as
  required. Current branch verification remains unresolved; the last
  successful DCF run is `51774793727` at `e1e33dbe9`.
- No pull request was opened. The worktree was clean after the successful
  push.
- Next step, only when separately assigned: choose whether to preserve the
  standalone P-side Itô identity by migrating it to
  `ito_formula_brownian_itoProcessCLM`, or remove that unused declaration
  and its obsolete dependency as part of a narrowly scoped CI repair.

## 19. Work package 0c — Restore DCF compilation

### 19.1 Complete preserved statement and proof of `gbmValue_relative_drift`

The isolated declaration and proof below are preserved verbatim before its
temporary removal from active Lean source.

The original `ConstantCoefficientP.lean` imports included:

```lean
import FiniteLiquidation
import MathFinLib.Pricing.FTAP.ContinuousFTAP
import MathFinLib.Pricing.Girsanov
import MathFinLib.Probability.Brownian.Ito.ItoFormulaGBM
```

The complete declaration and proof were:

```lean
/-- `μ` is the relative drift of `gbmValue`: by `ito_formula_gbm`,
`dV = σ V dB + μ V dt` on `[0, T]`, with `V` the ex-dividend value. -/
theorem gbmValue_relative_drift {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P)
    (hXmeas : ∀ t, Measurable (X t)) (hXcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ X s ω)
    (T : ℝ≥0) (V₀ μ σ : ℝ) :
    ∃ gfx : Lp ℝ 2 (trimMeasureT (μ := P) T (natFiltration hXmeas)),
      (⇑gfx =ᵐ[trimMeasureT (μ := P) T (natFiltration hXmeas)] fun z ↦
        σ * gbmValue V₀ μ σ X z.1 z.2) ∧
      (fun ω ↦ gbmValue V₀ μ σ X T ω - gbmValue V₀ μ σ X 0 ω) =ᵐ[P]
        (fun ω ↦ (itoIntegralCLM hX T hXmeas gfx) ω +
          ∫ s in Set.Ioc 0 T, μ * gbmValue V₀ μ σ X s ω
            ∂ItoIntegralL2.timeMeasure) := by
  obtain ⟨gfx, hname, hito⟩ := ito_formula_gbm hX hXmeas hXcont T V₀ μ σ
  refine ⟨gfx, ?_, ?_⟩
  · simpa only [gbmValue] using hname
  · simpa [gbmValue, gbmValue_zero] using hito
```

The proposed future migration remains:

- replace `ItoFormulaGBM` with
  `MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar`;
- instantiate `ito_formula_brownian_itoProcessCLM` with
  `f(t,x)=V₀ exp((μ-σ²/2)t+σx)`;
- verify the finite-horizon exponential-growth bound and the
  `MemLp 2`/`itoIntegralCLMT` bridge;
- restore this declaration only in a future separate implementation package.

No migration or other Lean proof is performed in work package 0c.

### 19.2 Implemented compatibility changes

- Removed `import MathFinLib.Probability.Brownian.Ito.ItoFormulaGBM` from
  `MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean`.
- Removed only `gbmValue_relative_drift` and its `#print axioms` entry.
  No other Lean declaration was changed.
- Removed the deleted `ItoFormulaGBM` target from the
  `Build pricing imports` step of
  `.github/workflows/dcf-continuous.yml`.
- The complete removed declaration and proof are preserved in Section 19.1.
- The workflow is expected to compile the eight continuous DCF files once
  pushed. Verification status is pending until a workflow run completes.

### 19.3 Workflow result and verification status

- Compatibility commit: `79e82b15bba03a867581fc4d972654c4ccbd2b90`
- Feature branch: `feat/dcf-continuous`
- Workflow: `Continuous DCF research check`
- Workflow run:
  https://github.com/andreasloe/formal-mathfin/actions/runs/51786273666
- Workflow job: `160097026694`
- Triggered once by `workflow_dispatch`; no second run was started.
- Overall result: **failure**.
- The `Build pricing imports` step succeeded.
- The `Check eight research files and their axiom reports` step failed.

The first seven research files compiled and reported axioms in this run:

- `ContinuousTCF`: reports only `propext`, `Classical.choice`,
  `Quot.sound`.
- `ContinuousGains`: reports only `propext`, `Classical.choice`,
  `Quot.sound`.
- `ContinuousMilesEzzell`: reports only `propext`, `Classical.choice`,
  `Quot.sound`.
- `ConditionalPayments`: reports only `propext`, `Classical.choice`,
  `Quot.sound`.
- `TCFFromGains`: reports only `propext`, `Classical.choice`,
  `Quot.sound`.
- `TCFUniqueness`: reports only `propext`, `Classical.choice`,
  `Quot.sound`.
- `FiniteLiquidation`: reports only `propext`, `Classical.choice`,
  `Quot.sound` for the reported theorem inventory.

`ConstantCoefficientP.lean` did not compile. The exact first upstream
compatibility error is at line 26:

```text
unknown namespace `MathFinLib.ItoIntegralCLM`
```

The remaining exact representative errors include:

```text
MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean:41:7:
  unsolved goals
MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean:77:13:
  unknown identifier `measurable_uncurry_of_continuous_of_measurable`
MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean:85:
  identifier `Filtration` unknown
MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean:86:
  identifier `StronglyAdapted` unknown
MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean:103:
  unknown identifier `volume.restrict`
```

The file also produced cascading `invalid binder annotation` errors and
subsequent `unknown constant` errors for declarations that become inaccessible
after the earlier namespace/import failures, including
`gbmValue_abs_moment_of_martingale`,
`gbmValue_integrable_of_martingale`,
`gbmValue_reinvested_martingale`,
`gbmValue_reinvested_martingale_Q_nonneg`,
`gbmValue_abs_moment_Q_nonneg`,
`gbmValue_discounted_gains_isEMM_Q_nonneg`,
`gbmValue_discounted_gains_isEMM_Q_of_continuous_paths`, and
`gbmValue_discounted_price`.

The partial axiom reports for declarations that Lean reached in
`ConstantCoefficientP.lean` include `sorryAx`:

```text
uplift_neg_cost_div
  [propext, sorryAx, Classical.choice, Quot.sound]

gbmValue_flow_path
  [propext, sorryAx, Classical.choice, Quot.sound]

gbmValue_flow_joint
  [propext, sorryAx, Classical.choice, Quot.sound]

gbmValue_payments_adapted
  [propext, sorryAx, Classical.choice, Quot.sound]
```

These are consequences of the file's failed elaboration, not verified
theorem results.

The isolated `ItoFormulaGBM` dependency is no longer active:

- `ConstantCoefficientP.lean` contains no import or reference to
  `ItoFormulaGBM` or `ito_formula_gbm`.
- The workflow no longer builds `ItoFormulaGBM`.
- The `Build pricing imports` workflow step succeeded.

Verification failure is therefore beyond the isolated Itô declaration:
`ConstantCoefficientP.lean` relies on additional removed/currently renamed
Lean APIs and imports. Per work package 0c, no further source changes or
migrations were attempted. No pull request was opened and no conditional
payout-flow proof was started.

## 20. Work package 1 — Continuation handover

Repository for this handover:
`https://github.com/andreasloe/formal-mathfin`

Branch: `feat/dcf-continuous`. The following is for two independent
continuation tasks. It does not authorize or propose source changes.

### 20.1 A — Upstream compatibility handover

#### 20.1.1 Exact workflow evidence

- Workflow: `51786273666`
- URL:
  `https://github.com/andreasloe/formal-mathfin/actions/runs/51786273666`
- Job: `160097026694`
- Commit checked: `79e82b15bba03a867581fc4d972654c4ccbd2b90`
- Result: failure in `Check eight research files and their axiom reports`.
- The `Build pricing imports` step succeeded.
- Seven files before `ConstantCoefficientP` compiled; `ConstantCoefficientP`
  is the remaining failure.

#### 20.1.2 Primary versus cascading errors

Primary/independent-looking upstream compatibility errors:

```text
ConstantCoefficientP.lean:26:37:
  unknown namespace `MathFinLib.ItoIntegralCLM`

ConstantCoefficientP.lean:77:13:
  unknown identifier `measurable_uncurry_of_continuous_of_measurable`

ConstantCoefficientP.lean:85:
  unknown identifier `Filtration`

ConstantCoefficientP.lean:86:
  unknown identifier `StronglyAdapted`

ConstantCoefficientP.lean:103:
  unknown identifier `volume.restrict`
```

The first error is definitive: the file opens the removed
`MathFinLib.ItoIntegralCLM` namespace. On authoritative upstream
`01eb42bab7bf56bebcf56877094f72120dc58a34`,
`itoIntegralCLM` is declared in
`MathFinLib.FilteredIto.CommonIntegral`:

```lean
namespace MathFinLib.FilteredIto.CommonIntegral

def itoIntegralCLM (hB : IsFilteredPreBrownian B ℱ μ) (T : ℝ≥0) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ) →ₗ[ℝ] Lp ℝ 2 μ
```

Its source path is
`MathFinLib/Probability/Brownian/Ito/Filtered/CommonIntegral.lean:166`.
Known upstream usage is:

```lean
open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLM)
```

The `measurable_uncurry_of_continuous_of_measurable` identifier still exists
on authoritative upstream and in Mathlib. Its exact Mathlib declaration is:

```lean
theorem measurable_uncurry_of_continuous_of_measurable
    {α β ι : Type*} [TopologicalSpace ι]
    [MetrizableSpace ι] [MeasurableSpace ι]
    [SecondCountableTopology ι] [OpensMeasurableSpace ι]
    {mβ : MeasurableSpace β} [TopologicalSpace β]
    [PseudoMetrizableSpace β] [BorelSpace β]
    {m : MeasurableSpace α} {u : ι → α → β}
    (hu_cont : ∀ x, Continuous fun i => u i x)
    (h : ∀ i, Measurable (u i)) :
    Measurable (Function.uncurry u)
```

Its source is
`Mathlib/MeasureTheory/Function/StronglyMeasurable/Basic.lean:1276`.
It is still used directly in many authoritative-upstream files, so this is
an import/exposure issue in `ConstantCoefficientP.lean`, not evidence that
the declaration was removed.

`Filtration` and `StronglyAdapted` remain in the upstream Brownian/Mathlib
infrastructure. `volume.restrict` remains valid. The source file's
effective imports no longer expose these names. Potential replacement imports
include `import Mathlib` or narrower imports already used throughout the
upstream Brownian modules. Known relevant modules are:

- `MathFinLib.Probability.Brownian.Ito.IntegralBase`
  exports `natFiltration`, `stronglyAdapted_natFiltration`, and
  `isFilteredPreBrownian_natFiltration`;
- `MathFinLib.Probability.Brownian.Ito.Filtered.CommonPredictable`
  exports `trimMeasureT`;
- `MathFinLib.Probability.Brownian.Ito.Filtered.CommonIntegral`
  exports `itoIntegralCLM`;
- `MathFinLib.Probability.Brownian.Ito.Filtered` modules export
  `Filtration`/`StronglyAdapted` infrastructure through their imports.

The exact authoritative declarations are:

```lean
noncomputable abbrev natFiltration
    (hBmeas : ∀ t, Measurable (B t)) : Filtration ℝ≥0 mΩ :=
  Filtration.natural B (fun t ↦ (hBmeas t).stronglyMeasurable)

theorem stronglyAdapted_natFiltration
    (hBmeas : ∀ t, Measurable (B t)) :
    StronglyAdapted (natFiltration hBmeas) B :=
  Filtration.stronglyAdapted_natural _
```

Source:
`MathFinLib/Probability/Brownian/Ito/IntegralBase.lean:80–91`.

Likely cascading errors:

```text
ConstantCoefficientP.lean:41:7: unsolved goals
```

This is a proof at `uplift_neg_cost_div`, not necessarily an API name change.
It may reflect a broken import context or a changed Mathlib theorem; it is
not known to be the primary upstream-migration failure.

```text
invalid binder annotation, type is not a class instance
unknown constant ... declarations inaccessible
unknown identifier `volume.restrict`
```

These are cascading consequences of unresolved namespace/import inference
from lines 26, 77, 85, 86 and 103.

The first four declarations reached by the partially elaborated file report:

```text
uplift_neg_cost_div
  [propext, sorryAx, Classical.choice, Quot.sound]
gbmValue_flow_path
  [propext, sorryAx, Classical.choice, Quot.sound]
gbmValue_flow_joint
  [propext, sorryAx, Classical.choice, Quot.sound]
gbmValue_payments_adapted
  [propext, sorryAx, Classical.choice, Quot.sound]
```

These axiom reports are not evidence of verified Lean declarations; they
are produced after failed elaboration and include `sorryAx`.

#### 20.1.3 Affected imports and declarations

Original `ConstantCoefficientP.lean` imports, before work package 0c:

```lean
import FiniteLiquidation
import MathFinLib.Pricing.FTAP.ContinuousFTAP
import MathFinLib.Pricing.Girsanov
import MathFinLib.Probability.Brownian.Ito.ItoFormulaGBM
```

Active imports after 0c:

```lean
import FiniteLiquidation
import MathFinLib.Pricing.FTAP.ContinuousFTAP
import MathFinLib.Pricing.Girsanov
```

The top opens in the active file remain:

```lean
open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MeasureTheory ProbabilityTheory MathFinLib.ItoIntegralCLM
open scoped NNReal
```

The broken open is specifically
`open MeasureTheory ProbabilityTheory MathFinLib.ItoIntegralCLM`.
Potential replacement opens:

```lean
open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MeasureTheory ProbabilityTheory
open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLM)
open scoped NNReal
```

Affected declarations because they depend on the broken imports:

- `uplift_neg_cost_div`
- `uplift_neg_const`
- `gbmValue`
- `gbmValue_flow_path`
- `gbmValue_flow_joint`
- `gbmValue_payments_adapted`
- `gbmValue_zero`
- `gbmValue_reinvested_martingale`
- `gbmValue_reinvested_martingale_Q_nonneg`
- `gbmValue_abs_moment_Q_nonneg`
- `gbmValue_discounted_gains_isEMM_Q_nonneg`
- `gbmValue_discounted_gains_isEMM_Q_of_continuous_paths`
- `gbmValue_discounted_price`
- all axiom-report lines below the declaration area

`gbmValue_relative_drift` was temporarily removed and is preserved in
Sections 19.1 and 17.2. It is not the cause of workflow 51786273666.

### 20.2 B — Outstanding conditional payout-flow proof

#### 20.2.1 Complete Lean theorem statement

The complete theorem is in
`MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean`,
declaration
`MathFinLib.DCF.ContinuousTCF.gbmValue_discounted_gains_isEMM_Q_nonneg`.

```lean
theorem gbmValue_discounted_gains_isEMM_Q_nonneg
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [SigmaFiniteFiltration P 𝓕]
    {X : ℝ≥0 → Ω → ℝ} [IsFilteredPreBrownian X 𝓕 P]
    (V₀ μ σ d r : ℝ) (hσ : σ ≠ 0) (T : ℝ≥0)
    (Q : Measure Ω)
    (hQ : Q = P.withDensity fun ω => ENNReal.ofReal
      (Real.exp (-((μ - (r - d)) / σ) * X T ω -
        ((μ - (r - d)) / σ) ^ 2 * (T : ℝ) / 2)))
    (A : ℝ≥0 → Ω → ℝ)
    (hAform : ∀ u ω, A u ω = ∫ z in (0 : ℝ)..(u : ℝ),
      Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω))
    (hAadapt : ∀ s ≤ T, StronglyMeasurable[𝓕 s] (A s))
    (hAint : ∀ s ≤ T, Integrable (A s) Q)
    (hQflowPath : ∀ s u, s ≤ u → u ≤ T → ∀ ω,
      IntervalIntegrable
        (fun z => Real.exp (-r * z) *
          (d * gbmValue V₀ μ σ X z.toNNReal ω)) volume (s : ℝ) (u : ℝ))
    (hQflowInt : ∀ s u, s ≤ u → u ≤ T →
      Integrable (fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω))
        Q)
    (hQflowCond : ∀ s u, s ≤ u → u ≤ T →
      Q[(fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        Real.exp (-r * z) * (d * gbmValue V₀ μ σ X z.toNNReal ω)) | 𝓕 s] =ᵐ[Q]
      fun ω => ∫ z in (s : ℝ)..(u : ℝ),
        d * (Real.exp (-d * (z - (s : ℝ))) *
          (Real.exp (-r * (s : ℝ)) * gbmValue V₀ μ σ X s ω))) :
    IsEMM 𝓕 P
      (fun u ω => Real.exp (-r * (u : ℝ)) * gbmValue V₀ μ σ X u ω + A u ω)
      T Q := by
```

The continuous-path wrapper
`gbmValue_discounted_gains_isEMM_Q_of_continuous_paths` retains
`hQflowCond` as an explicit argument and derives only
`hAadapt`, `hAint`, `hQflowPath`, and `hQflowInt` in the explicit GBM
model.

#### 20.2.2 Exact remaining mathematical hypothesis

The remaining hypothesis is, for every `0 ≤ s ≤ u ≤ T`,

\[
\mathbb E^Q\!\left[
\int_s^u e^{-rz}d\,V_z^U\,dz
\mid\mathcal F_s\right]
=
\int_s^u d\,e^{-d(z-s)}e^{-rs}V_s^U\,dz
\quad\text{Q-a.s.}
\]

Equivalently,

\[
\mathbb E^Q\!\left[
\int_s^u e^{-rz}d\,V_z^U\,dz
\mid\mathcal F_s\right]
= d\,e^{-rs}V_s^U
\int_s^u e^{-d(z-s)}dz.
\]

It is already the right shape if one uses the Q conditional mean

\[
\mathbb E^Q[V_z^U\mid\mathcal F_s]
=e^{(r-d)(z-s)}V_s^U,
\]

because

\[
\mathbb E^Q[e^{-rz}dV_z^U\mid\mathcal F_s]
=d e^{-rz}e^{(r-d)(z-s)}V_s^U
=d e^{-d(z-s)}e^{-rs}V_s^U.
\]

This is conditional payout-flow identity, not merely fixed-value
martingale theory.

#### 20.2.3 Precise probability/time/measurability assumptions

- Probability space: `(Ω, m)`, probability measures `P` and `Q`.
- Filtration: `𝓕 : Filtration ℝ≥0 m`.
- Brownian process:
  `X : ℝ≥0 → Ω → ℝ`, `[IsFilteredPreBrownian X 𝓕 P]`.
- `Q` is the Girsanov density at horizon `T`:
  `P.withDensity exp(-((μ-(r-d))/σ) X_T - ((μ-(r-d))/σ)^2 T/2)`.
- Nonnegative time for the value process:
  `V u ω = gbmValue V₀ μ σ X u ω`,
  with `u : ℝ≥0`.
- Deterministic integration uses real times
  `z : ℝ`, `s,u : ℝ≥0` with `z` viewed in real intervals.
- The outstanding integral measure is Lebesgue volume on the real interval
  `[s,u]`, represented in Lean as
  `∫ z in (s : ℝ)..(u : ℝ), ... ∂volume`.
- Cumulative payouts:
  `A u ω = ∫ z in (0)..(u), e^{-rz} d V_{z.toNNReal} ω`.
- Required adaptedness:
  `∀ s ≤ T, StronglyMeasurable[𝓕 s] (A s)`.
- Required integrability:
  `∀ s ≤ T, Integrable (A s) Q`.
- Required path interval integrability:
  for all `s ≤ u ≤ T` and every `ω`,
  `e^{-r·}dV_·^Uω` is interval-integrable on `[s,u]`.
- Required interval integral integrability under `Q`.
- Required conditional integration version of the Q conditional means.

No pathwise positivity of `V₀` is assumed.

#### 20.2.4 Established results that support the proof

From `ConstantCoefficientP.lean`:

- `gbmValue_reinvested_martingale_Q_nonneg`: constructed Q is a
  reinvested-wealth martingale at the stopping horizon.
- `gbmValue_abs_moment_Q_nonneg`: Q absolute moment formula
  `∫ |gbmValue ... s| dQ = |V₀| exp((r-d)s)`.
- `gbmValue_flow_path`: continuous paths imply interval integrability.
- `gbmValue_payments_adapted`: adapted cumulative discounted payouts.
- `gbmValue_flow_joint`: joint measurability of the discounted payout
  process under measurable sections and continuous paths.
- `gbmValue_flow_integrable_of_martingale` and related moment/flow
  declarations: interval payout integrability under the relevant measure.
- `gbmValue_reinvested_martingale`: P-side constant-coefficient result.
- `gbmValue_reinvested_martingale_Q_nonneg`: source of
  `𝔼_t^Q[V_u^U]=e^{(r-d)(u-t)}V_t^U`-style conditional behavior.

From `FiniteLiquidation.lean`:

- `discounted_gains_reinvested_martingale`
  (`FiniteLiquidation.lean:319`);
- `reinvested_martingale_discounted_gains_emm`
  (`FiniteLiquidation.lean:384`);
- `discounted_gains_reinvested_condExp`
  (`FiniteLiquidation.lean:170` approximate), used to connect conditional
  gains and reinvested wealth;
- `stopped_discounted_gains_iff_reinvested_wealth`
  (`FiniteLiquidation.lean:529` approximate), equivalent stopped-gains
  and reinvested-wealth formulation;
- `conditional_payment_integral` is not called by the GBM theorem directly;
  it is the general conditional-Fubini wrapper available for the
  remaining proof.

From `ConditionalPayments.lean`:

- `conditional_payment_integral`
- `conditional_tcf_cutoff`
- `conditional_tcf_paths`

#### 20.2.5 Available conditional-Fubini declarations

The project declaration
`MathFinLib.DCF.Continuous.conditional_payment_integral` is at
`MathFinLib/Pricing/DCF/Continuous/ConditionalPayments.lean`.
Its exact signature is:

```lean
theorem conditional_payment_integral
    {Ω : Type*} {I : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hI : I ≤ m)
    (x p : ℝ → Ω → ℝ)
    (hs : ∀ᵐ s ∂ν, Integrable (x s) Q ∧ p s =ᵐ[Q] Q[x s | I])
    (hx : Integrable (fun ω => ∫ s, x s ω ∂ν) Q)
    (hp : Integrable (fun ω => ∫ s, p s ω ∂ν) Q)
    (hm : AEStronglyMeasurable[I] (fun ω => ∫ s, p s ω ∂ν) Q)
    (hprod : ∀ A, MeasurableSet[I] A →
      Integrable (fun z : Ω × ℝ => x z.2 z.1) ((Q.restrict A).prod ν) ∧
      Integrable (fun z : Ω × ℝ => p z.2 z.1) ((Q.restrict A).prod ν)) :
    Q[(fun ω => ∫ s, x s ω ∂ν) | I] =ᵐ[Q] fun ω => ∫ s, p s ω ∂ν
```

It uses:

```lean
ae_eq_condExp_of_forall_setIntegral_eq
integral_integral_swap
integral_congr_ae
ae_restrict_of_ae
setIntegral_condExp
```

Exact Mathlib signatures in the installed dependency are:

```lean
theorem setIntegral_condExp
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hf : Integrable f μ) (hs : MeasurableSet[m] s) :
    ∫ x in s, (μ[f | m]) x ∂μ = ∫ x in s, f x ∂μ

theorem ae_eq_condExp_of_forall_setIntegral_eq
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {f g : α → E} (hf : Integrable f μ)
    (hg_int_finite : ∀ s, MeasurableSet[m] s → μ s < ∞ →
      IntegrableOn g s μ)
    (hg_eq : ∀ s : Set α, MeasurableSet[m] s → μ s < ∞ →
      ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ)
    (hgm : AEStronglyMeasurable[m] g μ) :
    g =ᵐ[μ] μ[f | m]

theorem integral_integral_swap
    ⦃f : α → β → E⦄
    (hf : Integrable (Function.uncurry f) (μ.prod ν)) :
    ∫ x, ∫ y, f x y ∂ν ∂μ =
      ∫ y, ∫ x, f x y ∂μ ∂ν

theorem condExp_add
    (hf : Integrable f μ) (hg : Integrable g μ)
    (m : MeasurableSpace α) :
    μ[f + g | m] =ᵐ[μ] μ[f | m] + μ[g | m]

theorem condExp_smul
    [NormedSpace 𝕜 E] (c : 𝕜) (f : α → E)
    (m : MeasurableSpace α) :
    μ[c • f | m] =ᵐ[μ] c • μ[f | m]
```

Relevant source paths:

- `Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean`
- `Mathlib/MeasureTheory/Integral/Prod.lean`
- `MathFinLib/Pricing/DCF/Continuous/ConditionalPayments.lean`
- `MathFinLib/Pricing/DCF/Continuous/FiniteLiquidation.lean`
- `MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean`

#### 20.2.6 Mathematical obligation versus Lean difficulty

Mathematical proof obligation:

1. Establish the fixed-`s` conditional GBM identity
   \[
   \mathbb E^Q[V_z^U\mid\mathcal F_s]
   =e^{(r-d)(z-s)}V_s^U
   \]
   for the relevant `z≥s≤T`, with a suitable measurable/continuous
   conditional-expectation version.
2. Multiply by `d e^{-rz}` and integrate in `z`.
3. Apply conditional Fubini:
   conditional expectation of the time integral equals the integral of
   conditional expectations.
4. Identify the integrated result with
   `d e^{-rs}V_s ∫ e^{-d(z-s)} dz`.

The GBM conditional identity is already supported by
`gbmValue_reinvested_martingale_Q_nonneg`, but the formal bridge to
the `z`-by-`z` conditional expectation and the product integrability
hypotheses remains to be proved.

Lean implementation difficulty:

- `hQflowCond` currently includes the final identity directly.
- `hFubini`-style transport, restricted-product integrability,
  measurable versions of conditional expectations, and exact interval
  measure conversions are not yet discharged.
- At the time this earlier handover paragraph was written,
  `ConstantCoefficientP.lean` had not yet been verified against
  authoritative upstream. That status was superseded by workflow
  `51790462552`, which verified all eight modules at branch head
  `74d841375e0729437f402851954f993d33b3b112`.
- Conditional Fubini infrastructure exists in
  `conditional_payment_integral`; the missing specialized proof is a
  GBM instantiation plus restricted-product and measurability discharge,
  not absence of a general Fubini theorem.

No conditional payout-flow proof was attempted in work package 1.

### 20.3 Handover status

- Work package 1 changes only `DCF_HANDOVER.md`.
- No Lean source, workflow, dependency, toolchain, or CI change is made.

## 21. Work package 2a — Restore `ConstantCoefficientP` compatibility

Status: implementation in progress at `ef58dde52a5c766bf8660e609c8ee0a27228132b`.
No source changes had been made at the start of this package. The only active
work package objective is to expose the current Mathlib and Brownian
filtration declarations used by `ConstantCoefficientP.lean`.

### 21.1 Minimal compatibility change

The smallest source change is to:

```lean
import Mathlib
```

and replace the obsolete open line

```lean
open MeasureTheory ProbabilityTheory MathFinLib.ItoIntegralCLM
```

with

```lean
open MeasureTheory ProbabilityTheory
```

This removes the nonexistent namespace without restoring
`ito_formula_gbm`, `gbmValue_relative_drift`, or any additional declaration.
It retains `Filtration`, `StronglyAdapted`, `volume.restrict`, and
`measurable_uncurry_of_continuous_of_measurable` through the current
Mathlib/MeasureTheory infrastructure. The existing
`natFiltration` and `trimMeasureT` opens remain because they are
already used by this file and its imports.

This package does not edit the conditional payout-flow hypothesis and does
not introduce an economic assumption or a general library extension.

### 21.2 Implementation completed

The source change was made exactly as planned:

- `import Mathlib` was added.
- The obsolete
  `open MeasureTheory ProbabilityTheory MathFinLib.ItoIntegralCLM`
  line was replaced by
  `open MeasureTheory ProbabilityTheory`.
- No `gbmValue_relative_drift` declaration was restored.
- No conditional payout-flow declaration or hypothesis was changed.
- No workflow file changed.

### 21.3 Targeted verification result

One targeted verification was attempted at local HEAD
`ef58dde52a5c766bf8660e609c8ee0a27228132b` after the source edit.
It did not reach the compatibility changes in
`ConstantCoefficientP.lean`: the sparse worktree could not resolve the
relative module `FiniteLiquidation` through `lake env lean`.

Exact first error:

```text
unknown module prefix 'FiniteLiquidation'
```

The source file `FiniteLiquidation.lean` was restored to the sparse
worktree, but Lake still reported that no `FiniteLiquidation.olean` or
module directory was available in the search path. No repository build
artifact was modified, and no further repeated compilation was attempted.

Therefore this package has a source compatibility edit but no successful
local compilation result. The existing GitHub Actions workflow may verify
the source on a complete checkout, but no CI run was launched in this work
package.

No substantial mathematical proof, general library extension, or additional
economic assumption was required for the applied import/namespace edit.
- Correct repository URL:
  `https://github.com/andreasloe/formal-mathfin`
- DCF run 51786273666 and commit 79e82b15b are recorded.
- The upstream API and outstanding mathematical proof can be continued
  independently from this section.

## 22. Work package 2b — Complete upstream compatibility and verification

### 22.1 Current state

- Starting commit: `e36aa727b8bfde1f95b723587e20ecb3909efb2b`
- Branch: `feat/dcf-continuous`
- Source scope: `MathFinLib/Pricing/DCF/Continuous/ConstantCoefficientP.lean`
- The only compatibility source edit already present is:
  - `import Mathlib`
  - removal of `MathFinLib.ItoIntegralCLM` from the top open line
- The temporary `gbmValue_relative_drift` removal remains in effect.
- The conditional payout-flow hypothesis remains unchanged.
- No upstream, discrete-time DCF, toolchain or dependency pin was changed.
- Local disk: approximately 145 MB available; local sparse verification remains
  impractical and no dependency restoration is planned.

### 22.2 Verification strategy

Use the existing `Continuous DCF research check` workflow once against the
current feature-branch head. The workflow checks the eight continuous DCF
files and prints axiom reports; it also builds the pricing imports without
the deleted `ItoFormulaGBM` target.

This package will not implement speculative source changes if CI identifies
only one of the existing upstream-import compatibility issues. Any source
failure will be classified as primary or cascading and documented exactly.

No second CI run is justified unless a concrete source edit is made after
the run reports an exact remaining obstacle.

### 22.3 Verification result

- Compatibility source commit: `e36aa727b8bfde1f95b723587e20ecb3909efb2b`
- Handover/dispatch commit: `74b28024afe79fb0905bc3bd022dd43df6e9af41`
- Branch: `feat/dcf-continuous`
- Workflow: `Continuous DCF research check`
- Run: https://github.com/andreasloe/formal-mathfin/actions/runs/51790462552
- Job: `160110384889`
- Result: **success**
- Pricing-import build: **success**
- Eight-file Lean/axiom check: **success**
- Lean errors: none
- No compiled theorem report contains `sorryAx`
- Axiom reports captured: 73
- All reports use only `propext`, `Classical.choice`, and `Quot.sound`

All eight continuous DCF modules compiled against the authoritative upstream:

1. `ContinuousTCF`
2. `ContinuousGains`
3. `ContinuousMilesEzzell`
4. `ConditionalPayments`
5. `TCFFromGains`
6. `TCFUniqueness`
7. `FiniteLiquidation`
8. `ConstantCoefficientP`

The compatibility changes preserved the existing declarations and economics:
only `import Mathlib` was added and the removed `ItoIntegralCLM` namespace
was dropped from the top open line. The temporarily removed
`gbmValue_relative_drift` was not restored. The conditional payout-flow
hypothesis was not implemented.

No upstream or discrete-time DCF file was changed. The work package objective
is complete, and no further implementation is authorized here.

## 23. Work package 3a — Conditional payout-flow proof plan

### 23.1 Exact remaining identity

For fixed real `s,u` with `0 ≤ s ≤ u ≤ T`,

\[
\mathbb E^Q\!\left[
\int_s^u e^{-rz}d\,V_z^U\,dz\mid\mathcal F_s
\right]
=
\int_s^u d\,e^{-d(z-s)}e^{-rs}V_s^U\,dz
\quad\text{Q-a.s.}
\]

The Lean statement keeps the integral form and does not divide by `d`,
so it remains valid for `d=0`.

At every real `z≥s`,

\[
\mathbb E^Q[V_z^U\mid\mathcal F_s]
=e^{(r-d)(z-s)}V_s^U,
\]

and therefore

\[
\mathbb E^Q[e^{-rz}dV_z^U\mid\mathcal F_s]
=d\,e^{-rz}e^{(r-d)(z-s)}V_s^U
=d\,e^{-d(z-s)}e^{-rs}V_s^U.
\]

The proof uses conditional Fubini in time but no stochastic calculus,
positivity assumption, Itô product rule, or additional economic assumption.

### 23.2 Existing fixed-date conditional identity

In the verified
`gbmValue_discounted_gains_isEMM_Q_nonneg` proof, the exact object already
built is:

```lean
have hM : Martingale
    (fun u : ℝ≥0 => fun ω =>
      Real.exp (-ρ * ((min u T : ℝ≥0) : ℝ)) *
        gbmValue V₀ μ σ X (min u T) ω) 𝓕 Q
```

where `ρ=r-d`. In the continuous-path wrapper, the corresponding unit
initial-value stopped martingale is:

```lean
have hM : Martingale
    (fun u : ℝ≥0 => fun ω =>
      Real.exp (-(r-d) * ((min u T : ℝ≥0) : ℝ)) *
        gbmValue 1 μ σ X (min u T) ω) 𝓕 Q
```

Mathlib supplies:

```lean
theorem condExp_ae_eq
    (hf : Martingale f ℱ μ) {i j : ι} (hij : i ≤ j) :
    μ[f j | ℱ i] =ᵐ[μ] f i
```

For `s≤u≤T`, this gives

\[
\mathbb E^Q[
\exp(-(r-d)u)V_u\mid\mathcal F_s]
=\exp(-(r-d)s)V_s.
\]

Applying scalar conditional-expectation pullout and integrability gives

\[
\mathbb E^Q[V_u\mid\mathcal F_s]
=\exp((r-d)(u-s))V_s.
\]

No positivity of `V₀` is needed; only signed GBM integrability is used.

### 23.3 Proposed genuinely missing intermediate lemma

No general-purpose conditional-Fubini result is missing. The only clean
GBM-specific missing declaration is a fixed-date conditional-mean lemma:

```lean
theorem gbmValue_conditional_mean_Q_nonneg
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    [IsFilteredPreBrownian X 𝓕 P] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (V₀ μ σ d r : ℝ) {T s u : ℝ≥0}
    (hsu : s ≤ u) (huT : u ≤ T)
    (hM : Martingale
      (fun v : ℝ≥0 => fun ω =>
        Real.exp (-(r-d) * ((min v T : ℝ≥0) : ℝ)) *
          gbmValue 1 μ σ X (min v T) ω) 𝓕 Q) :
    Q[gbmValue V₀ μ σ X u | 𝓕 s] =ᵐ[Q]
      fun ω => Real.exp ((r-d) * ((u : ℝ)-(s : ℝ))) *
        gbmValue V₀ μ σ X s ω
```

The stopped martingale may be passed as its unit-value form. The value
`V₀` is pulled out as a signed scalar, so no positivity assumption enters.

Alternative implementation: derive this inline using
`hM.condExp_ae_eq`, `condExp_smul`, `gbmValue_integrable_of_martingale`,
and algebraic exponential identities. A named lemma is preferable because
the conditional-Fubini implementation can call it for all `z.toNNReal`.

There may also be a small local product-measure restriction lemma, but this
is routine measure restriction, not a general library extension.

### 23.4 Instantiation of `conditional_payment_integral`

Proposed local arguments for a fixed `s,u`:

```lean
I := 𝓕 s
ν := volume.restrict (Set.Ioc (s : ℝ) (u : ℝ))

x z ω :=
  Real.exp (-r*z) *
    (d*gbmValue V₀ μ σ X z.toNNReal ω)

p z ω :=
  d*(Real.exp (-d*(z-(s : ℝ))) *
    (Real.exp (-r*(s : ℝ)) *
      gbmValue V₀ μ σ X s ω))
```

The Lean theorem call is:

```lean
conditional_payment_integral
  (I := 𝓕 s) (Q := Q)
  (ν := volume.restrict (Set.Ioc (s : ℝ) (u : ℝ)))
  x p
  hs hx hp hm hprod
```

#### 23.4.1 Match `hs`

Required:

```lean
∀ᵐ z ∂ν,
  Integrable (x z) Q ∧ p z =ᵐ[Q] Q[x z | I]
```

The integrability part follows by applying
`gbmValue_integrable_of_martingale` to each `z.toNNReal≤T`, using
the unit martingale `hM`, with `ρ=r-d`.

The equality part follows by:

1. `gbmValue_conditional_mean_Q_nonneg` for `z.toNNReal`;
2. `condExp_smul` with scalar
   `d*Real.exp(-r*z)`;
3. exponential algebra
   `-r*z+(r-d)*(z-s)=-d*(z-s)-r*s`;
4. `Filter.EventuallyEq` congruence and measure restriction to `Ioc`.

This is the key intermediate proof. It is no additional assumption.

#### 23.4.2 Match `hx`

Required:

```lean
Integrable (fun ω => ∫ z, x z ω ∂ν) Q
```

This is exactly `hQflowInt s u hsu huT` when `ν` is expanded to the
real interval. The existing `gbmValue_flow_integrable_of_martingale`
already proves this interval integral integrable.

#### 23.4.3 Match `hp`

Required:

```lean
Integrable (fun ω => ∫ z, p z ω ∂ν) Q
```

The integrated `p` is a real scalar multiple of
`gbmValue V₀ μ σ X s`. The scalar is:

\[
d\,e^{-rs}\int_s^u e^{-d(z-s)}dz.
\]

Required facts:

- `V s` is integrable under `Q`;
- `V s` is strongly measurable for `F s`;
- `ν` is finite;
- the scalar integral is finite.

The first follows from `gbmValue_integrable_of_martingale`.
The second follows from `hVadapt s` or direct `hEMM.adapted`.
The finite scalar integral follows from continuity of the exponential
and compact interval integration.

#### 23.4.4 Match `hm`

Required:

```lean
AEStronglyMeasurable[I] (fun ω => ∫ z,p z ω ∂ν) Q
```

The function is scalar multiplication of `V s`, and `V s` is
strongly measurable for `I=F s`. The integrated scalar can be handled
by rewriting the restricted integral as
`(d*e^-rs*∫ e^-d(z-s) dz) • V s`.

#### 23.4.5 Match `hprod`

For every `A` measurable under `I=F s`, the theorem requires:

```lean
Integrable (uncurry x) ((Q.restrict A).prod ν)
Integrable (uncurry p) ((Q.restrict A).prod ν)
```

For `x`, the existing `gbmValue_flow_integrable_prod` proves
integrability on `Q.prod ν`:

```lean
gbmValue_flow_integrable_prod
  V₀ μ σ d r huT hXm hXc hVint hMom
```

Restriction from `Q.prod ν` to `(Q.restrict A).prod ν` is standard
measure restriction. No new function integrability lemma is needed.

For `p`, use the integrability of `V s` together with finiteness of
`ν`. This is a product of a measurable function in `ω` and a continuous
bounded exponent in `z` on the finite interval. It can be proved using
the standard product integrability theorem or the existing
`integrable_prod_iff'` pattern.

No new economic assumption or general-purpose extension is required.

### 23.5 Suggested Lean implementation sequence

1. Add `gbmValue_conditional_mean_Q_nonneg` beside
   `gbmValue_reinvested_martingale_Q_nonneg`.

2. In `gbmValue_discounted_gains_isEMM_Q_of_continuous_paths`, replace
   the explicit `hQflowCond` argument with a local proof:

   - establish `hXm`, `hX0Q`, and `hM`;
   - establish `hVint` and `hMom` by
     `gbmValue_integrable_of_martingale` and
     `gbmValue_abs_moment_of_martingale`;
   - call `conditional_payment_integral` for every fixed `s,u`;
   - pass the result to
     `gbmValue_discounted_gains_isEMM_Q_nonneg`.

3. If a future implementation retains the general theorem signature
   unchanged, leave `hQflowCond` explicit there. The GBM-specific wrapper
   is responsible for discharging it.

4. No separate proof of `hcondCont` is needed for this reverse implication
   or for `conditional_payment_integral`. It remains relevant only to the
   existing Volterra and reinvested-wealth derivations in
   `FiniteLiquidation.lean`.

### 23.6 Mathematical versus Lean obstacles

Mathematical:

- The fixed-date GBM conditional mean must be transferred from the
  reinvested-wealth martingale at stopped times.
- Restricted product integrability must hold for every conditioning event.
- Conditional expectation versions must agree with continuous GBM paths.

Lean:

- Interpreting real interval times through `z.toNNReal` and back;
- proving restricted-product integrability for `p`;
- proving `AEStronglyMeasurable[I]` of the integrated scalar times `V s`;
- choosing the exact standard `integrable_prod_iff'` or restriction lemma.

None requires a general-purpose library extension or economic assumption.

### 23.7 Work package 3a status

This package is documentation-only. No Lean source, workflow, dependency,
toolchain or CI operation was performed. The proposed proof uses:

- `Martingale.condExp_ae_eq`;
- `condExp_smul`;
- `conditional_payment_integral`;
- `gbmValue_flow_integrable_prod`;
- `gbmValue_integrable_of_martingale`;
- `gbmValue_abs_moment_of_martingale`.

This plan supersedes the earlier handover text that described
`ConstantCoefficientP.lean` as not compiling. Workflow `51790462552`
verified all eight continuous DCF modules, including
`ConstantCoefficientP.lean`, at branch head
`74d841375e0729437f402851954f993d33b3b112`.

## 24. Work package 3b — Conditional payout-flow implementation

### 24.1 Implementation increment

The implementation is restricted to the fixed-date GBM conditional-mean
lemma identified in Work package 3a:

```lean
theorem gbmValue_conditional_mean_Q_nonneg
    {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (V₀ μ σ d r : ℝ) {T s u : ℝ≥0}
    (hsu : s ≤ u) (huT : u ≤ T)
    (hM : Martingale
      (fun v : ℝ≥0 => fun ω =>
        Real.exp (-(r-d) * ((min v T : ℝ≥0) : ℝ)) *
          gbmValue 1 μ σ X (min v T) ω) F Q) :
    Q[gbmValue V₀ μ σ X u | F s] =ᵐ[Q]
      fun ω => Real.exp ((r-d) * ((u : ℝ)-(s : ℝ))) *
        gbmValue V₀ μ σ X s ω
```

The proof uses only `Martingale.condExp_ae_eq`,
`condExp_smul`, signed scalar multiplication, and exponential algebra.
No positivity of `V₀`, stochastic calculus, economic assumption, or
general-purpose library extension was introduced.

The remaining payout-flow wrapper is not implemented. In particular,
`gbmValue_discounted_gains_isEMM_Q_nonneg` and
`gbmValue_discounted_gains_isEMM_Q_of_continuous_paths` retain their
existing `hQflowCond` hypothesis unchanged.

### 24.2 Rejected draft

An initial explicit wrapper draft was removed before verification because
the restricted-product and conditional-measurability hypotheses for
`conditional_payment_integral` were not yet fully discharged. It contained
no accepted theorem and no `sorry`; it was reverted so the branch contains
only the fixed-date lemma.

### 24.3 Verification failure and source rollback

Commit `777b3b5498d36bb353186b1839106e6d37818904` added the fixed-date
lemma and was checked once with workflow run
https://github.com/andreasloe/formal-mathfin/actions/runs/51793402295.

The result was a failure, not a successful partial proof:

```text
ConstantCoefficientP.lean:440:20
  Tactic rewrite failed: Did not find occurrence of
  Real.exp ((r-d)*↑u)*Real.exp (-((r-d)*↑u))

ConstantCoefficientP.lean:447:46
  Tactic rewrite failed: Did not find occurrence of
  Q[fun ω=>Real.exp(-((r-d)*↑u))*gbmValue...|F s]ω

ConstantCoefficientP.lean:450:18
  Tactic rewrite failed: Did not find occurrence of
  Real.exp (?x+?y)

ConstantCoefficientP.lean:462:26
  Application type mismatch for condExp_congr_ae

gbmValue_conditional_mean_Q_nonneg
  depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

The Lean errors occur in the fixed-date unit conditional mean proof:
the martingale conditional equality and scalar `condExp_smul` need to be
combined through a simpler pointwise equality, and the
`condExp_congr_ae`/signed scalar step has a type mismatch.

Per the bounded stopping rule, no further proof attempt or CI retry was
made. The fixed-date lemma and its axiom-report entry were removed from
the source; this return commit restores the previously verified
source state. The conditional payout-flow identity remains unimplemented.

#### 24.3.1 Exact failed Lean proof preserved verbatim

The implementation attempt was:

```lean
/-- Fixed-date conditional means of a constant-coefficient GBM value under
the reinvested-wealth unit martingale. No positivity of `V₀` is assumed. -/
theorem gbmValue_conditional_mean_Q_nonneg
    {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (V₀ μ σ d r : ℝ) {T s u : ℝ≥0}
    (hsu : s ≤ u) (huT : u ≤ T)
    (hM : Martingale
      (fun v : ℝ≥0 => fun ω =>
        Real.exp (-(r-d) * ((min v T : ℝ≥0) : ℝ)) *
          gbmValue 1 μ σ X (min v T) ω) F Q) :
    Q[gbmValue V₀ μ σ X u | F s] =ᵐ[Q]
      fun ω => Real.exp ((r-d) * ((u : ℝ)-(s : ℝ))) *
        gbmValue V₀ μ σ X s ω := by
  have hsT : s ≤ T := hsu.trans huT
  have hu : (min u T : ℝ≥0) = u := min_eq_left huT
  have hs : (min s T : ℝ≥0) = s := min_eq_left hsT
  have hcond := hM.condExp_ae_eq hsu
  simp only [hu, hs] at hcond
  have hpull : Q[(fun ω =>
      Real.exp (-((r-d)*(u : ℝ))) *
        gbmValue 1 μ σ X u ω) | F s] =ᵐ[Q]
      fun ω => Real.exp (-((r-d)*(u : ℝ))) *
        Q[gbmValue 1 μ σ X u | F s] ω :=
    condExp_smul (μ := Q) (Real.exp (-((r-d)*(u : ℝ))))
      (gbmValue 1 μ σ X u) (F s)
  have hunit :
      Q[gbmValue 1 μ σ X u | F s] =ᵐ[Q]
        fun ω => Real.exp ((r-d)*((u : ℝ)-(s : ℝ))) *
          gbmValue 1 μ σ X s ω := by
    filter_upwards [hcond, hpull] with ω hc hp
    calc
      Q[gbmValue 1 μ σ X u | F s] ω
        = Real.exp ((r-d)*(u : ℝ)) *
            (Real.exp (-((r-d)*(u : ℝ))) *
              Q[gbmValue 1 μ σ X u | F s] ω) := by
                rw [show Real.exp ((r-d)*(u : ℝ)) *
                    Real.exp (-((r-d)*(u : ℝ))) = 1 by
                  rw [← Real.exp_add,
                    show (r-d)*(u:ℝ)+-((r-d)*(u:ℝ))=0 by ring,
                    Real.exp_zero]
                  ring]
      _ = Real.exp ((r-d)*(u : ℝ)) *
            (Real.exp (-((r-d)*(s : ℝ))) *
              gbmValue 1 μ σ X s ω) := by rw [hp, hc]
      _ = Real.exp ((r-d)*((u : ℝ)-(s : ℝ))) *
            gbmValue 1 μ σ X s ω := by
              rw [Real.exp_add]
              congr 1
              ring
  have hsmul := condExp_smul (μ := Q) (V₀)
    (gbmValue 1 μ σ X u) (F s)
  have hgbm : gbmValue V₀ μ σ X u =
      fun ω => V₀ * gbmValue 1 μ σ X u ω := by
    funext ω
    simp [gbmValue]
  calc
    Q[gbmValue V₀ μ σ X u | F s]
      =ᵐ[Q] V₀ • Q[gbmValue 1 μ σ X u | F s] :=
        (condExp_congr_ae hgbm).trans hsmul.symm
    _ =ᵐ[Q] fun ω => V₀ *
        (Real.exp ((r-d)*((u:ℝ)-(s:ℝ))) *
          gbmValue 1 μ σ X s ω) := hunit.const_mul V₀
    _ =ᵐ[Q] fun ω => Real.exp ((r-d)*((u:ℝ)-(s:ℝ))) *
        gbmValue V₀ μ σ X s ω := by
          filter_upwards with ω
          simp [gbmValue]
          ring
```

### 27.2 Exact second-run remaining goals

Run:
https://github.com/andreasloe/formal-mathfin/actions/runs/51796815951

The remaining first goal in the unit-scaling proof was:

```text
⊢ Real.exp 0 = 1
```

It occurred after the attempt to prove

```text
Real.exp (ρ * ↑u) * Real.exp (-ρ * ↑u) = 1
```

The next exact rewrite failure was:

```text
Tactic rewrite failed: Did not find occurrence of
  Real.exp (ρ * ↑u) * Real.exp (-ρ * ↑u)
in
  gbmValue 1 μ σ X u ω =
    Real.exp (ρ * ↑u) *
          (Real.exp (-ρ * ↑u) * gbmValue 1 μ σ X u ω)
```

The second cycle also retained three identical axiom-report entries for the
single declaration. These were artifacts of the source-edit attempt and were
not verified theorem facts.

### 27.3 Bounded stop and rollback

No third proof attempt or verification run was performed. The working source
was restored exactly to `c210dd2800499f771a6f91dbdfcbed2bdda7700e`:

- no `gbmValue_conditional_mean_Q_nonneg` declaration remains;
- no conditional payout-flow wrapper was added;
- no gains-EMM theorem changed;
- no upstream or discrete-time DCF file changed.

The remaining mathematical identity is still exactly
`E_t^Q[V_s]=exp((r-d)(s-t))V_t`.

## 29. Work package 3b.1 — Targeted repair result

### 29.1 Attempted source repair

The source edit recovered the second-attempt theorem block and replaced the
unit-scaling normalization with:

```lean
  have hexp : Real.exp (ρ * (u : ℝ)) *
      Real.exp (-ρ * (u : ℝ)) = 1 := by
    rw [← Real.exp_add, show ρ * (u : ℝ) + -ρ * (u : ℝ) = 0 by ring,
      Real.exp_zero]
```

It retained exactly one theorem declaration and exactly one axiom-report
entry. No payout-flow wrapper or gains-EMM theorem was changed.

The complete theorem was the exact second-attempt block documented in
Section 27.1, with this normalization replacement.

### 29.2 Verification result

- Workflow: `51798822497`
- URL:
  https://github.com/andreasloe/formal-mathfin/actions/runs/51798822497
- Commit checked: `4c2737f915bd6ffb069543cd884566ef064325dc`
- Pricing-import build: success
- Overall DCF check: failure

The exact remaining compiler error was:

```text
ConstantCoefficientP.lean:438:8: error:
Tactic rewrite failed: Did not find an occurrence of the pattern
  Real.exp (ρ * ↑u) * Real.exp (-ρ * ↑u)
in the target expression
  gbmValue 1 μ σ X u ω =
    Real.exp (ρ * ↑u) *
      (Real.exp (-ρ * ↑u) * gbmValue 1 μ σ X u ω)
```

The surrounding goal is already in the unit-scaling proof:

```lean
⊢ gbmValue 1 μ σ X u ω =
    Real.exp (ρ * ↑u) *
      (Real.exp (-ρ * ↑u) * gbmValue 1 μ σ X u ω)
```

The standalone normalization lemma is not matched as a rewrite in the
current target because the two exponentials are nested in a product.

The theorem reported `sorryAx` in the failed elaboration. This is not a
verified theorem result.

### 29.3 Rollback

Per the user instruction, no third implementation or verification attempt was
performed. The source was restored exactly to
`c210dd2800499f771a6f91dbdfcbed2bdda7700e`:

- no conditional-mean declaration remains;
- no conditional-mean axiom-report entry remains;
- no payout-flow wrapper or gains-EMM theorem changed;
- no upstream or discrete-time DCF file changed.

## 28. Work package 3b.1 — Targeted repair

The source edit on this work package recovers the second-attempt theorem block
and addresses only the concrete normalization and duplicate-entry issues:

```lean
have hexp : Real.exp (ρ * (u : ℝ)) *
    Real.exp (-ρ * (u : ℝ)) = 1 := by
  rw [← Real.exp_add, show ρ * (u : ℝ) + -ρ * (u : ℝ) = 0 by ring,
    Real.exp_zero]
```

The file now contains exactly one declaration and exactly one
`#print axioms` entry for `gbmValue_conditional_mean_Q_nonneg`.

The source diff is restricted to this theorem and its single axiom-report
entry. No payout-flow wrapper or gains-EMM theorem was changed.

## 25. Work package 3b.1 — Correct fixed-date conditional mean

### 25.1 Diagnosis

The previous proof failed by introducing a redundant unit-value conditional
calculation around `condExp_smul`. The exact `hcond` already has the
right discounted unit martingale shape:

```lean
Q[(fun ω => exp(-(r-d)*u*? ) * gbmValue 1 ... u ω) | F s]
  = exp(-(r-d)*s) * gbmValue 1 ... s
```

The more reliable route is the specialization already proved in
`FiniteLiquidation.lean:423–460`:

1. Use `hM.condExp_ae_eq hsu` to obtain the discounted unit conditional mean.
2. Rewrite `gbmValue 1 u` as a deterministic scalar times that discounted
   unit process with `condExp_smul`.
3. Combine the two event-wise equalities and pull out `V₀` with
   `condExp_smul`.

This avoids the failed construction that tried to identify
`Q[gbmValue 1 u |F s]` by multiplying the discounted conditional expectation
by an inverse exponential and then using `condExp_congr_ae`.

### 25.2 Implementation in this work package

The corrected declaration specializes the existing pattern and retains the
signed initial value. It is inserted next to
`gbmValue_reinvested_martingale_Q_nonneg`.

## 26. Work package 3b.1 — Corrected fixed-date conditional mean

### 26.1 Source status

The corrected `gbmValue_conditional_mean_Q_nonneg` implementation follows
the exact pattern in `FiniteLiquidation.lean:423–460`:

1. Obtain
   \[
   Q[e^{-ρu}V^1_u\mid F_s]
   =e^{-ρs}V^1_s
   \]
   by specializing `hM.condExp_ae_eq hsu`.
2. Rewrite
   `V^1_u = exp(ρu) • exp(-ρu)V^1_u`.
3. Apply `condExp_smul` at scalar `exp(ρu)`.
4. Combine pointwise with `hMcond` and exponential algebra.
5. Use `gbmValue V₀ = V₀ * gbmValue 1` and
   `condExp_smul V₀` for arbitrary signed `V₀`.

The old attempted proof used a separate inverse-scaling construction and
was not specialized to the established lemma pattern. The corrected proof
does not use that construction.

### 26.2 Preservation

- The conditional payout-flow wrapper is not implemented.
- `gbmValue_discounted_gains_isEMM_Q_nonneg` is unchanged.
- No process-level proportionality or levered dynamics is added.
- No positivity assumption or general-purpose library extension is used.
- No upstream or discrete-time DCF file is modified.

The source is currently unverified after this implementation and will receive
at most one concrete verification attempt under this work package.

## 27. Work package 3b.1 — Second verification and bounded stop

### 27.1 Corrected second attempt

The second attempt replaced the old proof and removed the duplicate declaration,
but the source diff accidentally retained three `#print axioms` entries for
the same declaration before the final axiom report section.

The exact theorem block attempted was:

```lean
/-- Fixed-date conditional means of a constant-coefficient GBM value under
the reinvested-wealth unit martingale. No positivity of `V₀` is assumed. -/
theorem gbmValue_conditional_mean_Q_nonneg
    {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (V₀ μ σ d r : ℝ) {T s u : ℝ≥0}
    (hsu : s ≤ u) (huT : u ≤ T)
    (hM : Martingale
      (fun v : ℝ≥0 => fun ω =>
        Real.exp (-(r - d) * ((min v T : ℝ≥0) : ℝ)) *
          gbmValue 1 μ σ X (min v T) ω) F Q) :
    Q[gbmValue V₀ μ σ X u | F s] =ᵐ[Q]
      fun ω => Real.exp ((r - d) * ((u : ℝ) - (s : ℝ))) *
        gbmValue V₀ μ σ X s ω := by
  let ρ : ℝ := r - d
  have hsT : s ≤ T := hsu.trans huT
  have hMcond :
      Q[(fun ω =>
        Real.exp (-ρ * (u : ℝ)) *
          gbmValue 1 μ σ X u ω) | F s] =ᵐ[Q]
        fun ω => Real.exp (-ρ * (s : ℝ)) *
          gbmValue 1 μ σ X s ω := by
    have h := hM.condExp_ae_eq hsu
    simpa only [min_eq_left huT, min_eq_left hsT] using h
  have hVarg :
      (fun ω => gbmValue 1 μ σ X u ω) =
        Real.exp (ρ * (u : ℝ)) •
          (fun ω => Real.exp (-ρ * (u : ℝ)) *
            gbmValue 1 μ σ X u ω) := by
    funext ω
    simp only [Pi.smul_apply, smul_eq_mul]
    have hexp : Real.exp (ρ * (u : ℝ)) *
        Real.exp (-ρ * (u : ℝ)) = 1 := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have hVce := condExp_smul (μ := Q) (Real.exp (ρ * (u : ℝ)))
    (fun ω => Real.exp (-ρ * (u : ℝ)) *
      gbmValue 1 μ σ X u ω) (F s)
  rw [← hVarg] at hVce
  have hVcond :
      Q[(fun ω => gbmValue 1 μ σ X u ω) | F s] =ᵐ[Q]
        fun ω => Real.exp (ρ * ((u : ℝ) - (s : ℝ))) *
          gbmValue 1 μ σ X s ω := by
    have hexp :
        Real.exp (ρ * (u : ℝ)) *
          Real.exp (-ρ * (s : ℝ)) =
        Real.exp (ρ * ((u : ℝ) - (s : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    filter_upwards [hVce, hMcond] with ω hce hm
    simp only [Pi.smul_apply, smul_eq_mul] at hce
    calc
      Q[(fun ω => gbmValue 1 μ σ X u ω) | F s] ω
        = Real.exp (ρ * (u : ℝ)) *
            Q[(fun ω => Real.exp (-ρ * (u : ℝ)) *
              gbmValue 1 μ σ X u ω) | F s] ω := hce
      _ = Real.exp (ρ * (u : ℝ)) *
            (Real.exp (-ρ * (s : ℝ)) *
              gbmValue 1 μ σ X s ω) := by rw [hm]
      _ = Real.exp (ρ * ((u : ℝ) - (s : ℝ))) *
            gbmValue 1 μ σ X s ω := by
        calc
          _ = (Real.exp (ρ * (u : ℝ)) *
                Real.exp (-ρ * (s : ℝ))) *
              gbmValue 1 μ σ X s ω := by ring
          _ = _ := by rw [hexp]
  have hgbm : gbmValue V₀ μ σ X u =ᵐ[Q]
      fun ω => V₀ * gbmValue 1 μ σ X u ω :=
    ae_of_all Q fun ω => by simp [gbmValue]
  calc
    Q[gbmValue V₀ μ σ X u | F s]
      =ᵐ[Q] Q[(fun ω => V₀ * gbmValue 1 μ σ X u ω) | F s] :=
        condExp_congr_ae hgbm
    _ =ᵐ[Q] V₀ • Q[(fun ω => gbmValue 1 μ σ X u ω) | F s] :=
        condExp_smul (μ := Q) V₀
          (gbmValue 1 μ σ X u) (F s)
    _ =ᵐ[Q] fun ω =>
        Real.exp (ρ * ((u : ℝ) - (s : ℝ))) *
          gbmValue V₀ μ σ X s ω := by
      filter_upwards [hVcond] with ω hω
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hω]
      simp [gbmValue]
      ring
```

### 26.3 First and second attempt record

The first verification cycle failed on three concrete issues:

1. the file contained two declarations with the same name;
2. `hVarg` used an overly specific rewrite of `Real.exp` products;
3. the signed-GBM equality was passed as a pointwise equality to
   `condExp_congr_ae`, where an a.e. equality was required.

The second implementation addresses all three:

- only one `gbmValue_conditional_mean_Q_nonneg` declaration remains;
- `hVarg` uses `exp(a)*exp(-a)=1` followed by `ring`;
- the signed-GBM relation is `=ᵐ[Q]`;
- the proof follows the established two-stage unit-martingale pattern.

No payout-flow wrapper or gains-EMM change is included in this attempt.

The proof contains only:

- `hM.condExp_ae_eq`;
- `condExp_smul`;
- `condExp_congr_ae`;
- `Real.exp_add` and ring algebra;
- no positivity or new measure assumption.

## 30. Work package 4a — Simultaneous proportionality preparation

### 30.1 Fixed-date valuation result

The exact fixed-`t` proportionality is provided by
`finite_liquidation_from_gains_nnreal` in
`MathFinLib/Pricing/DCF/Continuous/FiniteLiquidation.lean:1045`.
Its conclusion for the specified `t≤T` is:

```lean
∀ᵐ ω ∂Q,
  L t ω =
    multiple (fun _ : ℝ => d) (fun _ : ℝ => τ*r*l)
      (T : ℝ) (t : ℝ) * V t ω
```

The deterministic factor is:

```lean
def multiple (d b : ℝ → ℝ) (T t : ℝ) : ℝ :=
  (uplift (b-d) 0 T + ∫ s in t..T, uplift (b-d) 0 s * d s) /
    uplift (b-d) 0 t
```

The existing `multiple_formula` declaration gives:

```lean
multiple d b T t =
  (∫ s in t..T, uplift (b-d) t s * d s) + uplift (b-d) t T
```

For constant `d` and `b=τ*r*l`, this specializes to:

```math
F(t)=
\int_t^T e^{(b-d)(s-t)}d\,ds+e^{(b-d)(T-t)},
```

where `b=τ*r*l`. Equivalently:

```lean
F t = multiple (fun _ : ℝ => d)
    (fun _ : ℝ => τ*r*l) (T : ℝ) (t : ℝ)
```

The factor is only evaluated on real-valued deterministic time for the
existing `multiple` and `uplift` declarations.

### 30.2 Continuity of the deterministic factor

`multiple_deriv` proves:

```lean
HasDerivAt (multiple d b T) ((d t-b t)*multiple d b T t-d t) t
```

for continuous `d` and `b`. It follows by `uplift_deriv` and
interval differentiation. Constants are continuous, so
`multiple (fun _ => d) (fun _ => τ*r*l) T` is continuous on the relevant
real interval.

Lean conclusion:

```lean
Continuous fun t : ℝ => F t
```

No extra economic or mathematical assumption is needed for factor
continuity: it follows from the existing representation and
`multiple_deriv`.

### 30.3 Existing path regularity

The unlevered process in the explicit constant-coefficient model is

```lean
gbmValue V₀ μ σ X u ω =
  V₀*Real.exp((μ-σ^2/2)*(u:ℝ)+σ*X u ω).
```

Given `hXcont : ∀ ω, Continuous fun u : ℝ≥0 => X u ω`, every explicit
`gbmValue V₀ μ σ X · ω` path is continuous. The existing
`gbmValue_flow_path` declaration already proves continuous real-valued
integrands in the payout terms, but it does not itself prove process-level
continuity of the levered value.

The general `finite_liquidation_from_gains_nnreal` statement does not
contain:

- `∀ ω, Continuous (fun t => L t ω)`;
- `∀ ω, Continuous (fun t => V t ω)`;
- a continuous modification of `L`;
- an `IsCadlag` or `IsContinuous` process hypothesis.

The only path assumptions in that theorem are:

- `hQflowPath` for the unlevered payout;
- `hpath` for the cumulative levered-flow integrand;
- `hcy : ∀ᵐ ω, Continuous (fun s => y s ω)`;
- `hc : ∀ᵐ ω, Continuous (fun s => p s ω) ∧ Continuous (fun s => q s ω)`;
- terminal equality `L T =ᵐ[Q] V T`;
- fixed-time adaptedness and integrability.

`y`, `p`, and `q` are continuous versions of conditional or discounted
conditional expressions. They do not establish continuity of the original
`L` process.

### 30.4 Existing countable-dense argument

The fixed-`t` theorem `liquidation_from_cutoff_nnreal` first obtains:

```lean
obtain ⟨D, hD, hsub, hdense⟩ :=
  TopologicalSpace.exists_countable_dense_subset
    (Set.Icc (t:ℝ) (T:ℝ))
```

It then proves:

```lean
∀ᵐ ω ∂Q, ∀ s ∈ D,
  p s ω = q s ω ∧
  q s ω = uplift (-d) (t:ℝ) s * V t ω
```

using `ae_ball_iff hD` to exchange a countable set and the exceptional
null set.

The closure argument on the continuous paths `p` and `q` proves

```lean
p s ω = q s ω
q s ω = uplift (-d) (t:ℝ) s * V t ω
```

for every real `s∈Icc t T`, outside the fixed-`t` null set.

This proves simultaneous equality on the full compact time interval for
one fixed valuation date `t`. It does not prove an identity with a
different valuation date at all simultaneous dates.

### 30.5 Simultaneous extension

Let

```math
C(t,\omega)=F(t)V_t^U(\omega),
\qquad F(t)=multiple(d,\tau rl,T,t).
```

Suppose there is a fixed-date proportionality theorem for every
`t≤T`:

```lean
(hfixed : ∀ t≤T, ∀ᵐ ω ∂Q,
  L t ω = F t * V t ω)
```

The countable-dense step can combine the countably many dense fixed-date
equalities if the dense set is countable and the fixed proof is
instantiated for each dense date.

However, `hfixed` itself is not present as a simultaneous hypothesis:
the present fixed-`t` theorem must be instantiated at each date. It is
conclusion-framed and may have parameter-dependent hypotheses.

Even if

```text
∀t≤T, L_t=F(t)V_t  Q-a.e.
```

is obtained, simultaneity on all `t` still requires path regularity.

For a uniform null set:

1. Let `D` be countable and dense in `[0,T]`.
2. Obtain a common null set for all `q∈D` using `ae_ball_iff`.
3. If `L` and `C` are continuous paths outside that null set, the dense
   equalities extend to every `t≤T`.

Without continuity of `L`, the dense set alone does not identify
intermediate times.

### 30.6 Indistinguishability versus modification

Mathlib provides:

```lean
def ProbabilityTheory.Indistinguishable
    (P : Measure Ω) (X Y : ι→Ω→E) : Prop :=
  ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω
```

with notation `X ≡ᵐ[P] Y`.

It is appropriate for the desired conclusion:

```lean
L ≡ᵐ[Q] fun t ω => F t * V t ω
```

For fixed times, `Indistinguishable.ae_eq_eval` is useful.
There is no existing DCF declaration establishing this process-level
identity. A small local dense-continuity lemma would suffice once the
required path continuity is available.

A modification is weaker:

```text
for each t, L t = C t Q-a.e.
```

Indistinguishability is stronger:

```text
outside one null set, L t=C t for every t.
```

A continuous modification can make a process continuous but does not by
itself repair a missing fixed-date proportionality proof. Conversely,
indistinguishability alone does not prove that an arbitrary process has
continuous paths; it must use or construct continuous versions.

### 30.7 Levered continuity obstruction

Continuity of `L` is not an explicitly available result.

The current model supplies:

- `hA_L` as a cumulative integral representation;
- `hpath` as interval integrability of the cumulative integrand;
- `hcy` and `hc` as continuity of conditional versions;
- `hterminal` only at time `T`;
- no `∀ω, Continuous (fun t=>L tω)`;
- no guaranteed continuous modification of `L`.

Consequently, the explicit GBM value gives unlevered path continuity,
and `F` is continuous, but neither implies continuity of `L`.
The cumulative integral `A_L` could become continuous if `V` and `L`,
and the integrand, had appropriate path regularity, but this is not
established here.

Therefore the present exact Lean plan should not silently add
`∀ω, Continuous (fun t=>L tω)`.

### 30.8 Concrete Lean implementation plan

A future implementation, after a separate authorization, could add:

1. `multiple_continuous_const` in `FiniteLiquidation.lean`:

```lean
theorem multiple_continuous_const (d b : ℝ) (T : ℝ) :
    Continuous fun t : ℝ =>
      multiple (fun _ : ℝ => d) (fun _ : ℝ => b) T t
```

derive by `multiple_deriv` and
`continuous_iff_continuousAt`.

2. `gbmValue_continuous` in `ConstantCoefficientP.lean`:

```lean
theorem gbmValue_continuous {X : ℝ≥0→Ω→ℝ}
    (hXc : ∀ω, Continuous fun t:ℝ≥0=>X tω)
    (V₀ μ σ:ℝ) :
    ∀ω, Continuous fun t:ℝ≥0=>gbmValue V₀ μ σ X t ω
```

This is established from the explicit exponential representation.

3. `continuous_process_agree_dense` in `FiniteLiquidation.lean`:

```lean
theorem continuous_process_agree_dense
    {X Y : ℝ≥0→Ω→ℝ} {T : ℝ≥0}
    (hX : ∀ω, Continuous fun t:ℝ≥0=>X tω)
    (hY : ∀ω, Continuous fun t:ℝ≥0=>Y tω)
    (D : Set ℝ≥0) (hDcount : D.Countable)
    (hDense : Dense D)
    (hDenseEq : ∀ᵐω∂Q, ∀t∈D, t≤T→X tω=Y tω) :
    ∀ᵐω∂Q, ∀t≤T, X tω=Y tω
```

Use `ae_ball_iff` for a common null set and the same dense-closure
pattern already used in `liquidation_from_cutoff_nnreal`.

4. `levered_proportional_process_nnreal`, only if continuity or a proved
continuous modification of `L` is supplied:

```lean
theorem levered_proportional_process_nnreal
    (V L : ℝ≥0→Ω→ℝ) {T : ℝ≥0} (d b : ℝ)
    (hV : ∀ω, Continuous fun t:ℝ≥0=>V tω)
    (hL : ∀ω, Continuous fun t:ℝ≥0=>L tω)
    (hfixed : ∀t≤T, ∀ᵐω∂Q,
      L tω=multiple (fun _:ℝ=>d) (fun _:ℝ=>b) T t*V tω) :
    ∀ᵐω∂Q, ∀t≤T,
      L tω=multiple (fun _:ℝ=>d) (fun _:ℝ=>b) T t*V tω
```

The `hfixed` premise is not currently proved simultaneously. It must be
obtained from the parameterized fixed-date theorem and checked for every
needed `t`.

If a continuous modification `Lc` is proved instead of path continuity,
the plan becomes:

```text
Lc ≡ᵐ[Q] L
hfixed for L or equivalently for Lc
Lc and C are continuous
agree on a dense set
Lc ≡ᵐ[Q] C
L ≡ᵐ[Q] C
```

This is the appropriate `Indistinguishable` route, but it requires:

- a result proving `Lc` is a modification/continuous modification;
- transfer of the fixed-date relation to `Lc`;
- no silent assumption of `L` continuity.

### 30.9 Obstacle and stopping point

No new mathematical proof or Lean implementation was performed. The
obstacle to simultaneous proportionality is precise:

> The current fixed-date result establishes the proportionality identity
> one valuation date at a time. It supplies continuous conditional versions
> and a dense-subset argument for fixed `t`, but it supplies neither
> simultaneous fixed-date proportionality nor continuity of the original
> levered process `L`.

Without one of

- `∀ω, Continuous (fun t=>L tω)`;
- a proved continuous modification of `L`;
- or a separate theorem deriving path continuity of `L`,

the countable-dense argument cannot strengthen fixed-date identities to
the required indistinguishability result.

## 31. Revised research scope — finite-horizon constant-coefficient WACC

The research objective is now restricted to the continuous-time WACC formula
for a finite horizon in the constant-coefficient GBM model.

The target is the WACC valuation

\[
V_t^L =
\int_t^T e^{-(k^U-\tau r l)(s-t)}
E_t^P[X_s]\,ds
+
e^{-(k^U-\tau r l)(T-t)}
E_t^P[H],
\]

with

\[
k^U=\mu+d,
\]

constant payout yield \(d\), constant unlevered drift \(\mu\), risk-free
rate \(r\), tax rate \(\tau\), and debt ratio \(l\). The term \(\tau rl\)
is not the levered payout yield and must remain explicit in the discount
rate.

### 31.1 Preserve existing formalized results

No prior formalized result is to be replaced or deleted. The handover and
repository continue to preserve:

- the finite-liquidation common-market theorem
  `finite_liquidation_from_gains_nnreal`;
- the fixed-date proportional-factor result
  `liquidation_from_cutoff_nnreal`;
- the deterministic factor `multiple d b T t`;
- the conditional-price and finite-time valuation declarations in
  `FiniteLiquidation.lean`;
- the P/Q constant-coefficient GBM results in
  `ConstantCoefficientP.lean`;
- all previous conditional-payout, Itô-migration, compatibility,
  verification, and proportionality attempts.

The revised objective is a new research direction, not a replacement of these
formalized results.

### 31.2 Establish the valuation formula

The immediate mathematical objective is to establish the formula with
discount rate \(k^U-\tau rl\) from the existing fixed-date conditional
prices and finite-liquidation theory.

Relevant declarations include:

- `multiple`
- `multiple_formula`
- `discounted_price_nnreal`
- `liquidation_from_cutoff_nnreal`
- `finite_liquidation_from_gains_nnreal`
- `gbmValue_reinvested_martingale`
- `gbmValue_reinvested_martingale_Q_nonneg`

The formula may use fixed-date conditional expectations and a fixed valuation
date. It should not require simultaneous process proportionality.

### 31.3 Connect WACC to conditional expected returns

The preferred derivation route is to investigate whether the conventional
WACC formula follows directly from conditional expected returns:

\[
k^{WACC}
=k^U-\tau r l
=k^U-\text{tax-shield return term}.
\]

The candidate route uses:

1. conditional expectations of unlevered and levered payments;
2. the debt-tax contribution \(\tau rl\);
3. the fixed-date DCF equation;
4. deterministic factor/discount algebra;
5. the existing `multiple_formula` representation.

It must be established whether

\[
\text{levered expected return}
=k^U-\tau rl
\]

follows from already stated conditional-return identities rather than being
assumed. It should not introduce a levered drift definition as a
substitute for a missing proof.

No Itô calculus is required for this connection if the existing conditional
martingale/discounted-price identities and fixed-date WACC algebra are
sufficient.

### 31.4 Explicit deferrals

The following work is deferred and must not be pursued as part of the
WACC-first objective:

- explicit unlevered gains EMM construction;
- simultaneous process-level levered/unlevered proportionality;
- `V_t^L=F(t)V_t^U` as an indistinguishability result;
- the removed `gbmValue_relative_drift` Itô decomposition;
- levered process dynamics and levered drift;
- TCF as a separate valuation approach;
- APV;
- FTE;
- time-dependent coefficients;
- infinite-horizon extensions;
- further generalizations beyond the concrete finite-horizon
  constant-coefficient GBM model.

### 31.5 Outstanding proof assumptions

The WACC derivation must distinguish:

- economic assumptions:
  fixed finite horizon, constant coefficients, common market, fixed debt
  ratio, deductibility represented by \(\tau rl\);
- mathematical regularity:
  conditional-measure versions, finite integrability, pathwise interval
  integrability, terminal payment measurability;
- formalized conclusions:
  fixed-date valuation, martingale identities, existing
  `multiple_formula`;
- remaining obligations:
  a direct conditional-expected-return derivation of
  \(k^U-\tau rl\), and a complete finite-horizon Lean statement if
  implementation is later authorized.

No positivity of the initial firm value is assumed merely to simplify the
proof.

### 31.6 Next work-package boundary

Any future implementation must start with the smallest fixed-date conditional
WACC result. It must not begin with conditional payout Fubini, Itô calculus,
simultaneous proportionality, levered dynamics, TCF/APV/FTE or time-dependent
extensions.

## 32. Definitive WACC research scope

This section supersedes all earlier scopes where they conflict. The research
objective is solely the finite-horizon, constant-coefficient GBM WACC
valuation. No other valuation approach is authorized.

### 32.1 Target valuation

For fixed real valuation date `t` and finite horizon `T`,

\[
V_t^L=
\int_t^T e^{-(k^U-\tau rl)(s-t)}E_t^P[X_s]\,ds
+e^{-(k^U-\tau rl)(T-t)}E_t^P[H],
\]

with

\[
k^U=\mu+d,\qquad k^{WACC}=\mu+d-\tau rl.
\]

The result must be a fixed-date conditional valuation formula. It does not
require an interpretation of \(k^{WACC}\) as a weighted average of equity
and debt costs.

### 32.2 Relevant theorem

The principal existing theorem is
`finite_liquidation_from_gains_nnreal` in
`MathFinLib/Pricing/DCF/Continuous/FiniteLiquidation.lean:1045`.

It takes:

```lean
(V L A_U A_L : ℝ≥0 → Ω → ℝ) (μ d r τ l : ℝ)
{t T : ℝ≥0} (ht : t ≤ T)
```

and assumes:

- a common `IsEMM F P` for the unlevered and levered discounted gains;
- an explicit cumulative unlevered payout representation `A_U`;
- unlevered value/payout adaptedness and integrability;
- pathwise interval integrability of unlevered payouts;
- interval payout integrability under `Q`;
- conditional payout Fubini;
- continuous versions of fixed-date unlevered conditional means;
- levered cumulative-payout representation and regularity;
- fixed-date conditional-price versions;
- continuity of those conditional versions;
- terminal equality `L T =ᵐ[Q] V T`;
- P/Q reinvested-wealth premises used in the proof.

Its conclusion for the specified fixed valuation date is the finite-life
constant-coefficient levered-price valuation with discount factor

\[
e^{-((\mu+d)-\tau rl)(s-t)}
\]

and also expresses the payout integral in terms of the fixed-date conditional
versions.

The existing result is therefore already close to the desired WACC theorem.
It has not been reduced to the smallest concise GBM-only theorem.

### 32.3 Economic assumptions

Economic assumptions include:

- the finite horizon \(T\);
- constant unlevered drift \(\mu\), payout yield \(d\), risk-free rate \(r\),
  tax rate \(\tau\), and debt ratio \(l\);
- the explicit GBM law of the unlevered value;
- the common equivalent martingale measure for both firms’ discounted gains;
- the cumulative levered tax/payout representation;
- the common pre-distribution terminal payment \(L_T=V_T^U\);
- the P-side reinvested-wealth martingale when it is used as a market
  assumption rather than derived;
- the no-additional-proportionality/no-simultaneous-path-position scope.

The common EMM remains an economic market assumption. The value of the
discounted final payment and operating payout are economic interpretation,
not regularity assumptions.

### 32.4 Mathematical regularity conditions

Mathematical regularity conditions include:

- measurable sections and adapted processes;
- continuous Brownian paths in the explicit GBM specialization;
- joint measurability of the payout process;
- interval integrability and finite product integrability;
- integrability of cumulative payouts;
- terminal measurability;
- measurable/continuous versions of conditional expectations;
- conditional Fubini;
- equivalence/absolute continuity between P and Q;
- finite-horizon stopping and cutoff conventions.

No positivity of the initial firm value is needed.

### 32.5 Derivable from the GBM model

The following properties are already formalized or are mechanically derivable
from the explicit GBM model:

- `gbmValue` is continuous pathwise when the Brownian process has continuous
  paths;
- payout paths are continuous and interval-integrable;
- cumulative discounted payouts are adapted;
- the signed-GBM absolute moment
  \[
  E^Q|V_s^U|=|V_0^U|e^{(r-d)s};
  \]
- finite-horizon product integrability of payouts;
- P-side constant-coefficient reinvested-wealth martingale;
- fixed-date P and Q reinvested-wealth/discounted-value conditional identities;
- `discounted_price_nnreal`;
- `gbmValue_discounted_price`.

The common EMM, terminal-payment interpretation, and levered cumulative
payout representation are not consequences of the GBM law alone.

### 32.6 Conditional payout identities

The theorem has two distinct conditional-payout roles:

1. **Valuation regularity**

   The right-side value integral and conditional expected flows require a
   conditional integration identity for the unlevered payout. This must be
   stated or derived as part of the concrete valuation specialization.

2. **EMM construction**

   The `hQconditionalFubini` hypothesis in
   `finite_liquidation_from_gains_nnreal` is used to derive the unlevered
   reinvested-wealth martingale from the unlevered gains EMM. It belongs to
   construction of the equivalent-measure bridge, not to the elementary
   fixed-date `discounted_price_nnreal` declaration.

The existing payout-flow hypothesis
`hQflowCond` in `gbmValue_discounted_gains_isEMM_Q_nonneg` is correspondingly
an EMM-construction regularity premise.

For a concise final valuation theorem, a reasonable architecture is:

- keep the common gains EMM as a market assumption;
- accept or directly derive the reinvested-wealth martingales;
- state only valuation regularity needed to form and exchange conditional
  expected payouts;
- avoid re-proving the explicit unlevered gains EMM construction.

Conditional-payout Fubini may remain an independent regularity hypothesis
until it is derived from the explicit GBM model.

### 32.7 Concise final theorem

A concrete final theorem should specialize
`finite_liquidation_from_gains_nnreal` to

\[
d(s)=d,\quad
r(s)=r,\quad
\tau(s)=\tau,\quad
l(s)=l,\quad
b(s)=\tau rl,
\]

and conclude:

\[
L_t=
\int_t^T
e^{-(\mu+d-\tau rl)(s-t)}
(d\,V_s^U)\,ds
+e^{-(\mu+d-\tau rl)(T-t)}H
\]

or, as an expected conditional-value form,

\[
V_t^L=
\int_t^T
e^{-(\mu+d-\tau rl)(s-t)}
E_t^P[X_s]\,ds
+e^{-(\mu+d-\tau rl)(T-t)}E_t^P[H].
\]

The first statement should use the existing cumulative-payout representation
and terminal equality. The second statement should use existing
`discounted_price_nnreal`/`gbmValue_discounted_price` conditional-value
identities for the concrete GBM process.

### 32.8 Verification status

- Last successful DCF verification: commit
  `e1e33dbe9bc8ffdd182974e82aa18b806367fc89`, workflow
  `51774793727`; all 74 historical axiom reports used only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Upstream-compatible branch verification: commit
  `74d841375e0729437f402851954f993d33b3b112`, workflow
  `51790462552`, all eight continuous DCF modules succeeded.
- Previous failed compatibility run: `51786273666`.
- Prior conditional-mean implementation attempts: `51793402295`,
  `51795795634`, `51796815951`, and `51798822497`.
- The conditional-mean attempts are unsuccessful and preserved in this
  handover; no such declaration is in the current source.
- No source or workflow verification was performed for the revised WACC scope.

### 32.9 Documentation consolidation

The remaining documentation work is:

1. update `README.md` to present the finite-horizon constant-coefficient
   WACC formula and distinguish it from TCF/APV/FTE;
2. update `PR_DRAFT.md` to mark the WACC-first objective, verified state,
   remaining regularity assumptions and explicit deferrals;
3. preserve attribution and the existing discrete-time DCF documentation;
4. do not claim a theorem is established until its Lean module compiles and
   the axiom report excludes `sorryAx`.

### 32.10 Definitive excluded work

Excluded:

- weighted-average interpretation;
- levered equity cost declarations;
- simultaneous proportionality;
- levered path continuity/process dynamics;
- Itô decomposition;
- explicit unlevered/leverage EMM construction;
- separate TCF, APV and FTE approaches;
- time-dependent coefficients;
- infinite horizons;
- further generalizations.


## 33. Source audit and minimal completion plan (2026-12-26)

This section supersedes conflicting statements in sections 31–32. ChatGPT inspected the actual theorem signature and proof in FiniteLiquidation.lean and the GBM bridge in ConstantCoefficientP.lean. No Lean source was changed or compiled.

### Findings

- finite_liquidation_from_gains_nnreal already proves the fixed-date physical-measure WACC valuation and proportionality, Q-a.e. (hence P-a.e. by equivalence). Its coefficients are already constants. No new constant-coefficient specialization of time-dependent coefficients is necessary.
- The first, unconditional realized-cash-flow formula in section 32.7 is incorrect in general and must not be a target. Use conditional expectations of operating cash flows and terminal payment only.
- hQconditionalFubini and hQconditionalMeanContinuous are actually consumed by discounted_gains_reinvested_martingale in the valuation proof, not merely by an optional construction of Q. The current theorem derives hQwealth; it does not assume it. Its docstring is stale.
- hf is a distinct conditional integration regularity package consumed by tcf_from_gains for levered discounted gains. Keep it unless a verified replacement is available.
- gbmValue_discounted_price and gbmValue_reinvested_martingale discharge the P-side conditional price and martingale for the explicit GBM. Do not re-prove these.
- The Girsanov construction results concern their specified Q, not an arbitrary common market EMM. Do not use them for the latter without justification.
- finite_wacc is a deterministic fixed-information-state valuation lemma; finite_adjustment is the separate return algebra. Neither needs new work.

### Proposed final theorem (mathematical statement, not compiled Lean)

Fix 0 <= t <= T, a filtered probability space with the existing filtered Brownian process, and V_s = gbmValue V0 μ σ X s. Assume the common equivalent gains martingale measure Q, the two cumulative payout representations (operating rate d V and levered rate d V + τ r l L), terminal equality L_T = V_T, and the mathematical regularity premises of finite_liquidation_from_gains_nnreal that are not discharged by existing GBM lemmas. Then Q-a.e., and equivalently P-a.e.,

\[
L_t=\int_t^T e^{-(\mu+d-\tau rl)(s-t)}d\,p_s\,ds+
e^{-(\mu+d-\tau rl)(T-t)}p_T,
\qquad p_s=E^P[V_s\mid\mathcal F_t]
\]

where p is a suitable continuous conditional version. This is the sole required valuation conclusion. No return interpretation or process-level identity is required.

### Implementation boundary

Prefer a wrapper in ConstantCoefficientP.lean around finite_liquidation_from_gains_nnreal: instantiate V with gbmValue, discharge hP with gbmValue_reinvested_martingale (check the exact uplift expression), project the second conjunct. Reuse existing adaptedness and path-integrability lemmas where immediate. Retain the remaining explicit regularity premises initially, including hQconditionalFubini, hQconditionalMeanContinuous, hf, and conditional versions p,q,y. If convenient define p_s = exp(μ(s-t)) V_t using gbmValue_discounted_price; do not make this a prerequisite to completion. The exact Lean wrapper signature and compilation remain pending.

Do not replace the common gains EMM with a stronger market assumption merely to shorten the proof. A direct Q wealth premise is an optional alternative only with explicit user approval; it is not the preferred route. Do not assume proportionality or the desired valuation as an input. Do not resume the failed Girsanov conditional-flow proof, Itô migration, or other excluded work. The existing general theorem is sufficient if a wrapper adds no scientific value; in that case document the GBM instantiation and stop after verification.

Next package: implement only the minimal wrapper, or report why the existing theorem suffices; verify affected modules and established DCF CI, inspect axioms, then consolidate documentation. Preserve all prior results and history. No PR. No new verification is claimed by this audit.


## 34. Concrete GBM wrapper submitted for verification

Source commit: c8d1c6be12263f7aad0059717aa24aa516869f18.
Added gbmValue_wacc_from_gains in ConstantCoefficientP.lean and its axiom report.
The wrapper substitutes gbmValue for V in the existing theorem, discharges hP
using gbmValue_reinvested_martingale, and projects the valuation conjunct.
All other premises are retained, including the common gains EMM and conditional
integration regularity. No existing declaration was removed or changed.
The push is intended to trigger the existing DCF workflow. No local Lean
compilation was available and no successful CI result is claimed yet.
Next: inspect the workflow for this exact source commit, repair only wrapper
errors if necessary, then consolidate README and PR_DRAFT after success.
Do not expand the research scope.

### 34.1 First CI repair

Run 51939706358 failed at ConstantCoefficientP.lean:677:31 (unexpected token `(`). The automated substitution of V also matched the initial-value binder V₀. Corrected that binder only in commit 05096783822c60d160a0d15884f92ba118c4613f. No mathematical changes. Await CI for the corrected source; further elaboration errors may surface. No verification claimed.

## 35. Verified completion of scoped objective

## Final research scope and verified result (2026-12-26)

The concrete finite-horizon constant-coefficient GBM WACC valuation is now verified in Lean: `gbmValue_wacc_from_gains` in ConstantCoefficientP.lean. For a fixed valuation date, with operating payout rate X_s = d V_s^U and common pre-distribution terminal value H, it establishes (using continuous conditional versions):

\[
V_t^L=\int_t^T e^{-(\mu+d-\tau rl)(s-t)} E_t^P[X_s]\,ds
+e^{-(\mu+d-\tau rl)(T-t)} E_t^P[H].
\]

The theorem is Q-a.e., hence P-a.e. by equivalence. The common gains EMM, payout representations, terminal equality and explicit conditional-integration regularity remain hypotheses. The physical-measure wealth martingale is derived from the GBM, and the Q-side wealth martingale is derived in the underlying valuation theorem. No weighted-average interpretation is claimed.

Verified source commit: 05096783822c60d160a0d15884f92ba118c4613f. [Workflow 51940579728](https://github.com/andreasloe/formal-mathfin/actions/runs/51940579728) succeeded for all eight research modules; 74 axiom reports, including the new theorem, contain only the standard axioms (propext, Classical.choice, Quot.sound); no sorryAx. This supersedes historical status statements below. No full repository build is claimed.

The scoped objective is met under the stated assumptions. Further regularity minimization, explicit EMM construction, weighted cost identities, levered dynamics, simultaneous proportionality, Itô migration and separate TCF/APV/FTE approaches are not completion requirements. Earlier results and historical notes are retained.

README.md and PR_DRAFT.md now lead with the verified result and preserve historical notes. Stop research expansion. Any further assumption audit is optional and requires a separate decision. No Lean source changes in this documentation package. No PR opened.


## 36. Pre-PR audit (2026-12-26; no PR authorized)

Compared authoritative upstream main e7e227c558e7872b67f41d176bc4a44e84270bb0
with the feature branch before this documentation commit. Merge base
01eb42bab7bf56bebcf56877094f72120dc58a34; 133 ahead, 482 behind.
The 15-file merge-base diff is confined to continuous DCF, its workflow,
handover and five added lines in root README. No discrete DCF changes.

Current upstream CONTRIBUTING.md requires lake build, lake lint,
python3 -m pytest tests/ -q, ledger status, architecture/router/doc/ratchet
checks and module conventions. The feature modules currently use standalone
imports and are absent from MathFinLib.lean; the dedicated eight-file CI
does not establish umbrella integration. Current comparator.yml checks
registered Palomar/Catedra challenge-solution pairs, not automatically
the new WACC declaration. Do not claim comparator verification of WACC.

No full build, lint, pytest, ledger or comparator execution was possible
through the available GitHub connection (no workflow dispatch or Lean
execution available). No merge, rebase or PR performed. Existing successful
DCF run 51940579728 remains valid for its source revision only.
Next technical package: use an isolated integration branch/worktree on
current upstream; preserve research branch; inspect current APIs, convert
module headers/imports and integrate umbrella as required, run prescribed
gates and assess comparator registration with maintainers if appropriate.
Do not reopen mathematical research or claim PR readiness before gates.
