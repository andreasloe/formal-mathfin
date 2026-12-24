# DCF in continuous time: TCF valuation and the Miles–Ezzell adjustment

## Motivation

Suppose a firm continuously adjusts its debt to a deterministic fraction of
market value. Investors receive the unlevered cash flow plus an interest tax
saving. How can we value these payments when the tax saving depends on the
very price we want to determine?

## Approach

We start from the unlevered cash-flow rate and a deterministic payout yield. The unlevered cost of capital is defined by the ex-payment price drift plus the payout yield, `kᵁ = μᵁ + d`; determinism of `kᵁ` is a separate model assumption, not a martingale definition. Under additional conditions establishing true reinvested-wealth martingales under P and Q, discounted conditional values of individual unlevered payments agree. The risk-neutral gains equation and an integrating factor eliminate future debt balances. With a common liquidation payment, the resulting WACC formula includes both running payments and the terminal payment. At each fixed valuation date, levered value is a deterministic multiple of unlevered value under these hypotheses.

The main model has finite lifetime. We distinguish the value immediately before liquidation from the zero value after the final distribution. Infinite lifetime and adjusted Q-transversality are reserved for an outlook. The derivation is directly in continuous time, not a limit of the discrete-time model.

## Relation to the literature

[Löffler (2004), Section C, Theorem 2, in German](https://www.wiwiss.fu-berlin.de/fachbereich/bwl/pruefungs-steuerlehre/loeffler/forschung/Loeffler_2004_-_ZfB_-_WACC.pdf)
starts from the levered value dynamics and a deterministic payout yield.
Here we start from the unlevered payments, as in discrete-time DCF.
Equation (12) gives the difference in price drifts. Interpreted as a
difference in expected total returns it is incorrect when the tax shield
share changes at a nonzero rate: it would credit the unlevered firm with
the levered payout yield. We use each firm's own payout yield. In the proportional model the two differences
offset each other. The TCF cost of capital then equals the unlevered cost, in line
with the short-period limit of the discrete Miles–Ezzell TCF adjustment.

## Scope of the Lean statements

The current sources contain proofs of the following conditional results:

- ContinuousGains and ConditionalPayments: cutoff valuation from discounted gains, conditional Fubini, and the conditional mean differential equation under integrability and continuous-version hypotheses.
- TCFFromGains: the adjusted risk-neutral cutoff from the gains equation, including real-time variants on a general filtered probability space.
- FiniteLiquidation: termwise pricing equivalence under the two unlevered reinvested-wealth martingale assumptions, finite-life WACC valuation including liquidation, a deterministic value multiple, and `finite_liquidation_from_gains`, which derives the adjusted cutoff from the discounted-gains EMM and conditional-payment results.
- ConstantCoefficientP: the constant-coefficient P-side martingale and finite-horizon Q martingale on nonnegative times, constructed from the Brownian model.
- ContinuousTCF and FiniteLiquidation: scalar TCF and WACC cost adjustments under the stated drift and payout hypotheses.
- TCFUniqueness: the infinite-horizon uniqueness and transversality analysis.

`finite_liquidation_from_gains` derives the adjusted Q-cutoff and combines it with finite liquidation. Its EMM, P- and Q-reinvested-wealth martingales, common terminal payment and regularity conditions remain hypotheses. The finite-horizon Q martingale has been proved only on nonnegative times; bridging it to the exact real-indexed premise and deriving the assumptions from a common market remain open. Process-level drift relations, levered P-side TCF valuation including liquidation, APV and FTE are future work. The scalar zero-terminal-value theorem is a separate special case. The short-period limit concerns rates, not processes.

See [README.md](README.md), especially Section 8, for the mathematical inventory. CI run `51633885755` compiled the eight continuous DCF research files at commit `7e9fd33c2`; this does not certify the full library build or the derivation of the theorem's market assumptions.

## Completion plan — internal, not part of the proposed PR text

### 1. Close the discrete-time work

- [x] [PR #861](https://github.com/formal-applied-math/mathfinlib/pull/861) has been merged upstream.
- [x] Verify links to the DCF documentation from the upstream main page and other indexes.
- [x] Synchronize the fork with upstream, verify that the merged documentation is retained, and remove the obsolete `docs/dcf-theory` branch if still present.
- [x] Check the links on the lecture website.

### 2. Continuous-time mathematical inventory

Review the eight core modules in the current library directory:

| Module | Subject |
| --- | --- |
| ContinuousGains.lean | Market values and discounted gains |
| ConditionalPayments.lean | Conditional expectations of payment streams |
| TCFFromGains.lean | TCF valuation from the market model |
| ContinuousTCF.lean | Continuous-time TCF and WACC valuation |
| ContinuousMilesEzzell.lean | Continuous-time capital-cost adjustments |
| FiniteLiquidation.lean | Finite lifetime and liquidation payment |
| ConstantCoefficientP.lean | Constant-coefficient P-martingale and finite-horizon Q result |
| TCFUniqueness.lean | Uniqueness and infinite-lifetime counterexample |

- [x] Prepare the English-language mathematical inventory in README.md, Section 8, ordered by economic logic and distinguishing Lean results, mathematical arguments and open steps.
- [x] Verify the inventory and eight continuous DCF research files against the target toolchain; update it as market-level proofs are completed. CI run `51633885755` passed at commit `7e9fd33c2`.

### 3. Intended argument

1. Start with a continuous-time capital market and an equivalent martingale measure $Q$ for discounted gains.
2. Introduce the P-side unlevered price dynamics, payout flow and
   deterministic payout yield:

```math
dV_t^U=\mu_t^U V_t^U\,dt+\sigma_t^U V_t^U\,dW_t^P,\qquad
X_t=d_tV_t^U,\qquad k_t^U:=\mu_t^U+d_t.
```

   Determinism of `kᵁ` is a separate model assumption. Motivate the
   deterministic payout yield using the discrete-time Gordon–Shapiro
   result and its continuous-time analogue; distinguish that motivation
   from proof and check additional conditions when there is a separate
   liquidation payment.
3. Specify finite lifetime $T$, including liquidation and the distinction between pre- and post-distribution values.
4. Introduce corporate taxation and a deterministic market-value debt ratio:

```math
D_t=l_t V_t^l.
```

5. Derive valuation and capital-cost adjustment formulas directly in continuous time.
6. Establish the conditions under which the valuation methods agree. Keep the scope of each equivalence explicit, including any terminal payment. Do not use a discrete-to-continuous limiting argument as a proof. Treat infinite lifetime only as an outlook.

### 4. Mathematical and technical inventory; proposed implementation

The exact existing declarations and their scope are catalogued in
README.md, Section 8.2. Relevant sources include:

- `MathFinLib.IsEMM`, `IsEMM.integrable`, and `IsEMM.condExp_eq`
  (`MathFinLib/Pricing/EquivMartingaleMeasure.lean`): equivalence and a
  true martingale for the specified process; equivalence alone does not
  transfer martingale status or integrability.
- `MathFinLib.DCF.Continuous.gains`, `value_at_cutoff`, and `value_of_flow`
  (`MathFinLib/Pricing/DCF/Continuous/ContinuousGains.lean`), plus
  `discounted_price`, `payment_version`, and
  `finite_liquidation_from_gains`
  (`MathFinLib/Pricing/DCF/Continuous/FiniteLiquidation.lean`): existing
  gains and valuation interfaces; the true reinvested-wealth martingales
  remain explicit premises.
- `MathFinLib.ItoFormulaAdapted.localItoProcess`,
  `ito_formula_adapted_unbounded_process`,
  `exists_localMartingale_ito_formula`,
  `isLocalMartingale_localItoProcess_iff_drift_eq_zero`,
  `ito_product_rule_process`, and `itoProcess_isMartingale`
  (`MathFinLib/Probability/Brownian/Ito/`): Brownian Itô calculus and an
  L² true-martingale result, not generic semimartingale calculus.
- `locally_bounded_localMartingale_is_martingale`
  (`MathFinLib/Probability/Martingales/BoundedLocalMartingale.lean`):
  promotion requires deterministic pathwise boundedness.
- `discountedGBM_isMartingale`
  (`MathFinLib/Pricing/FTAP/ContinuousFTAP.lean`): a reusable
  constant-coefficient GBM true-martingale result.

The proposed proof sequence is:

- [x] First formalize the constant-coefficient Brownian instance by
  reusing `ito_formula_gbm` and `discountedGBM_isMartingale`, and resolve
  the `ℝ≥0` Brownian / `ℝ` DCF time-index boundary
  (`ConstantCoefficientP.lean`: `gbmValue_reinvested_martingale`,
  `gbmValue_discounted_price`; P-side only, constant coefficients;
  checked locally with `lake env lean`, standard axioms only; dcf-continuous.yml
  workflow_dispatch run 51625029482 succeeded on the pushed commit).
- [x] Construct and verify the constant-coefficient finite-horizon Girsanov EMM and
  derive the Q reinvested-wealth martingale on nonnegative times in
  `gbmValue_reinvested_martingale_Q_nonneg`. This uses the same underlying
  space, filtration, and value process as the P-side result; the measure
  is constructed from the P Brownian model, not assumed. CI run
  51633885755 passed on commit `7e9fd33c2`; its axiom report contains only
  `propext`, `Classical.choice` and `Quot.sound`. Local compilation is blocked
  because the restored verification image lacks
  `MathFinLib.Pricing.Girsanov.olean`; only about 274 MB is free, so the
  dependency is being checked in GitHub Actions instead.
- [ ] Bridge that Q martingale to the exact all-ℝ premise of
  `finite_liquidation_from_gains`. The current shared value process extends
  to negative times with P drift μ, but the Q-discounted process requires
  drift `r-d`; for nonzero `V₀` and `μ ≠ r-d`, the filtration is fixed at
  time zero there and this extension cannot be a martingale under both
  measures. This is a time-index/model-extension obstruction, not a missing finite-horizon
  Girsanov theorem. Do not claim the existing valuation premise is
  discharged.
- [ ] Next test whether the existing Itô product rule and
  `itoProcess_isMartingale` prove the time-varying case from an actual
  square-integrability condition on the discounted stochastic
  integrand. Keep the drift-defined `kᵁ = μᵁ + d` separate from those
  technical conditions; do not assume the target true martingale.
- [ ] For the general gains-based Q route, use an existing EMM for unlevered discounted gains and prove
  the deterministic finite-variation reinvestment transform is a true
  martingale, with the required conditional integration and terminal
  conventions. `hQgain` for levered gains alone is insufficient. This
  general gains argument does not require Brownian motion.
- [ ] Preserve the mathematically sufficient locally integrable-rate
  assumptions. If the current continuous-coefficient Itô API cannot
  express the absolutely continuous discount factor, present that
  formalization gap and a proposed interface before adding infrastructure;
  do not strengthen the model just to fit the API.
- [ ] Justify conditional integration and continuous versions in the
  chosen general model.

Do not begin APV or FTE development as part of this stage.

### 5. Remaining mathematical work and review

- [ ] Check whether the explicit continuous unlevered conditional versions supplied by `discounted_price` can discharge `hp`, `hq` and their part of `hc`, while retaining the separate Fubini and levered-version conditions.
- [x] Derive the adjusted Q-cutoff from discounted gains and conditional integration, and connect it to finite liquidation with compatible discount conventions, time types and conditional versions: `finite_liquidation_from_gains`. The older `finite_liquidation_common_market` still assumes the cutoff.
- [ ] Model the terminal distribution explicitly and justify the process-level deterministic value ratio and drift relation.
- [ ] Keep the deterministic unlevered payout yield as an explicit assumption of the main model; distinguish its motivation from a formal derivation.
- [ ] For the conventional single-exponential WACC expression, establish interval integrability of k and b or retain the separate factors in the formal statement.

- [x] Classify the hypotheses of `finite_liquidation_from_gains` as economic/model inputs, market assumptions, mathematical consequences and technical proof conditions in README.md, Section 8.5.
- [x] Verify `finite_liquidation_from_gains` and all eight continuous DCF research files on the target Lean toolchain; inspect its axiom report. CI run 51633885755 passed at `7e9fd33c2`; the theorem uses only `propext`, `Classical.choice` and `Quot.sound`, and the workflow rejects `sorryAx`.
- [x] Trace the dependencies between discounted-gains martingales, conditional expectations, conditional integration, termwise pricing and finite-liquidation valuation. The cutoff is derived; the exact real-indexed Q martingale premise and primitive market foundations remain open.
- [x] Document the drift-defined cost of capital, general-space Q-side argument, local-versus-true distinction, potential circularity, existing stochastic-analysis infrastructure and discount-factor integrability in README.md Section 8.2 and 8.5; these mathematical arguments are not yet Lean theorems.
- [ ] Check whether the Miles–Ezzell adjustment, deterministic unlevered payout yield and finite liquidation form a complete argument, including the terminal conditions.
- [ ] Distinguish deterministic capital costs from deterministic payout yields and avoid assuming the desired valuation equivalence in its proof.
- [x] Distinguish the verified formal results from the remaining economic and market foundations in README.md, Section 8. Successful compilation does not establish that the economic assumptions follow from a primitive market.

### 6. Upstream preparation

The deliverable is the Lean formalization and its English-language library documentation. Review the existing placement in MathFinLib against the current upstream structure, check the axioms and dependencies, integrate the blueprint and documentation, and prepare the final PR text only after the mathematical review.

## Before submission — internal checklist, not part of the proposed text

- Check all continuous-time Lean files and axiom output against the target toolchain.
- Review whether the conditional-mean results should be submitted first
  or together with their stochastic foundations.
- Integrate the reviewed module, documentation, references and tests into
  the current upstream layout. Obtain the actual blueprint reference and
  check the contribution requirements before proposing a PR.
- Obtain Andreas's approval of the final wording before submitting.
