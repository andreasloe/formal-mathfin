# DCF in continuous time: TCF valuation and the Miles–Ezzell adjustment

## Motivation

Suppose a firm continuously adjusts its debt to a deterministic fraction of
market value. Investors receive the unlevered cash flow plus an interest tax
saving. How can we value these payments when the tax saving depends on the
very price we want to determine?

## Approach

We start from the unlevered cash-flow rate, a deterministic unlevered payout yield and deterministic unlevered costs of capital. Under the assumed true reinvested-wealth martingales under P and Q, discounted conditional values of individual unlevered payments agree. The risk-neutral gains equation and an integrating factor eliminate future debt balances. With a common liquidation payment, the resulting WACC formula includes both running payments and the terminal payment. The ratio of levered to unlevered value is deterministic under these hypotheses.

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
- ContinuousTCF and FiniteLiquidation: scalar TCF and WACC cost adjustments under the stated drift and payout hypotheses.
- TCFUniqueness: the infinite-horizon uniqueness and transversality analysis.

`finite_liquidation_from_gains` now connects the Q-side discounted-gains and conditional-payment results to finite liquidation, and combines them with the existing market-level valuation result. This theorem still takes the gains EMM, the P- and Q-reinvested-wealth martingales, and the common terminal payment as hypotheses; their economic derivation and the regularity assumptions remain open. Deriving a process-level drift relation, a levered P-side TCF valuation including liquidation, and the corresponding APV and FTE results are also future work. The scalar zero-terminal-value theorem is a separate special case. The short-period limit concerns rates, not processes.

See [README.md](README.md), especially Section 8, for the mathematical inventory. Workflow run `51601843160` compiled the seven continuous DCF research modules at commit `adcc5670`; this does not certify the full library build or the derivation of the theorem's market assumptions.

## Completion plan — internal, not part of the proposed PR text

### 1. Close the discrete-time work

- [x] [PR #861](https://github.com/formal-applied-math/mathfinlib/pull/861) has been merged upstream.
- [x] Verify links to the DCF documentation from the upstream main page and other indexes.
- [x] Synchronize the fork with upstream, verify that the merged documentation is retained, and remove the obsolete `docs/dcf-theory` branch if still present.
- [x] Check the links on the lecture website.

### 2. Continuous-time mathematical inventory

Review the seven core modules in the current library directory:

| Module | Subject |
| --- | --- |
| ContinuousGains.lean | Market values and discounted gains |
| ConditionalPayments.lean | Conditional expectations of payment streams |
| TCFFromGains.lean | TCF valuation from the market model |
| ContinuousTCF.lean | Continuous-time TCF and WACC valuation |
| ContinuousMilesEzzell.lean | Continuous-time capital-cost adjustments |
| FiniteLiquidation.lean | Finite lifetime and liquidation payment |
| TCFUniqueness.lean | Uniqueness and infinite-lifetime counterexample |

- [x] Prepare the English-language mathematical inventory in README.md, Section 8, ordered by economic logic and distinguishing Lean results, mathematical arguments and open steps.
- [x] Verify the inventory and the seven continuous DCF modules against the target toolchain; update it as market-level proofs are completed. Workflow run `51601843160` passed at commit `adcc5670`.

### 3. Intended argument

1. Start with a continuous-time capital market and an equivalent martingale measure $Q$ for discounted gains.
2. Introduce the unlevered cash-flow rate $C_t^u$ and the deterministic payout yield:

```math
C_t^u=\delta_t V_t^u.
```

   Motivate this assumption in a dedicated section using the discrete-time Gordon–Shapiro result and its direct continuous-time analogue with deterministic unlevered costs of capital and martingale-like cash-flow growth under $P$. Distinguish motivation from proof; check the additional conditions required when there is a separate liquidation payment.
3. Specify finite lifetime $T$, including liquidation and the distinction between pre- and post-distribution values.
4. Introduce corporate taxation and a deterministic market-value debt ratio:

```math
D_t=l_t V_t^l.
```

5. Derive valuation and capital-cost adjustment formulas directly in continuous time.
6. Establish the conditions under which the valuation methods agree. Keep the scope of each equivalence explicit, including any terminal payment. Do not use a discrete-to-continuous limiting argument as a proof. Treat infinite lifetime only as an outlook.

### 4. Remaining mathematical work and review

- [ ] Specify a common finite-horizon market and derive or justify a common equivalent martingale measure for both firms; derive the required true martingales and conditional regularity from appropriate primitive assumptions. Brownian motion is not needed for the cutoff-derivation step completed here.
- [x] Derive the adjusted Q-cutoff from the discounted-gains EMM and conditional-payment results, and combine it with finite liquidation using compatible discount conventions, real time, conditional versions and the common terminal payment. `finite_liquidation_from_gains` supplies this result; `finite_liquidation_common_market` remains the lower-level corollary whose input is `hcut`.
- [ ] Model the terminal distribution explicitly and justify the process-level deterministic value ratio and drift relation.
- [ ] Establish levered P-side TCF valuation including liquidation, and develop APV and FTE valuation and their equivalence under explicit hypotheses.
- [ ] Keep the deterministic unlevered payout yield as an explicit assumption of the main model; distinguish its motivation from a formal derivation.

- [x] Classify the hypotheses of the gains-to-liquidation theorem as economic/model inputs, market assumptions, mathematical consequences and technical proof conditions in README.md, Section 8.5.
- [x] Verify `finite_liquidation_from_gains` and all seven continuous DCF files on the target Lean toolchain; inspect its axiom report. Workflow run `51601843160` passed at `adcc5670`. The theorem and its cutoff helpers use only `propext`, `Classical.choice` and `Quot.sound`; the workflow also rejects `sorryAx`.
- [x] Trace the dependencies between discounted-gains martingales, conditional expectations, conditional integration, termwise pricing and finite-liquidation valuation. The Q-cutoff is derived; the EMM, reinvested-wealth martingales, terminal equality and regularity conditions remain hypotheses.
- [ ] Check whether the Miles–Ezzell adjustment, deterministic unlevered payout yield and finite liquidation form a complete argument, including the terminal conditions.
- [ ] Distinguish deterministic capital costs from deterministic payout yields and avoid assuming the desired valuation equivalence in its proof.
- [x] Distinguish the verified formal results from the remaining economic and market foundations in README.md, Section 8. Successful compilation does not establish that the economic assumptions follow from a primitive market.

### 5. Upstream preparation

The deliverable is the Lean formalization and its English-language library documentation. Review the existing placement in MathFinLib against the current upstream structure, check the axioms and dependencies, integrate the blueprint and documentation, and prepare the final PR text only after the mathematical review.

## Before submission — internal checklist, not part of the proposed text

- Check all continuous-time Lean files and axiom output against the target toolchain.
- Review whether the conditional-mean results should be submitted first
  or together with their stochastic foundations.
- Integrate the reviewed module, documentation, references and tests into
  the current upstream layout. Obtain the actual blueprint reference and
  check the contribution requirements before proposing a PR.
- Obtain Andreas's approval of the final wording before submitting.
