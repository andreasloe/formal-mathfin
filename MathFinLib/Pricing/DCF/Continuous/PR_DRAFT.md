# DCF in continuous time: finite-horizon GBM WACC valuation

## Final research scope and verified result (2026-12-26)

The concrete finite-horizon constant-coefficient GBM WACC valuation is now verified in Lean: `gbmValue_wacc_from_gains` in ConstantCoefficientP.lean. For a fixed valuation date, with operating payout rate X_s = d V_s^U and common pre-distribution terminal value H, it establishes (using continuous conditional versions):

\[
V_t^L=\int_t^T e^{-(\mu+d-\tau rl)(s-t)} E_t^P[X_s]\,ds
+e^{-(\mu+d-\tau rl)(T-t)} E_t^P[H].
\]

The theorem is Q-a.e., hence P-a.e. by equivalence. The common gains EMM, payout representations, terminal equality and explicit conditional-integration regularity remain hypotheses. The physical-measure wealth martingale is derived from the GBM, and the Q-side wealth martingale is derived in the underlying valuation theorem. No weighted-average interpretation is claimed.

Verified source commit: 05096783822c60d160a0d15884f92ba118c4613f. [Workflow 51940579728](https://github.com/andreasloe/formal-mathfin/actions/runs/51940579728) succeeded for all eight research modules; 74 axiom reports, including the new theorem, contain only the standard axioms (propext, Classical.choice, Quot.sound); no sorryAx. This supersedes historical status statements below. No full repository build is claimed.

The scoped objective is met under the stated assumptions. Further regularity minimization, explicit EMM construction, weighted cost identities, levered dynamics, simultaneous proportionality, Itô migration and separate TCF/APV/FTE approaches are not completion requirements. Earlier results and historical notes are retained.

## Historical development notes


## Motivation

Assume a constant debt ratio `l`, risk-free rate `r`, and corporate tax rate
`τ`, with full interest deductibility. Investors receive the unlevered cash
flow plus the interest saving `τ*r*l*Vᴸ`. How can we value these payments
when the tax saving depends on the very price we want to determine?

## Approach

We start from the unlevered cash-flow rate `X=dVᵁ` and constant payout
yield `d`. The unlevered cost of capital is defined by the ex-payment price
drift plus the payout yield, `kᵁ = μᵁ + d`; determinism of `kᵁ` is a
separate model assumption, not a martingale definition. Under a common
equivalent martingale measure for both firms' discounted gains and
explicit regularity conditions, the gains equation and an integrating
factor eliminate future debt balances. The Q-side unlevered
reinvested-wealth martingale is derived from the unlevered gains EMM; the
P-side wealth martingale remains an assumption. With a
common pre-distribution liquidation payment, the fixed-date result is a
deterministic value multiple and the P-side payout formula with discount
`exp(-(kᵁ-τ*r*l)(s-t))`. No process-level identity or levered drift is
claimed.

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
- FiniteLiquidation: the current local compile verifies the stopped discounted-gains/reinvested-wealth equivalence and the revised `finite_liquidation_from_gains_nnreal` interface. Workflow run `51769432425` compiled all eight files and checked the axiom reports. The valuation theorem assumes a common Q for both firms' discounted gains, retains the P-side wealth martingale, and derives the Q-side unlevered wealth martingale under explicit regularity conditions.
- ConstantCoefficientP: the constant-coefficient P-side and finite-horizon Q-side proofs use the same nonnegative-time value process. Run `51774793727` also verified the continuous-path payout regularity results and their axiom reports.
- ContinuousTCF and FiniteLiquidation: scalar TCF and WACC cost adjustments under the stated drift and payout hypotheses.
- TCFUniqueness: the infinite-horizon uniqueness and transversality analysis.

`stopped_discounted_gains_iff_reinvested_wealth` proves both directions under explicit adaptedness, integrability, payout-increment and conditional-integration assumptions. The reverse direction currently assumes the conditional payout-flow identity directly; deriving it from product-integrability hypotheses using `conditional_payment_integral` remains open. `gbmValue_discounted_gains_isEMM_Q_nonneg` connects the Girsanov-constructed Q to the unlevered gains EMM, conditional on its stated flow and integrability conditions. This is not a common EMM construction for the levered firm. `finite_liquidation_from_gains_nnreal` retains the common gains EMM, P-side wealth martingale, common terminal payment and valuation regularity conditions. Process-level drift relations, levered P-side TCF valuation including liquidation, APV and FTE are future work. The scalar zero-terminal-value theorem is a separate special case. The short-period limit concerns rates, not processes.

See [README.md](README.md), especially Section 8, for the mathematical inventory. Workflow run `51774793727` compiled the eight research files at commit `e1e33dbe9`; all 74 axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. After the upstream merge, run `51776118067` failed before checking the DCF files because `ItoFormulaGBM.lean` and its direct dependency `ItoFormulaItoProcess.lean` had been deleted. The merged branch is not verified.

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
  `discounted_price`, `discounted_price_nnreal`, `payment_version`,
  `finite_liquidation_from_gains`, and `finite_liquidation_from_gains_nnreal`
  (`MathFinLib/Pricing/DCF/Continuous/FiniteLiquidation.lean`): existing
  gains and valuation interfaces. The new nonnegative-time theorem explicitly
  assumes one Q is an EMM for both firms' discounted gains, keeps the P-side
  reinvested-wealth martingale as a premise, and derives the unlevered
  Q-side wealth martingale under conditional-integration regularity.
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

The current proof sequence and status are:

- [x] Migrate the finite-life stochastic interface to nonnegative time while
  keeping deterministic calculations and continuous conditional versions
  real-indexed. New declarations include `discounted_price_nnreal`,
  `liquidation_from_cutoff_nnreal`, and `finite_liquidation_from_gains_nnreal`.
  These declarations compiled and their axiom reports were checked in CI
  run `51754485661`.
- [x] Verify the constant-coefficient finite-horizon Girsanov EMM and
  derive the Q reinvested-wealth martingale on nonnegative times in
  `gbmValue_reinvested_martingale_Q_nonneg`. This uses the same underlying
  space, filtration, and value process as the P-side result; the measure
  is constructed from the P Brownian model, not assumed. CI run
  `51754485661` compiled the prior module revision. Current local compilation
  is blocked because the restored verification image lacks
  `MathFinLib.Pricing.Girsanov.olean`; disk space is about 180 MB, so no
  dependency restoration is attempted.
- [x] Add `gbmValue_discounted_gains_isEMM_Q_nonneg`, applying the stopped
  equivalence to the constructed Q. Its conditional-flow identity and
  cumulative-payment measurability/integrability remain explicit conditions
  to verify and discharge; no levered EMM is claimed.
- [x] Verify continuous-path payout regularity in run `51774793727`.
  Joint measurability, pathwise interval integrability, cumulative-payment
  adaptedness, and Q-integrability of interval and cumulative payouts are
  derived; the moment calculation permits signed initial value.
  `IsFilteredPreBrownian` does not itself assert continuous paths.
- [ ] Derive the remaining conditional payout-flow identity from the
  martingale conditional means and `conditional_payment_integral`, including
  the restricted-product and conditional-version measurability conditions.
- [ ] Resolve the upstream deletion of `ItoFormulaGBM.lean` and
  `ItoFormulaItoProcess.lean` before rerunning the merged-branch workflow.
- [x] Connect the common-market gains theorem to a constant-coefficient
  economic specialization, including the fixed-date formula with explicit
  `τ*r*l`; its valuation proof compiled in CI run `51754485661`. The P-side
  wealth premise remains separate. The common gains EMM and regularity
  hypotheses remain assumptions, and the unlevered Brownian Q result does
  not establish a levered gains EMM.
- [ ] Next test whether the existing Itô product rule and
  `itoProcess_isMartingale` prove the time-varying case from an actual
  square-integrability condition on the discounted stochastic
  integrand. Keep the drift-defined `kᵁ = μᵁ + d` separate from those
  technical conditions; do not assume the target true martingale.
- [x] Derive the stopped unlevered Q reinvested-wealth martingale from the
  unlevered discounted-gains EMM in the nonnegative-time valuation theorem.
  The reverse direction currently uses an explicit conditional payout-flow
  identity; reduce this to product-integrability hypotheses through
  `conditional_payment_integral`.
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
- [x] The existing real-indexed `finite_liquidation_from_gains` derives the adjusted Q-cutoff from discounted gains and conditional integration.
- [x] Workflow run `51769432425` compiled and axiom-checked `finite_liquidation_from_gains_nnreal`, the martingale-equivalence declarations and the Brownian gains bridge.
- [ ] Model the terminal distribution explicitly and justify the process-level deterministic value ratio and drift relation.
- [ ] Keep the deterministic unlevered payout yield as an explicit assumption of the main model; distinguish its motivation from a formal derivation.
- [ ] For the conventional single-exponential WACC expression, establish interval integrability of k and b or retain the separate factors in the formal statement.

- [x] Classify the legacy theorem hypotheses and document the assumptions of the new common-Q statement in README.md, Section 8.5.
- [x] Verify the legacy `finite_liquidation_from_gains` and constant-coefficient Q-side result; CI run 51633885755 compiled all eight continuous DCF files and reported only `propext`, `Classical.choice` and `Quot.sound`.
- [x] Compile and inspect axioms for all new nonnegative-time declarations through `dcf-continuous.yml` in CI run `51754485661`.
- [x] Trace the gains-to-valuation proof dependencies; the unlevered EMM contributes absolute continuity and its cumulative-payment identity derives the interval payout increment.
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
