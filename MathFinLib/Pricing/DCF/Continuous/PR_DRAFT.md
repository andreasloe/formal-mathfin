# DCF in continuous time: TCF valuation and the Miles–Ezzell adjustment

## Motivation

Suppose a firm continuously adjusts its debt to a deterministic fraction of
market value. Investors receive the unlevered cash flow plus an interest tax
saving. How can we value these payments when the tax saving depends on the
very price we want to determine?

## Approach

We take the unlevered cash flows and the unlevered cost of capital as given. The TCF valuation
formula uses the expected payments to all capital providers. The risk-neutral
pricing equation then allows us to eliminate future debt balances. If the two
valuation rules agree for each unlevered payment, this yields a WACC valuation
using unlevered cash flows and the levered price.

The main model has a finite lifetime and a separate liquidation payment. We distinguish the value immediately before liquidation from the zero value after the final distribution. Infinite lifetime and adjusted Q-transversality are reserved for an outlook. The derivation is directly in continuous time, not a limit of the discrete-time model.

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

Starting from an equivalent martingale measure for discounted gains, we
subtract past payments and retain the price at the chosen cutoff. A separate
step writes the payment increment as a pathwise integral. Connecting this
to differentiable conditional means remains work in progress.

The scalar calculus starts from derivative identities for discounted conditional
means at a fixed valuation date and state. These are hypotheses, not a
derivation from a continuous-time FTAP. The local rate comparison assumes
the proportional model's drift and tax shield share identities. Termwise
pricing is an input to the WACC valuation, not a consequence established
here of martingale-like growth. The limit concerns rates, not processes.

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

Prepare an English-language mathematical inventory of assumptions, statements and proofs, ordered by economic logic. Distinguish results already formalized in Lean from mathematical arguments not yet formalized and results still requiring justification.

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

### 4. Mathematical review

- [ ] Classify every hypothesis as an economic modeling assumption, a consequence of the market model, or a technical proof condition.
- [ ] Trace the dependencies between discounted-gains martingales, conditional expectations, conditional integration, termwise pricing and the valuation formulas. Identify assumptions that can be discharged by existing lemmas.
- [ ] Check whether the Miles–Ezzell adjustment, deterministic unlevered payout yield and finite liquidation form a complete argument, including the terminal conditions.
- [ ] Distinguish deterministic capital costs from deterministic payout yields and avoid assuming the desired valuation equivalence in its proof.
- [ ] Verify which results are formally proved and which remain conditional. Successful compilation alone does not establish that the economic argument is complete.

### 5. Upstream preparation

The deliverable is the Lean formalization and its English-language library documentation. Review the existing placement in MathFinLib against the current upstream structure, check the axioms and dependencies, integrate the blueprint and documentation, and prepare the final PR text only after the mathematical review.

## Before submission — internal checklist, not part of the proposed text

- Check the Lean file and axiom output against the target toolchain.
- Review whether the conditional-mean results should be submitted first
  or together with their stochastic foundations.
- Integrate the reviewed module, documentation, references and tests into
  the current upstream layout. Obtain the actual blueprint reference and
  check the contribution requirements before proposing a PR.
- Obtain Andreas's approval of the final wording before submitting.
