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

We distinguish a finite cutoff from the end of life and state the adjusted
Q-transversality condition used for an infinite life.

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

## Before submission — internal checklist, not part of the proposed text

- Check the Lean file and axiom output against the target toolchain.
- Review whether the conditional-mean results should be submitted first
  or together with their stochastic foundations.
- Integrate the reviewed module, documentation, references and tests into
  the current upstream layout. Obtain the actual blueprint reference and
  check the contribution requirements before proposing a PR.
- Obtain Andreas's approval of the final wording before submitting.
