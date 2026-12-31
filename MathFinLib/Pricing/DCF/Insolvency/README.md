# Insolvency triggers in discrete-time DCF

[DCF valuation](../README.md) · [Definitions](../Insolvency.lean) · [Debt coverage](../DebtCoverage.lean) · [Worked example](../../../../MathFinLibExamples/Applications/InsolvencyExample.lean)

A firm worth 100 borrows 50 for one period at 10%. When 55 falls due, the firm
receives a cash flow of 14. The remaining business is worth 70. Suppose the firm
maintains a debt ratio of 50%. It then borrows 35 and has 49 at its disposal.
It is short of 6. Yet the business and the current cash flow together are worth 84.

How can the firm be unable to pay when its assets exceed its liabilities?
The financing policy fixes how much the firm proposes to borrow. The value
of its assets tells us something different. To examine the relation between
the two, we must specify when we compare assets and liabilities.

## The order of events at a payment date

Consider a date $t>0$. At the preceding date the firm borrowed $D_{t-1}$
at the contractual rate $c_{t-1}$. The rate may differ across states
at origination. Once the loan has been made, the amount due at $t$ is fixed.

At $t$ the cash flow $CF_t$ is realised first. Only then can the remaining
business be traded at its ex-payment value $V_t$. A buyer at that price
does not acquire the cash flow just realised. Reversing the order would
change what the buyer acquires.

We apply the following tests to the proposed refinancing policy. Its new
loan is $D_t$. The words *ex ante* and *ex post* refer to settlement of the
old loan. Both tests use the information available at $t$.

**Illiquidity.** Do the cash flow and the proposed new loan fall short of the amount due?

$$
CF_t + D_t < (1+c_{t-1})D_{t-1}.
$$

**Over-indebtedness (ex ante).** Before settlement, the firm still has the
current cash flow and owes the contractual payment on the old loan.

$$
V_t + CF_t < (1+c_{t-1})D_{t-1}.
$$

**Over-indebtedness (ex post).** Under the proposed refinancing, we compare the value of the remaining business
with the new loan after settlement.

$$
V_t < D_t.
$$

Ex post is a comparison under the proposed policy. One can perform it even
when that policy leaves a shortfall. The comparison does not presume that
creditors have actually been paid.

In the [worked example](../../../../MathFinLibExamples/Applications/InsolvencyExample.lean#L31),
$14+35<55$, whereas $70+14\geq55$ and $70\geq35$. Borrowing 41 would
close the gap and leave positive equity. It would also violate the proposed
debt ratio. We need no assumption about the availability of such a loan
to conclude that neither test of over-indebtedness is met.

## What does the contractual rate tell us?

Suppose a positive loan is issued at par. Its price depends on what lenders
will receive. If they receive the contractual amount in full almost surely,
the payment is already known when the loan is made. The one-period pricing
equation then gives

$$
(1+r_{f,t})D_t=(1+c_t)D_t.
$$

Since $D_t>0$, the contractual rate equals the risk-free rate almost surely.
For a zero balance this argument says nothing about the rate.

The [coupon result](../Insolvency.lean#L73) uses only one-period pricing of
actual receipts. It shares the [pricing argument](../FirmIncomeTax.lean#L104)
with the [interest calculation for tax shields](../TaxShield.lean#L87).
The trigger results below do not require a process for actual receipts.

## What happens without debt?

Suppose the firm never borrows. Under the [Gordon–Shapiro assumptions](../GordonGrowth.lean#L222),
including conditional transversality under the physical law $P$, let $-1<g<k$.
Cash flows may have either sign and satisfy

$$
E_t^P[CF_{t+1}]=(1+g)CF_t.
$$

With the one-period valuation recursion at the constant cost of capital $k$,
we obtain

$$
V_t=\frac{1+g}{k-g}CF_t.
$$

The multiplier is positive. Consequently $CF_t$, $V_t+CF_t$ and $V_t$ have
the same sign. [All three triggers](../Insolvency.lean#L88) occur precisely
when the current cash flow is negative, almost surely.

A negative cash flow is therefore possible without borrowing. What the
assumptions rule out is a negative cash flow today combined with a positive
conditional expected cash flow tomorrow. Within this model we need debt
for the three tests to give different answers.

## When does over-indebtedness imply illiquidity?

Fix an event $A$ known at date $t$, with $P(A)>0$. For example, $A$ might
describe the states in which the firm is over-indebted. We want to know whether
the firm can meet every subsequent payment under its proposed policy.

Let $Q$ be a pricing probability equivalent to $P$. Cash flows and debt
balances are integrable under $Q$. For the interpretation as observable
events, cash flows, balances and contractual rates are adapted. Debt is
nonnegative, risk-free gross rates are deterministic and positive, and
the contractual rate on each positive balance is at least the risk-free
rate. This last inequality is a [policy assumption](../DebtCoverage.lean#L61).
The debt ratio need not be constant.

Suppose that on $A$ the firm avoids a shortfall almost surely at every
date from $t+1$ through a finite cutoff $T$. At each such date $s$ we then have

$$
CF_s \geq (1+r_{f,s-1})D_{s-1}-D_s.
$$

The right-hand side is the net payment on a risk-free loan with the same
sequence of balances. This comparison allows us to use the existing
[valuation formula with continuation](../ContinuationValue.lean#L61).
Write $B(t,s)$ for the product of the risk-free gross rates from $t$ to
$s-1$. The [coverage theorem](../DebtCoverage.lean#L102) gives, almost surely on $A$,

$$
D_t \leq \sum_{s=t+1}^{T}\frac{E_t^Q[CF_s]}{B(t,s)}
+\frac{E_t^Q[D_T]}{B(t,T)}.
$$

The last term matters. If the firm can roll over debt, one cannot simply
discard the remaining balance.

- **[Liquidation](../DebtCoverage.lean#L147).** Include liquidation proceeds
  in the final cash flow and assume $D_T=0$ almost surely. Under finite DCF
  valuation the right-hand side equals $V_t$.
- **[Perpetual firm](../DebtCoverage.lean#L163).** Assume that the discounted
  conditional cash-flow sums converge to $V_t$ and that
  $E_t^Q[D_T]/B(t,T)$ tends to zero, both almost surely under $Q$.
  If shortfalls are avoided at every later date, taking limits gives $D_t\leq V_t$.

In either case, suppose instead that $V_t<D_t$ almost surely on $A$.
The preceding argument gives a contradiction. Hence **some strictly later
date** $s$ has a positive conditional probability of illiquidity given $A$.
At a finite horizon that date is no later than liquidation.

For [ex ante over-indebtedness](../DebtCoverage.lean#L186) the shortfall
may already occur at $t$. If its conditional probability at $t$ given $A$ is zero,
then $CF_t+D_t$ covers the amount due while $CF_t+V_t$ falls short of it.
Thus $V_t<D_t$ almost surely on $A$, and the preceding result applies.

Lean expresses the conclusion as positive $P$-measure of the intersection
of $A$ with the [shortfall event](../DebtCoverage.lean#L55). With
[measurability at maturity](../DebtCoverage.lean#L82), dividing by $P(A)$
gives the conditional probability. The date may depend on $A$. The result
does not imply a shortfall on every path, a loss to lenders or the opening
of insolvency proceedings.

## Scope and references

The approach is structural because cash flows, firm values and debt obligations
are already specified in the DCF model. For a different use of firm value in
structural credit risk, see the [Merton model](../../../Models/Credit/KMVMertonStructural.lean).
No hazard rate or Merton dynamics enter the proofs.

- Lutz Kruschwitz and Andreas Löffler (2027), [*Stochastic Discounted Cash Flow*](https://link.springer.com/book/9783032391643), 2nd ed., Springer, Chapter 2.
- Robert A. Jarrow and Philip Protter (2004), “Structural Versus Reduced Form Models: A New Information Based Perspective,” [*Journal of Investment Management* 2(2)](https://joim.com/issue/2004q2/), 1–10.
- [Issue #1509](https://github.com/formal-applied-math/mathfinlib/issues/1509) gives the mathematical outline, the legal background and the separate example with asset sales.
