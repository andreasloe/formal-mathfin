# DCF in continuous time

We study discounted cash flow valuation in continuous time, starting with total cash flow (TCF) and deriving the WACC formula under market-value financing.

**Working draft for review.** [Lean source](ContinuousTCF.lean) · [Proposed pull request](PR_DRAFT.md).
This is a separate development, not a change to the discrete-time pull request.
The nine scalar results were checked locally with Lean on the author's machine.
The only subsequent change to that file renamed the unused parameter hr to _hr.
The [new stochastic draft](ContinuousGains.lean) and [migrated paper calculation](ContinuousMilesEzzell.lean)
still need to be compiled against MathFinLib. See also the [original research notes](PaperNotes.md).

## Market prices before costs of capital

What does a buyer at date $t$ acquire? At a later date $u$ the buyer has
received the intervening payments and still owns the firm. Write $v_s$ for
its ex-payment price discounted to date zero and $A_s$ for payments through
$s$ discounted to the same date. Use the existing MathFinLib definition of
[an equivalent martingale measure](../../../MathFinLib/Pricing/EquivMartingaleMeasure.lean)
for the **sum** $v+A$. Since the payments through $t$ are already known,
subtracting them from both sides of the martingale equation yields

$
v_t=E_t^Q[v_u+(A_u-A_t)].
$

At the end of life the ex-payment price is zero. For a discounted payment
rate $c$, the increment is the integral of $c$ from $t$ to $u$. This leaves
the time integral **inside** the conditional expectation.

[ContinuousGains.lean](ContinuousGains.lean) treats each pair of dates separately,
assuming integrability and observability of the past payments. It also applies
[the forward no-arbitrage theorem](../../../MathFinLib/Pricing/ContinuousMarket.lean)
to gains traded by simple strategies. It does not infer a pricing measure
from no arbitrage. The [Brownian example](../../../MathFinLib/Pricing/FTAP/ContinuousFTAP.lean)
and [Girsanov results](../../../MathFinLib/Pricing/Girsanov.lean) supply measures for
specific models, not automatically for this firm's gains.

To reach Section 3 one still needs to justify conditional integration in time,
choose compatible versions of the conditional means and obtain the required
derivative. For Section 2 the analogous argument uses $P$ and TCF discounting.
The risk-neutral result alone does not give the P-valuation.

## 1. What do the investors receive?

Consider two firms with the same operating cash flows. Let $X_s$ denote the
unlevered cash flow after corporate income tax per unit of time. The levered
firm continuously sets debt equal to $l_s V_s^L$. Debt earns the risk-free
rate and interest is fully deductible. Write $a_s=\tau r_{f,s}l_s$. The rate
of payment to all providers of capital is then

$$
C_s^L=X_s+a_s V_s^L.
$$

We take $X$ and the financing rule as given. We do not start with the price
of the levered firm or assume that both firms have the same payout yield.

Suppose ex-payment prices are positive. Denote the conditional expected
relative capital gains per unit of time under $P$ by $\mu^U$ and $\mu^L$.
An investor who buys the whole firm receives its payments as well as the
change in its market value. This gives three different rates:

| Rate | Payment rate at $s$ | Value at $s$ | Definition |
|---|---|---|---|
| Unlevered | $X_s$ | $V_s^U$ | $k_s^U=\mu_s^U+X_s/V_s^U$ |
| TCF | $C_s^L$ | $V_s^L$ | $k_s^{TCF}=\mu_s^L+C_s^L/V_s^L$ |
| WACC | $X_s$ | $V_s^L$ | $k_s^{WACC}=\mu_s^L+X_s/V_s^L$ |

Subtracting the last two definitions gives $k_s^{TCF}-k_s^{WACC}=a_s$.
This identity requires neither deterministic costs of capital nor martingale-like cash flows.
It does not tell us whether TCF and unlevered costs of capital coincide.

## 2. Valuing the firm by TCF

Fix a date $t$. Suppose the TCF rate is deterministic, though possibly time varying.
Discount both the expected future price and the expected total cash flow at that rate:

$$
z(s)=e^{-\int_t^s k_u^{TCF}\,du} E_t^P[V_s^L],
\qquad b(s)=e^{-\int_t^s k_u^{TCF}\,du} E_t^P[C_s^L].
$$

The discounted expected gains equation is $z'(s)=-b(s)$. In a stochastic
model this step requires justification: the discounted gains must be a true
martingale, and taking conditional expectations through the payment integral
and differentiating must be legitimate. The Lean draft takes the resulting
derivative as its hypothesis. At the end of life $V_T^L=0$. Integration gives

$$
V_t^L=\int_t^T e^{-\int_t^s k_u^{TCF}\,du} E_t^P[C_s^L]\,ds.
$$

This is the TCF valuation formula. It does not require the Miles–Ezzell
adjustment. Its practical difficulty is that future total cash flows themselves
depend on future market values. Can we value the firm using only $X$?

## 3. Eliminating the unknown future debt balances

Suppose the risk-free rate and the debt ratio are deterministic. Define
$R(s)=\int_t^s r_{f,u}\,du$, $y(s)=e^{-R(s)}E_t^Q[V_s^L]$ and
$q(s)=e^{-R(s)}E_t^Q[X_s]$. The risk-neutral discounted expected gains
equation now reads

$$
y'(s)=-q(s)-a_s y(s).
$$

The last term comes from interest tax savings. To eliminate it, multiply by
$H(s)=\exp(\int_t^s a_u\,du)$. The product rule gives $(Hy)'=-Hq$.
At any cutoff $T$ we therefore obtain

$$
V_t^L=\int_t^T H(s)q(s)\,ds+H(T)y(T).
$$

At the end of life the last term is zero. At an intermediate date it is the
adjusted discounted expected price. For an infinite life the relevant
condition in this calculation is $H(T)y(T)\to0$. Ordinary Q-transversality
only says that $y(T)\to0$. The distinction matters when $H$ is unbounded.
For example, for constant positive $a$, adding $c e^{-a(s-t)}$ to $y(s)$
preserves the differential equation and ordinary Q-transversality but changes
the adjusted terminal term by $c$. This last illustration is not a Lean theorem here.

## 4. When may we use the unlevered cost of capital?

Assume that the deterministic unlevered cost of capital prices each individual
unlevered payment under $P$ just as the risk-free rate does under $Q$:

$$
q(s)=e^{-\int_t^s k_u^U\,du} E_t^P[X_s].
$$

With zero end-of-life value the preceding cutoff identity becomes

$$
V_t^L=\int_t^T e^{-\int_t^s (k_u^U-a_u)\,du} E_t^P[X_s]\,ds.
$$

This gives a valuation using the unlevered payment. To identify the local
return from such a representation one needs the relation at all dates and
the corresponding regularity, not merely equality of values today. The
local calculation in Section 5 establishes the return identities separately
under proportionality assumptions.

Termwise equivalence is an explicit hypothesis here. A further task is to
derive it from conditions on the unlevered cash flow. The continuous-time
analogue of martingale-like growth is that the process obtained by multiplying
$X_s$ by $\exp(-\int_0^s g_u\,du)$ is a P-martingale for deterministic $g$.
We do not impose this on $C^L$ or claim that this property alone settles
infinite-horizon transversality.

## 5. Relation to Löffler (2004), Section C, Theorem 2

The paper starts with the levered price dynamics and the deterministic
levered payout yield $\delta_s=C_s^L/V_s^L$ in equation (11). We instead
start with the unlevered cash flow. To compare the results, specialize to the
paper's model. Let $L_t$ denote the tax shield as a fraction of levered value,
not the debt ratio $l_t$. The paper's tax shield formula and APV identity give

$$
L_t=\int_t^T a_s e^{-\int_t^s\delta_u\,du}\,ds,
\qquad V_t^U=(1-L_t)V_t^L.
$$

Here $T$ is the upper limit for tax savings. A regular multiplicative price
diffusion need not reach zero at finite $T$. We do not infer an end-of-life
condition from that diffusion. We assume that the tax savings included in
$L$ account for the entire difference between the two values.

For continuous coefficients, differentiating gives $L'_t=\delta_tL_t-a_t$.
If $1-L_t$ is positive, the product rule and the definition of the unlevered
payout yield give, respectively,

$$
\mu_t^L-\mu_t^U=\frac{L'_t}{1-L_t},
\qquad
\delta_t^U=\frac{\delta_t-a_t}{1-L_t}.
$$

Equation (12) of the paper compares drift parameters. The difference is
unchanged if one adds the same levered payout yield to both capital gains.
For a comparison of expected total returns, however, each firm must be
credited with its own payments relative to its own price. Since
$\delta_t^U-\delta_t=L'_t/(1-L_t)$, the differences cancel:

$$
k_t^{TCF}=k_t^U,\qquad k_t^{WACC}=k_t^U-\tau r_{f,t}l_t.
$$

Thus it is the interpretation of the rates that requires care, not the
application of Itô's product rule. If the upper limit is infinite, the
coefficients are constant, the levered payout yield is positive and the
perpetual tax shield is priced by the stated integral, then $L=a/\delta$.
For $a\lt\delta$ we recover $V^L=V^U/(1-a/\delta)$ and both payout yields coincide.

## 6. Check against the discrete TCF adjustment

Use simple period rates $kh$ and $rh$ for an interval of length $h$, where
$k$ is the unlevered cost and $r$ the risk-free rate. Dividing the discrete
TCF adjustment by $h$ gives the annualized rate

$$
k^{TCF}(h)=k-\tau r l\,\frac{(k-r)h}{1+rh}.
$$

As $h$ decreases to zero the difference from $k$ vanishes. This checks the
rate formula; it does not prove convergence of stochastic price processes.
See the discrete theorem **milesEzzell_tcf_adjustment** in
[AdjustmentFormulas.lean](../../../MathFinLib/Pricing/DCF/AdjustmentFormulas.lean#L289).

## 7. What the Lean draft checks

| Declaration | Inputs and conclusion |
|---|---|
| tcf_gap | Algebraic gap for a nonzero price. |
| tcf_valuation | TCF formula given the discounted P-mean derivative and zero final value. |
| uplift_deriv, tcf_cutoff | Integrating factor and cutoff identity given the discounted Q-mean derivative. |
| wacc_valuation | Finite WACC integral given termwise pricing and zero final value. |
| tcf_perpetual | Convergence of adjusted Q-valuations given adjusted Q-transversality. |
| tcf_adjustment | Local TCF and WACC identities given the share derivative and the capital-gain relation. |
| annualize, tcf_limit | Scaling and right limit of the discrete scalar TCF formula. |

The calculus uses continuous real functions where specified and two-sided
derivatives at the endpoints, hence requires suitable extensions there.
For the financial interpretation take $t\le T$. The scalar file ContinuousTCF.lean has no probability
space. It does not derive the mean equations from FTAP, formalize conditional
Fubini, derive the tax shield integral from an SDE, or derive termwise pricing
from growth. The local adjustment and the integral results have separate
hypotheses. The rates in the limit calculation are scalar inputs, not instances
of the discrete stochastic theorem.

## References

- Löffler, A. (2004). [Zwei Anmerkungen zu WACC](https://www.wiwiss.fu-berlin.de/fachbereich/bwl/pruefungs-steuerlehre/loeffler/forschung/Loeffler_2004_-_ZfB_-_WACC.pdf). *Zeitschrift für Betriebswirtschaft* 74, 933–942, Section C, Theorem 2, equations (11), (12) and (14).
- Miles, J. A. and J. R. Ezzell (1980). The Weighted Average Cost of Capital, Perfect Capital Markets, and Project Life: A Clarification. *Journal of Financial and Quantitative Analysis* 15, 719–730.
