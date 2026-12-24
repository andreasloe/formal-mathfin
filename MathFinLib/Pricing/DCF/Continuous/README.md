# DCF in continuous time

We study discounted cash flow valuation in continuous time, starting from unlevered cash flows and the unlevered cost of capital. We derive the total cash flow (TCF) and WACC valuation formulas under market-value financing.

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
[an equivalent martingale measure](../../EquivMartingaleMeasure.lean)
for the **sum** $v+A$. Since the payments through $t$ are already known,
subtracting them from both sides of the martingale equation yields

```math
v_t=E_t^Q[v_u+(A_u-A_t)].
```

At the end of life the ex-payment price is zero. For a discounted payment
rate $c$, the increment is the integral of $c$ from $t$ to $u$. This leaves
the time integral **inside** the conditional expectation.

[ContinuousGains.lean](ContinuousGains.lean) treats each pair of dates separately,
assuming integrability and observability of the past payments. It also applies
[the forward no-arbitrage theorem](../../ContinuousMarket.lean)
to gains traded by simple strategies. It does not infer a pricing measure
from no arbitrage. The [Brownian example](../../FTAP/ContinuousFTAP.lean)
and [Girsanov results](../../Girsanov.lean) supply measures for
specific models, not automatically for this firm's gains.

[ConditionalPayments.lean](ConditionalPayments.lean) addresses the next step.
Fix the information at date $t$. If the discounted payment rates and their
chosen conditional means satisfy the stated integrability and measurability
conditions, then

```math
E_t^Q\left[\int_t^u c_s\,ds\right]=\int_t^u E_t^Q[c_s]\,ds.
```

The draft compares the two sides on each event observable at $t$ and
applies Fubini there. It assumes compatible versions of the conditional
means, including measurability of their time integral. The connection to
the derivative in Section 3 still needs proof. For Section 2 the analogous argument uses $P$ and TCF discounting.
The risk-neutral result alone does not give the P-valuation.

## 1. What do the investors receive?

We start with the unlevered cash flow after corporate income tax per unit
of time, $X_s$, and the unlevered cost of capital, $k_s^U$. We want to
determine the value of the levered firm. Both firms have the same operating
cash flows. The levered firm continuously sets debt equal to $l_s V_s^L$.
Debt earns the risk-free rate and interest is fully deductible. The tax
saving therefore increases the payment to all providers of capital from
$X_s$ to $X_s+\tau r_{f,s}l_s V_s^L$ per unit of time.

Suppose ex-payment prices are positive. Let $\mu_s^U$ and $\mu_s^L$ denote
the expected relative changes in these prices per unit of time under $P$,
excluding payments. The TCF cost of capital is the instantaneous expected
total return to all providers of capital of the levered firm. It includes
both the change in price and the payments they receive.

| Cost of capital | Payment per unit of time at $s$ | Value at $s$ | Definition |
|---|---|---|---|
| Unlevered | $X_s$ | $V_s^U$ | $k_s^U=\mu_s^U+X_s/V_s^U$ |
| TCF | $X_s+\tau r_{f,s}l_s V_s^L$ | $V_s^L$ | $k_s^{TCF}=\mu_s^L+X_s/V_s^L+\tau r_{f,s}l_s$ |
| WACC | $X_s$ | $V_s^L$ | $k_s^{WACC}=\mu_s^L+X_s/V_s^L$ |

Subtracting the last two definitions gives
$k_s^{TCF}-k_s^{WACC}=\tau r_{f,s}l_s$. This identity requires neither
deterministic costs of capital nor martingale-like cash flows.

### Motivation for a deterministic payout yield

As in the [discrete-time DCF theory](../ProportionalValue.lean), suppose
that the unlevered cash flow rate $X_t$ exhibits martingale-like growth
under the physical measure $P$. For a deterministic growth rate $g$,
assume that $X_s\exp(-\int_0^s g_u\,du)$ is a true P-martingale. Then

```math
E_t^P[X_s]=X_t\exp\left(\int_t^s g_u\,du\right).
```

Assume further that the unlevered cost of capital $k^U$ is deterministic
and that the unlevered P-valuation formula is valid (for example, under
the corresponding discounted-gains martingale and conditional integration
conditions). For a finite life $T$ with no separate terminal payment,

```math
\begin{aligned}
V_t^U
&=\int_t^T e^{-\int_t^s k_u^U\,du}E_t^P[X_s]\,ds\\
&=X_t\int_t^T e^{-\int_t^s(k_u^U-g_u)\,du}\,ds.
\end{aligned}
```

Thus the unlevered firm value is a deterministic multiple of the current
unlevered cash flow rate. For $t<T$, wherever the value is nonzero, the
unlevered payout yield is

```math
\delta_t^U=\frac{X_t}{V_t^U}
=\left(\int_t^T e^{-\int_t^s(k_u^U-g_u)\,du}\,ds\right)^{-1}.
```

The deterministic unlevered payout yield is therefore motivated by the
same economic assumptions as proportionality in discrete-time DCF theory.
This argument does not assume martingale-like growth of levered payments.

The determinism of the levered total payout yield
$\delta_t=X_t/V_t^L+\tau r_{f,t}l_t$ is a separate question. It follows
if the ratio $V_t^L/V_t^U$ is deterministic and nonzero and the tax-saving
rate $\tau r_{f,t}l_t$ is deterministic. The argument above alone does not
establish that ratio or termwise equivalence between P- and Q-valuation.
A separate terminal liquidation payment also requires an additional
condition on its conditional value to obtain proportionality. This
motivation is not yet a formal Lean result in the continuous-time draft.

## 2. Valuing the firm by TCF

Fix a date $t$. Suppose the TCF cost of capital is deterministic but may
vary over time. Discount the expected future price at this cost of capital:

```math
z(s)=e^{-\int_t^s k_u^{TCF}\,du} E_t^P[V_s^L].
```

If discounted gains form a true P-martingale and conditional integration
and differentiation are justified, the fall in the discounted expected
price equals the discounted expected payment per unit of time:

```math
-z'(s)=e^{-\int_t^s k_u^{TCF}\,du}
E_t^P[X_s+\tau r_{f,s}l_s V_s^L].
```

The scalar Lean proof starts from this derivative. At the end of life
$V_T^L=0$. Integrating from $t$ to $T$ gives the TCF valuation formula:

```math
V_t^L=\int_t^T e^{-\int_t^s k_u^{TCF}\,du}
E_t^P[X_s+\tau r_{f,s}l_s V_s^L]\,ds.
```

To apply this formula we would need to know future market values in order
to calculate the interest tax savings. We now eliminate those values.

## 3. Eliminating the unknown future debt balances

Suppose the risk-free rate and the debt ratio are deterministic. Write
$y(s)$ for the discounted expected levered price and $q(s)$ for the
discounted expected unlevered payment per unit of time under $Q$:

```math
y(s)=e^{-\int_t^s r_{f,u}\,du}E_t^Q[V_s^L],
\qquad q(s)=e^{-\int_t^s r_{f,u}\,du}E_t^Q[X_s].
```

The discounted expected gains equation under $Q$ gives

```math
y'(s)=-q(s)-\tau r_{f,s}l_s y(s).
```

Since the interest tax saving is proportional to the price, the product
rule allows us to absorb it into the discount factor:

```math
\frac{d}{ds}\left(e^{\int_t^s\tau r_{f,u}l_u\,du}y(s)\right)
=-e^{\int_t^s\tau r_{f,u}l_u\,du}q(s).
```

Integrating to any cutoff $T$ gives

```math
V_t^L=\int_t^T e^{\int_t^s\tau r_{f,u}l_u\,du}q(s)\,ds
+e^{\int_t^T\tau r_{f,u}l_u\,du}y(T).
```

At the end of life the last term is zero. At an intermediate date it is
the adjusted discounted expected price. For an infinite life the relevant
condition is adjusted Q-transversality:

```math
\lim_{T\to\infty}e^{-\int_t^T r_{f,u}(1-\tau l_u)\,du}E_t^Q[V_T^L]=0.
```

Ordinary Q-transversality only requires $y(T)\to0$. For constant positive
$\tau r_f l$, adding $e^{-\tau r_f l(s-t)}$ to $y(s)$ preserves the
differential equation and ordinary Q-transversality but increases the
adjusted terminal term by one. This illustration is not a Lean theorem here.

## 4. From the unlevered cost of capital to the levered firm value

We now use the given deterministic unlevered cost of capital. Assume that
discounting under $P$ at this cost and discounting under $Q$ at the risk-free
rate give the same present value for each individual unlevered payment:

```math
q(s)=e^{-\int_t^s k_u^U\,du} E_t^P[X_s].
```

Substitution in the cutoff identity at the end of life gives

```math
V_t^L=\int_t^T e^{-\int_t^s (k_u^U-\tau r_{f,u}l_u)\,du} E_t^P[X_s]\,ds.
```

The right-hand side now contains no future levered prices. To identify a
local return from this representation we need the relation at all dates
and suitable regularity. Section 5 establishes the return identities
separately under proportionality assumptions.

Termwise equivalence is an explicit hypothesis here. A further task is to
derive it from conditions on the unlevered cash flow. The martingale-like growth assumption introduced in Section 1 motivates
a deterministic unlevered payout yield. It is not imposed on levered
payments and alone does not justify dropping the terminal term at an
infinite horizon.

## 5. Relation to Löffler (2004), Section C, Theorem 2

The paper starts with the levered price dynamics and the deterministic
levered payout yield $\delta_s=X_s/V_s^L+\tau r_{f,s}l_s$ in equation (11).
We instead start with the unlevered cash flow. To compare the results,
specialize to the paper's model. Let $L_t$ denote the tax shield as a
fraction of levered value, not the debt ratio $l_t$. The paper's tax shield
formula and APV identity give

```math
L_t=\int_t^T \tau r_{f,s}l_s e^{-\int_t^s\delta_u\,du}\,ds,
\qquad V_t^U=(1-L_t)V_t^L.
```

Here $T$ ends the tax savings under consideration. A regular multiplicative
price diffusion does not by itself imply a zero end-of-life value. We assume
that the tax savings included in $L$ account for the entire difference
between the two values.

For continuous coefficients, differentiating gives
$L'_t=\delta_tL_t-\tau r_{f,t}l_t$. For $1-L_t\gt0$, the product rule and the
definition of the unlevered payout yield give, respectively,

```math
\mu_t^L-\mu_t^U=\frac{L'_t}{1-L_t},
\qquad
\delta_t^U=\frac{X_t}{V_t^U}=\frac{\delta_t-\tau r_{f,t}l_t}{1-L_t}.
```

**What equation (12) does and does not establish.** Equation (11) writes
the relative drift of the ex-payment price as $r_t^L-\delta_t$. The proof
of (12) correctly computes the difference in the two price drifts. If
$r_t^U$ in (12) denotes the unlevered cost of capital, however, (12) is
incorrect whenever $L'_t\ne0$. The error is to add the levered payout
yield $\delta_t$ to the unlevered price drift instead of adding
$\delta_t^U$. The former gives $\mu_t^U+\delta_t$, which need not be the
expected return earned by investors in the unlevered firm.

In fact $\delta_t^U-\delta_t=L'_t/(1-L_t)$. This difference offsets the
difference in capital gains. With each firm's own payout yield we obtain

```math
k_t^{TCF}=k_t^U,\qquad k_t^{WACC}=k_t^U-\tau r_{f,t}l_t.
```

For constant coefficients, a positive levered payout yield and an infinite
horizon, assume that the stated integral prices the perpetual tax shield.
Then $L=\tau r_f l/\delta$ is constant, so the two payout yields coincide.
For $\tau r_f l\lt\delta$ we recover the paper's formula

```math
V^L=\frac{V^U}{1-\tau r_f l/\delta}.
```

## 6. Check against the discrete TCF adjustment

For a period of length $\Delta t$, take the simple period rates
$k^U\Delta t$ and $r_f\Delta t$. Dividing the discrete TCF adjustment by
$\Delta t$ gives the annualized cost of capital

```math
k^{TCF}(\Delta t)=k^U-\tau r_f l\,\frac{(k^U-r_f)\Delta t}{1+r_f\Delta t}.
```

As $\Delta t$ decreases to zero, the TCF cost of capital tends to $k^U$.
This checks the rate formula; it does not prove convergence of stochastic
price processes. See the discrete theorem **milesEzzell_tcf_adjustment** in
[AdjustmentFormulas.lean](../AdjustmentFormulas.lean#L289).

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

- Löffler, A. (2004). [Zwei Anmerkungen zu WACC](https://www.wiwiss.fu-berlin.de/fachbereich/bwl/pruefungs-steuerlehre/loeffler/forschung/Loeffler_2004_-_ZfB_-_WACC.pdf). *Zeitschrift für Betriebswirtschaft* 74, 933–942 (in German), Section C, Theorem 2, equations (11), (12) and (14).
- Miles, J. A. and J. R. Ezzell (1980). The Weighted Average Cost of Capital, Perfect Capital Markets, and Project Life: A Clarification. *Journal of Financial and Quantitative Analysis* 15, 719–730.
