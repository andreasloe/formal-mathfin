# DCF in continuous time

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


We study discounted cash flow valuation in continuous time under market-value financing. The main model has finite lifetime, a common liquidation payment and deterministic unlevered payout yield. We distinguish assumptions about the market from conclusions of the valuation argument.

**Current status.** Workflow run `51774793727` compiled all eight continuous DCF research files at commit `e1e33dbe9` and checked their axiom reports; all 74 reports list only `propext`, `Classical.choice` and `Quot.sound`. After the subsequent upstream merge, run `51776118067` failed before checking the DCF files because `ItoFormulaGBM.lean` was deleted; its direct import `ItoFormulaItoProcess.lean` was also deleted. The merged branch is therefore not verified. `finite_liquidation_from_gains_nnreal` assumes one common Q is an EMM for both firms' discounted gains, derives the unlevered Q reinvested-wealth martingale from the unlevered gains EMM, and retains the P-side wealth martingale and explicit regularity conditions. Under continuous Brownian paths, the Brownian gains bridge derives the payout measurability and integrability conditions but still assumes the conditional-flow identity. No market completeness or uniqueness is assumed. APV and FTE remain out of scope. See Section 8 for dependencies and open steps.

[Work plan](PR_DRAFT.md) · [Research notes](PaperNotes.md). This is a separate development from the merged discrete-time theory. The workflow checks the eight research files and their pricing imports, not a fresh build of the entire repository.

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

After liquidation the ex-payment price is zero. If the cutoff is immediately before liquidation, its price instead represents the terminal payment. For a discounted running payment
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
the derivative in Section 3 is addressed by `conditional_tcf_paths` and
`TCFFromGains.lean` under continuous-version hypotheses; see Section 8. For Section 2 the analogous argument uses $P$ and TCF discounting.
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

## 2. Valuing the firm by TCF: the running-payment case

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

For a model without a separate liquidation payment the last term is zero at the end of life. For a pre-liquidation cutoff it represents the adjusted discounted expected liquidation payment. At an intermediate date it is the adjusted discounted expected price. For an infinite life the relevant
condition is adjusted Q-transversality:

```math
\lim_{T\to\infty}e^{-\int_t^T r_{f,u}(1-\tau l_u)\,du}E_t^Q[V_T^L]=0.
```

Ordinary Q-transversality only requires $y(T)\to0$. For constant positive
$\tau r_f l$, adding $e^{-\tau r_f l(s-t)}$ to $y(s)$ preserves the
differential equation and ordinary Q-transversality but increases the
adjusted terminal term by one. The corresponding nonuniqueness phenomenon is formalized in `TCFUniqueness.lean`; see Section 8.7.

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

Termwise equivalence is an explicit hypothesis of the scalar theorem. The finite-liquidation theorem derives the Q-side unlevered reinvested-wealth martingale from a common EMM for discounted gains, subject to the conditional-integration and regularity premises in Section 8.5; its P-side wealth martingale remains a separate premise. Justifying these conditions in a specified common market remains open. The martingale-like growth assumption introduced in Section 1 motivates
a deterministic unlevered payout yield. It is not imposed on levered
payments and alone does not justify dropping the terminal term at an
infinite horizon.

### Finite lifetime with liquidation

The current finite-life Brownian application uses constant coefficients. It retains a common pre-distribution terminal payment $H$, assumes constant payout yield $d$, risk-free rate $r$, tax rate $\tau$, and debt ratio $l$, and sets $X_s=dV_s^U$. The unlevered cost is defined by $k^U=\mu+d$. The new nonnegative-time theorem in [FiniteLiquidation.lean](FiniteLiquidation.lean) states, under its common-market and regularity hypotheses,

```math
V_t^L=F(t)V_t^U,\qquad
V_t^L=\int_t^T e^{-(k^U-\tau r l)(s-t)}E_t^P[X_s]\,ds
+e^{-(k^U-\tau r l)(T-t)}E_t^P[H].
```

Here $F(t)$ is the deterministic multiple derived by the scalar valuation equations:

```math
F(t)=\int_t^T e^{(\tau r l-d)(s-t)}d\,ds
+e^{(\tau r l-d)(T-t)}.
```

In particular, $F(T)=1$. These are fixed-date conclusions, not a simultaneous process identity. The Lean theorem uses continuous versions of conditional expectations and states the P-side term through such a version. The common Q for both gains processes, the P-side reinvested-wealth martingale, and the conditional-integration, measurability, integrability, path-integrability and continuous-version conditions remain explicit hypotheses. The current Brownian Q gains application additionally assumes the conditional payment-flow identity; it does not construct a common EMM for the levered firm.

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

## 7. Scalar results in the Lean draft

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
space. It does not itself derive the mean equations from gains or formalize conditional Fubini; those steps are addressed in the other modules described in Section 8. The scalar file does not derive the tax shield integral from an SDE or termwise pricing from growth. The local adjustment and the integral results have separate
hypotheses. The rates in the limit calculation are scalar inputs, not instances
of the discrete stochastic theorem.

## 8. Mathematical inventory and proof dependencies

This inventory follows the economic argument rather than the import order.
The main model has finite lifetime and a separate liquidation payment.
**Lean result** below means that a declaration with a proof is present in
the source; it does not certify a fresh successful build. **Mathematical
argument** means a derivation outside Lean. **Open** identifies a missing
connection or justification, not necessarily a false statement.

### 8.1. Market and valuation measure

**Assumptions.** A filtered probability space, physical measure P, and an
equivalent martingale measure Q for discounted cumulative gains. Past
discounted payments are measurable at the valuation date and integrable.
For the running-payment representation, assume pathwise interval
integrability. No Brownian representation or completeness is needed for
these conditional results.

**Lean results.** [ContinuousGains.lean](ContinuousGains.lean):
`value_at_cutoff`, `value_at_end_of_life`, `value_of_flow` and `gains_no_arbitrage`.
Subtract past payments from the conditional martingale equation; split the
pathwise integral at the valuation date. The last theorem applies the
existing forward no-arbitrage result to gains and simple strategies.

**Open.** Construct a common market for both firms, debt and the money
market account, or explicitly assume a common Q. No converse FTAP for
this particular model is proved. Specify a Brownian model and conditions
ensuring true rather than merely local martingales if a diffusion-based
derivation is desired.

### 8.2. Unlevered firm and deterministic payout yield

**Assumptions.** Write X for the unlevered after-tax operating cash-flow
rate, V for the unlevered pre-liquidation value, d for its deterministic
payout yield, k for its deterministic physical cost of capital and r for
the deterministic risk-free rate. The main proportional model assumes
X = d V before liquidation. Deterministic costs of capital and
deterministic payout yields are distinct assumptions.

**Mathematical argument.** Section 1 derives proportionality in the
alternative model without a separate terminal payment, conditional on
valid P-valuation and true martingale-like growth of X. With a liquidation
payment H, the same calculation has an additional term:

```math
V_t=X_t\int_t^T e^{-\int_t^s(k_u-g_u)\,du}\,ds
       +e^{-\int_t^T k_u\,du}E_t^P[H].
```

For example, H = h X_T with deterministic h > 0 and the same growth
assumption makes the coefficient deterministic, including the terminal
contribution. This is a sufficient additional model assumption, not a
necessary condition or a Lean theorem. The no-terminal-payment coefficient
vanishes at T, so its reciprocal generally cannot be assumed continuous
on the closed lifetime interval.

**Lean results.** [FiniteLiquidation.lean](FiniteLiquidation.lean):
`discounted_price`, `payment_version`, `payout_split`.
For M equal to P or Q, let a equal k or r respectively. Assume the
stopped reinvested-payout wealth, discounted at a, is a true M-martingale.
Pull the deterministic factors out of conditional expectation to obtain

```math
e^{-\int_t^s a_u\,du}E_t^M[V_s]
=e^{-\int_t^s d_u\,du}V_t,\qquad t\le s\le T.
```

Multiplication by d(s) prices the running payment; multiplication by one
prices the pre-distribution terminal value. The scalar payout split follows
by integrating the derivative of the survival factor.

Given the relevant wealth-martingale hypotheses and continuous d, `discounted_price`
also suggests choosing both conditional versions explicitly as
`p s ω = q s ω = uplift (-d) t s * V t ω`. They then have continuous
paths and satisfy the required fixed-s conditional-mean identities. This
choice still leaves the separate conditions on the levered conditional
version and on conditional integration to be checked; the reduction of
the theorem's hypotheses is not yet a Lean result.

#### Drift-defined unlevered cost of capital

The proposed continuous-time definition is through the ex-payment price
drift, not through a martingale identity. Under P, model the unlevered
price and payout by

```math
dV_s^U=\mu_s^U V_s^U\,ds+\sigma_s^U V_s^U\,dW_s^P,\qquad
X_s=d_sV_s^U,\qquad k_s^U:=\mu_s^U+d_s.
```

Here `d` is the deterministic payout yield, and k's determinism is a
separate model assumption. If d is deterministic and k is deterministic,
the equation k = μ + d entails deterministic μ; neither follows just
from an EMM. On a finite interval assume the deterministic rates are
integrable so the factors below are defined. For a valuation date t, the
process required by `discounted_price` is exactly

```math
Z_s^k=\frac{\operatorname{uplift}(-k,t,s)}
            {\operatorname{uplift}(-d,t,s)}V_s^U
     =e^{-\int_t^s\mu_u^U\,du}V_s^U.
```

The Itô product rule cancels the drift and gives
`dZ_s^k = e^{-integral_t^s μ} σ_s^U V_s^U dW_s^P`.
Thus the price-drift definition proves a **local** martingale, subject
to the usual predictability and local square-integrability of the
diffusion. Mathematically, locally integrable deterministic rates suffice
for the finite-variation discount factor; the current Brownian Itô
framework uses continuous adapted coefficients, so formalizing only
locally integrable rates may require a product rule for an absolutely
continuous finite-variation factor. Do not strengthen the model rates to
continuous merely to fit the current API. The drift identity does not, by
itself, prove the true martingale assumed by
`discounted_price` and `finite_liquidation_from_gains`. This is a
consequence to establish from the model, not a definition of k.

**Existing infrastructure and scope.**

- [EquivMartingaleMeasure.lean](../../EquivMartingaleMeasure.lean):
  `MathFinLib.IsEMM` packages equivalence of P and Q and a true martingale
  for the particular process given to it. `IsEMM.integrable` and
  `IsEMM.condExp_eq` expose integrability and conditional pricing before
  the horizon. This does not assert a martingale for another asset or
  transfer a martingale between equivalent measures.
- [ContinuousGains.lean](ContinuousGains.lean):
  `MathFinLib.DCF.Continuous.gains`,
  `value_at_cutoff`, and `value_of_flow` use that EMM in general
  probability spaces for the specified discounted price plus cumulative
  payments. They do not construct the EMM.
- [ItoFormulaAdaptedUnbounded.lean](../../Probability/Brownian/Ito/ItoFormulaAdaptedUnbounded.lean):
  `MathFinLib.ItoFormulaAdapted.localItoProcess` is a finite-horizon
  Brownian Itô process with continuous adapted drift and diffusion
  coefficients. It is not a general semimartingale definition.
- [ItoFormulaAdaptedProcess.lean](../../Probability/Brownian/Ito/ItoFormulaAdaptedProcess.lean):
  `ito_formula_adapted_unbounded_process` gives Itô's formula for
  continuous adapted coefficients; `exists_localMartingale_ito_formula`
  supplies a continuous local-martingale version of the stochastic term
  after subtracting the drift integral.
- [ItoProcessLocalMartingale.lean](../../Probability/Brownian/Ito/ItoProcessLocalMartingale.lean):
  `isLocalMartingale_localItoProcess_iff_drift_eq_zero` and
  `isLocalMartingale_localItoProcess_iff_ae_prod` characterize when this
  library's Itô process is a local martingale. They require a continuous
  version adapted to its null-augmented Brownian filtration, frozen at
  the finite horizon.
- [ItoProductRule.lean](../../Probability/Brownian/Ito/ItoProductRule.lean):
  `ito_product_rule_process` and `_split` prove the product rule for two
  processes built with the library's Brownian Itô construction. This can
  support the deterministic discount-factor calculation; it is not a
  semimartingale product API for arbitrary filtered spaces.
- [ItoIntegralProcessGeneral.lean](../../Probability/Brownian/Ito/ItoIntegralProcessGeneral.lean):
  `itoIntegralProcessGen_isMartingale` and `itoProcess_isMartingale`
  give a true L² martingale for an integrand already in the Brownian
  `Lp ℝ 2` time-space. To apply this to Z, one must prove that
  `e^{-integral μ} σ^U V^U` is predictable and square-integrable and
  identify the resulting integral with the local integral in the Itô
  decomposition.
- [BoundedLocalMartingale.lean](../../Probability/Martingales/BoundedLocalMartingale.lean):
  `locally_bounded_localMartingale_is_martingale` promotes an adapted
  local martingale if it has a deterministic uniform bound on each finite
  time interval; `bounded_localMartingale_is_martingale` is its global
  bounded special case. A stochastic exponential is generally not
  deterministically bounded, so these results do not alone settle the
  present model. No class-D promotion theorem for this wealth process was
  found in the relevant library.
- [BrownianMartingale.lean](../../Probability/Brownian/BrownianMartingale.lean)
  and [ContinuousFTAP.lean](../../Pricing/FTAP/ContinuousFTAP.lean):
  `IsFilteredPreBrownian.waldExponential_isMartingale` and
  `discountedGBM_isMartingale` directly prove the true martingale in the
  constant-coefficient GBM case. `ItoFormulaGBM.lean`'s
  `ito_formula_gbm` separately identifies its drift and diffusion. This
  is the no-new-infrastructure model for the nonnegative-time DCF
  valuation interface.
- [Pricing/Girsanov.lean](../../Pricing/Girsanov.lean):
  `bs_discounted_isEMM` constructs the constant-coefficient finite-horizon
  Girsanov measure and proves the discounted price is an EMM.
  `discounted_isEMM_of_novikov` builds a finite-horizon EMM from a
  predictable market price of risk under its Novikov condition.
  [NovikovGirsanov.lean](../../Probability/Brownian/Girsanov/NovikovGirsanov.lean)
  provides `isExpQMartingale_of_novikov` and
  `girsanov_of_novikov`. These results establish a density measure and
  risk-neutral Brownian structure in their specified model; they are not
  a direct theorem promoting the P-side reinvested wealth above.

The local/true distinction is substantive. An instantaneous drift
identity gives zero finite-variation drift after discounting, hence a
local martingale. To obtain the `Martingale` required by the DCF theorem,
one can instead prove the discounted stochastic integrand is L² and use
`itoProcess_isMartingale`, or establish an applicable uniform
integrability / true-stochastic-exponential result. The constant
coefficient GBM theorem is a proved instance. Fixed-time integrability
alone is insufficient in general: strict local martingales exist. The
bounded-local-martingale theorem has a deterministic pathwise bound
requirement and should not be substituted for an unstated moment
argument. There would be circularity if k were defined by requiring this
discounted wealth to be a true martingale, or if the payout/price
relationship were derived by assuming the same termwise pricing identity
that the WACC proof later uses. Defining k from the ex-payment drift
avoids that circularity: drift cancellation yields only a local
martingale, and a separate integrability or uniform-integrability
argument must establish the true martingale.

**Q-side derivation from an EMM.** Use the same P,Q,F, and the existing
`IsEMM` for the *unlevered* discounted gains, not just
`finite_liquidation_from_gains`'s `hQgain` for levered gains. Write the
valuation-date normalized gain martingale as

```math
G_s=e^{-\int_t^s r_u\,du}V_s^U+
      \int_t^s e^{-\int_t^u r_v\,dv}d_uV_u^U\,du.
```

Set `B_s=e^{integral_t^s d}`. Deterministic finite-variation
integration by parts gives
`B_s G_s = V_t^U + integral_t^s B_u dG_u`, while
`B_s e^{-integral_t^s r}=e^{-integral_t^s(r-d)}`.
Consequently the reinvested wealth required on the Q side is a true
martingale whenever the unlevered gains process is a true Q-martingale
and the product / conditional-Fubini argument is justified. With
deterministic integrable rates on a finite horizon, B and its variation
are bounded; the martingale's integrability bounds the time-integrated
terms. This general argument does not need Brownian motion or a new
stochastic integral against G. It still requires a distinct EMM for the
unlevered gains (or a market EMM that explicitly includes that asset),
and compatible payment, terminal-value and time-extension conventions.
`hQgain` for the levered gains alone does not imply it.

For a Brownian Q model with ex-payment drift `r-d`, the local Itô
calculation gives the same zero drift for the reinvested price; true
martingality can then be obtained from the unlevered-gains EMM or a
separate true-martingale criterion. `IsEMM` is already a true, not local,
martingale notion. Equivalence P≈Q transfers null sets but neither
integrability nor the martingale property; density-weighted
integrability/conditional identities are needed for change-of-measure
arguments.

**Stopped gains/wealth equivalence.** For an adapted value process V and
constant a,d, let

```math
G_t=e^{-at}V_t+A_t,\qquad
A_u-A_s=\int_s^u e^{-az}dV_z\,dz,\qquad
M_t=e^{-(a-d)t}V_t,
```

and stop both processes at the finite horizon T. The declaration
`stopped_discounted_gains_iff_reinvested_wealth` proves that G is an
equivalent-measure discounted-gains martingale if and only if M is a true
martingale, under its stated adaptedness, integrability, flow-increment and
conditional-integration hypotheses. In the G-to-M direction,
`discounted_gains_conditional_volterra` gives the conditional integral
equation and `continuous_volterra_const_eq_exp` solves it. In the M-to-G
direction, `reinvested_martingale_discounted_gains_emm` uses the conditional
mean of M and the conditional payout-integral identity. That latter identity
is still an explicit conditional-integration premise, not a consequence
derived from product-integrability hypotheses in the current code. The
equivalence is Brownian-independent and does not assert that equivalence of
measures alone transfers a martingale.

**Formalization boundary and proposed implementation.** The constant
GBM specialization can reuse `discountedGBM_isMartingale`; the Brownian
local-drift route can reuse the Itô and product-rule declarations above;
the Q gains route can use `IsEMM`, `value_of_flow`, and conditional
Fubini. A Brownian market is not needed for the gains-based valuation or
the Q-side finite-variation argument on a general filtered probability
space. It is part of the stated diffusion model and the current direct
P-side Itô formalization; replacing it with general semimartingale price
dynamics would require infrastructure not currently identified. The
general time-varying multiplicative SDE is not yet covered end-to-end:
the current Itô framework uses Brownian motion, continuous
adapted coefficients and null-augmented natural filtration. A
square-integrability proof for the discounted stochastic integrand could
use `itoProcess_isMartingale`; no general local-to-true criterion for the
resulting stochastic exponential is packaged for this use.
**Constant-coefficient Brownian instance.**
[ContinuousTCF.lean](ContinuousTCF.lean) defines
`unleveredCost μ d = μ + d` for general real-valued coefficient functions;
[ConstantCoefficientP.lean](ConstantCoefficientP.lean) uses that definition.
For constant μ, σ, d, `gbmValue` is defined only on `ℝ≥0`;
`gbmValue_reinvested_martingale` reuses
`discountedGBM_isMartingale`, and
`gbmValue_reinvested_martingale_Q_nonneg` constructs a finite-horizon
Girsanov measure using market price of risk `(μ - (r-d))/σ` and
`bs_discounted_isEMM`. Both concern the same process and filtered
measurable space. `gbmValue_relative_drift` reuses `ito_formula_gbm`.
`gbmValue_discounted_gains_isEMM_Q_nonneg` applies the M-to-G implication
to this same Q, value process and filtration, provided the cumulative
payments are adapted and integrable and the pathwise and conditional flow
conditions hold. The pathwise cumulative-payment increment is derived from
the integral representation. The theorem compiles and is axiom-checked;
these premises remain explicit in this general form. The continuous-path
corollary below discharges the payout regularity premises except for the
conditional-flow identity. Neither
theorem establishes a levered-firm gains EMM or a common EMM.

If all paths of the original Brownian process are continuous,
`gbmValue_flow_joint` proves joint payout measurability,
`gbmValue_flow_path` proves pathwise interval integrability, and
`gbmValue_payments_adapted` proves adaptedness of cumulative payments.
The continuous-path corollary
`gbmValue_discounted_gains_isEMM_Q_of_continuous_paths` uses these facts
and derives Q-integrability of interval flows and cumulative payments from
the GBM martingale and its absolute first moment. It still assumes the
conditional payout-flow identity. `IsFilteredPreBrownian` alone does not
assert path continuity; its continuous modification cannot automatically be
substituted inside path integrals of the original process.
`gbmValue_abs_moment_of_martingale` establishes
$E^Q|V_s|=|V_0|e^{\rho s}$ for $s\le T$, for arbitrary signed $V_0$, given
the unit-initial-value discounted martingale and $X_0=0$ Q-almost surely.
`gbmValue_abs_moment_Q_nonneg` applies it to the Girsanov-constructed Q.
`gbmValue_flow_integrable_prod` establishes finite-horizon product
integrability, using the pointwise absolute moment. Under the same unit-value
martingale hypothesis, `gbmValue_flow_abs_integral` states
$E^Q[\int_0^T |e^{-rs}dV_s|\,ds]
=|d||V_0|\int_0^T e^{-ds}\,ds$.
Deriving the conditional flow identity using conditional Fubini remains
open. Workflow run `51774793727` compiled and axiom-checked these declarations.

**Nonnegative-time interface.**
`FiniteLiquidation.lean` adds `discounted_price_nnreal`,
`liquidation_from_cutoff_nnreal`, and
`finite_liquidation_from_gains_nnreal`. The latter assumes one common Q is
an EMM for each firm's discounted gains, retains the P-side
reinvested-wealth martingale as a separate premise, and derives the stopped
Q-side unlevered wealth martingale using the new equivalence and explicit
regularity hypotheses. It states the finite-horizon result using `ℝ≥0`
values and filtrations; conditional versions and deterministic integrals
remain real-indexed. Workflow run `51769432425` compiled the eight files and
checked their axiom reports. The
finite-horizon P/Q GBM results do not by themselves discharge the general
conditional-integration, measurability, integrability, and continuous-version
conditions. The new constant-coefficient theorem states the payout formula
with the explicit economic term `τ*r*l`. Do not infer a levered EMM from the unlevered Girsanov
construction or claim a simultaneous process identity.
The time-varying model remains out of scope.

### 8.3. Finite lifetime and liquidation

**Assumptions.** At T both firms distribute the same pre-liquidation
value H, and their post-distribution values are zero. No additional tax
shield or financing payoff at T is included in this model. Debt settlement
is internal to the combined payment to all capital providers.

**Lean results.** The cutoff theorem retains the terminal value;
`value_at_end_of_life` instead uses a zero final value. The finite
liquidation module uses the former convention and a common terminal
payment. Its multiple satisfies
`multiple_end` (the multiple equals one at T).

**Open.** Explicitly connect the pre-distribution cutoff to a market
process with a terminal payment jump and zero post-distribution value.
The common terminal payment is an economic assumption, not a consequence
of no arbitrage or finite lifetime. Do not combine a zero terminal price
with an omitted liquidation payment.

### 8.4. Financing, taxation and the conditional gains equation

**Economic assumptions.** The debt ratio `l`, risk-free rate `r` and
corporate tax rate `τ` are constant; debt is risk-free with
`D = l V^L`, and interest is fully deductible. The interest tax saving
is `τ*r*l*V^L`, so the total levered payment rate is
`X + τ*r*l*V^L`. The general helper lemmas use an abstract coefficient
`b`; economic applications must instantiate it with the explicit
expression `τ*r*l`. The formalization does not construct a debt contract
or tax system.
Use discounted quantities at a fixed valuation date and write q and y
for the Q-conditional means of the discounted operating rate and levered
price, respectively.

**Lean results.** [ConditionalPayments.lean](ConditionalPayments.lean):
`conditional_payment_integral`, `conditional_tcf_cutoff`, `conditional_tcf_paths`.
Assume integrable time sections, integrable path integrals, measurability
of the integrated conditional version, and product integrability on each
observable event. Conditional Fubini follows by testing on those events
and swapping the integrals. Linearity gives the conditional cutoff.
With continuous versions of q and y almost surely and continuous b,
a countable dense subset of the time interval supplies a common
full-measure event; continuity extends the cutoff identity to all dates.
The fundamental theorem of calculus then supplies a differentiable
extension of y satisfying y' = -q - b y on the interval.

[TCFFromGains.lean](TCFFromGains.lean):
`tcf_from_gains` combines these steps with the EMM assumption,
the pathwise cumulative payment representation and the scalar integrating
factor. It establishes the adjusted Q-cutoff, including the terminal
conditional price. The real-time variants `value_of_flow_real` and
`tcf_from_gains_real` provide the same bridge on an `ℝ` time domain, with
date-zero-discounted values and payments and without imposing zero terminal
value. These fixed-date identities use the supplied conditional versions,
integrability and conditional-Fubini hypotheses.

**Open.** Verify the measurability, integrability and continuous-version
hypotheses in a specified market. `finite_liquidation_from_gains_nnreal` is the nonnegative-time bridge.
The older
`finite_liquidation_from_gains` retains the real-indexed interface.
The older real-time conditional argument does not require Brownian motion.
Establish the economic financing and tax assumptions explicitly; a
deterministic debt ratio alone does not establish risk-free debt.

### 8.5. Eliminating future debt and obtaining WACC

**Lean results.** [ContinuousTCF.lean](ContinuousTCF.lean):
`uplift_deriv`, `tcf_cutoff`, `wacc_valuation`.
For continuous b and q and a differentiable solution of the conditional
mean equation, differentiate the product of y with the integrating factor
exp(integral b) and integrate. The zero-terminal-value WACC theorem
additionally assumes termwise P/Q pricing equivalence.

[FiniteLiquidation.lean](FiniteLiquidation.lean):
`finite_unique`, `finite_wacc`, `liquidation_from_cutoff`,
`finite_liquidation_common_market`, `finite_liquidation_from_gains`.
The first proves uniqueness for a fixed terminal value by comparing
cutoff identities. The second assumes matching discounted unlevered
means, the levered mean ODE and the common terminal value. It constructs
a candidate solution from the deterministic multiple and uses uniqueness.
`liquidation_from_cutoff` assumes the two unlevered reinvested-wealth
martingales, Q absolutely continuous with respect to P, continuous
versions of the discounted means and the adjusted Q-cutoff. A countable
dense set and continuity transfer the termwise equality to a common
full-measure event, after which substitution yields

```math
V_t^L=F(t)V_t^U
=\int_t^T e^{-\int_t^s(k_u-b_u)\,du}E_t^P[X_s]\,ds
 +e^{-\int_t^T(k_u-b_u)\,du}E_t^P[H],
```

where

```math
F(t)=\int_t^T e^{\int_t^s(b_u-d_u)\,du}d_s\,ds
      +e^{\int_t^T(b_u-d_u)\,du}.
```

**Combining discount factors.** The Lean conclusion uses
`uplift b t s * p s`, where `p s` is a version of
`exp(-integral_t^s k) E_t^P[V_s]`. To rewrite the product as
`exp(-integral_t^s (k-b))`, it suffices that k and b are Lebesgue
integrable on [t,T]. The theorem assumes b continuous, but imposes no
integrability or continuity hypothesis on k. Consequently the
single-exponential WACC display above is its financial interpretation
under this additional condition, not literally the unconditional Lean
conclusion. This is a sufficient interval condition, not a claim that
continuity of k is necessary.

The supporting declarations
`multiple_formula`, `multiple_deriv`, `multiple_pos`, `multiple_shield`
give the integral representation, ODE F' = (d-b)F-d, positivity
when d is nonnegative, and the identity F-1 = integral of b against
the same exponential factor. Their proofs use scalar calculus and
the fundamental theorem of calculus.

**Status of the common-market results.** The existing
`finite_liquidation_common_market` is a one-line corollary of
`liquidation_from_cutoff`, not a derivation of the adjusted Q-cutoff.
The new nonnegative-time `finite_liquidation_from_gains_nnreal` takes both
unlevered and levered discounted-gains EMM assumptions under the same Q
and derives the Q cutoff through `tcf_from_gains`. Its proof was checked in
CI run `51754485661`.

- **Economic/model assumptions:** `V` is the same pre-distribution
  unlevered value process under P and Q; the payout yield `d` is
  deterministic; constant debt ratio `l`, risk-free rate `r`, and tax rate
  `τ` give the explicit interest saving `τ*r*l*V^L`; and `V T` supplies the
  common pre-distribution terminal payment.
- **Market assumptions:** a common Q is an EMM for both firms' discounted
  gains in `finite_liquidation_from_gains_nnreal`. Its P-side
  reinvested-wealth martingale remains a separate hypothesis. The
  unlevered Q-side wealth martingale is derived from the unlevered gains
  EMM using the stopped equivalence and the listed regularity conditions.
  `gbmValue_discounted_gains_isEMM_Q_nonneg` conditionally connects the
  constructed Brownian Q to the unlevered gains EMM; its conditional-flow
  and integrability premises remain to be discharged. This does not prove
  an EMM for the levered firm's gains or establish a common EMM. No market
  completeness or uniqueness is assumed.
- **Mathematical valuation premise:** For `finite_liquidation_common_market`
  alone, `hcut` is an input. The combined `finite_liquidation_from_gains`
  derives it from the levered discounted-gains EMM, payment-integral
  representation and conditional-integration hypotheses (Section 8.4).
  The new theorem derives its cutoff through `tcf_from_gains`; its abstract
  helper parameter `b` is instantiated by `τ*r*l` in the economic model.
- **Technical proof conditions:** `d` and the general helper coefficient
  `b` are continuous; `hp` and `hq` select versions of conditional
  expectations; and `hc` supplies continuous versions so equalities on a
  countable dense set extend to all dates. The derived Q wealth martingale
  additionally uses adaptedness and integrability of the value and
  cumulative payments, pathwise interval integrability of the unlevered
  discounted payout, integrability of each interval payout, conditional
  Fubini, and continuous conditional-mean versions.

The proof uses the unlevered gains EMM for `Q ≪ P` and to derive the
unlevered Q-side reinvested-wealth martingale. The unlevered
cumulative-payment identity `hA_U` is used to derive the interval
increment from pathwise flow integrability.

From these premises, the proportionality `L = multiple d b T t * V t` and
the corresponding P-side WACC formula are conclusions, not hypotheses.
The theorem is pointwise at the fixed valuation date `t`; it does not
establish a process-level proportionality.

**Gains-to-liquidation bridge.** The legacy
`finite_liquidation_from_gains` assumes an EMM for the levered firm's
date-zero discounted gains. The new
`finite_liquidation_from_gains_nnreal` assumes the same Q is an EMM for
both firms' date-zero discounted gains. It identifies levered
cumulative payments with the discounted operating flow plus tax saving,
and assumes a common pre-distribution terminal value. It applies
`tcf_from_gains`, converts to valuation-date discounting, derives
`hcut`, and invokes `liquidation_from_cutoff_nnreal`. The two
P-side reinvested-wealth martingale and the conditional-integration and
continuous-version hypotheses remain inputs; the unlevered Q-side
reinvested-wealth martingale is derived from its gains EMM under the
regularity conditions above. The conclusion is at one fixed date,
Q-almost surely.

**Verification status.** CI run `51769432425` compiled and axiom-checked
all eight research files, including the new Brownian bridge. The new
declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
The theorem retains explicit
conditional-integrability, measurability, continuous-version and
true-martingale hypotheses. A simultaneous process identity requires an
additional common-version argument. Positivity for signed payout rates is
not established by the existing nonnegative-yield theorem.

### 8.6. Capital costs and valuation methods

**Lean results.** `tcf_gap` is algebraic for nonzero price.
`finite_adjustment` assumes continuous d and b, nonnegative d,
nonzero unlevered value and the scalar drift relation
mu^L = mu^U + F'/F. It substitutes the multiple ODE and obtains

```math
k^{TCF}=k^U,\qquad k^{WACC}=k^U-b.
```

The stochastic interpretation of the drift relation follows formally
from the product rule for V^L = F V^U with deterministic differentiable F,
but that process-level proof is not part of this scalar theorem.

**TCF valuation.** `tcf_valuation` integrates the assumed
derivative of the P-discounted expected price with zero terminal value.
A separate terminal payment must instead be retained using a cutoff
identity. A full P-side gains-to-valuation theorem for the levered firm,
including liquidation, remains open. Deterministic local expected
returns alone do not ensure true discounted-gains martingales.

**APV and literature route.** [ContinuousMilesEzzell.lean](ContinuousMilesEzzell.lean):
`continuousTaxShield_integral` substitutes an assumed
exponential conditional mean; `continuousTaxShield_value` and
`continuousMilesEzzell_perpetual` rearrange assumed APV and
shield identities. `continuousMilesEzzell_totalReturn` and
`tcf_adjustment` prove cancellation of the drift and payout
yield differences given the shield-share derivative. They do not derive
that derivative or the APV identity from the market. The finite multiple
provides a separate route to the adjustment without assuming a
deterministic levered payout yield at the outset.

**Open.** Establish APV by pricing the incremental tax savings under
the common Q, with consistent terminal payments. Derive equity cash
flows including net debt issuance and interest, equity value V^L-D,
and the corresponding FTE cost and valuation under suitable
nondegeneracy and martingale conditions. A full APV/FTE/TCF/WACC
equivalence theorem is not present in these modules.

### 8.7. Outlook: infinite lifetime and the discrete comparison

**Lean results.** [TCFUniqueness.lean](TCFUniqueness.lean):
`solution_gap`, `solution_shift`, `adjusted_unique` use the
integrating-factor cutoff to characterize homogeneous differences and
uniqueness under adjusted transversality. `tcf_perpetual`
proves convergence of the adjusted integrals under that condition.
The example uses q(s)=exp(-2s), b=1 and y(s)=q(s)+c exp(-s).
Its declarations prove the ODE, positivity for c >= 0, ordinary and
adjusted limits, financing identity, constant gains, total-payment
valuation, an EMM and simple-strategy no-arbitrage for each separate
market, and nonuniqueness under ordinary transversality. This is not a
claim of two prices for the same traded asset in a single market.
`annualize` and `tcf_limit` in ContinuousTCF establish only
the scalar short-period comparison, not stochastic convergence.

**Open/out of scope.** General infinite-horizon existence, minimality
and economic selection of the adjusted boundary condition are reserved
for later work. See [perpetual research notes](PERPETUAL_RESEARCH_NOTES.md).
No discrete-to-continuous limit proof is required for the finite model.

### 8.8. Dependency order for completion

1. Specify the common continuous market and liquidation convention; take
   the deterministic payout yield as a model assumption and define
   k^U=μ^U+d from the ex-payment price drift.
2. Constant-coefficient Brownian instance in ConstantCoefficientP.lean:
   `gbmValue` is now indexed only by `ℝ≥0`; the P-side martingale reuses
   `discountedGBM_isMartingale`, and the drift statement reuses
   `ito_formula_gbm`.
3. For time-varying coefficients, test whether the existing Itô product
   rule plus `itoProcess_isMartingale` and a proved L² bound give the
   required P-side wealth martingale. If not, propose the smallest generic
   stochastic-analysis interface before implementing it.
4. The constant-coefficient Q-side result
   `gbmValue_reinvested_martingale_Q_nonneg` constructs a finite-horizon
   Girsanov EMM on the same filtered space and value process. It is not a
   levered-firm EMM construction.
5. The nonnegative-time gains-to-liquidation interface assumes a common
   EMM for both firms' discounted gains. Its P-side wealth martingale
   remains a separate premise; its Q-side unlevered wealth martingale is
   derived from gains using the stopped equivalence. Discharge the
   remaining conditional-integration, measurability, integrability and
   continuous-version conditions in a specified market.
6. Lift the scalar drift and cost adjustment to the stochastic model and
   establish P-side TCF valuation including liquidation.

APV and FTE are explicitly out of scope for this next phase. Recheck the
eight modules and axiom reports when the model or proofs change.

The principal gap is therefore not the integrating-factor calculation.
It is the assembly of existing conditional and scalar results into a
single economically specified stochastic model. The inventory does not
assert that the missing connections have already been formalized.

## References

- Löffler, A. (2004). [Zwei Anmerkungen zu WACC](https://www.wiwiss.fu-berlin.de/fachbereich/bwl/pruefungs-steuerlehre/loeffler/forschung/Loeffler_2004_-_ZfB_-_WACC.pdf). *Zeitschrift für Betriebswirtschaft* 74, 933–942 (in German), Section C, Theorem 2, equations (11), (12) and (14).
- Miles, J. A. and J. R. Ezzell (1980). The Weighted Average Cost of Capital, Perfect Capital Markets, and Project Life: A Clarification. *Journal of Financial and Quantitative Analysis* 15, 719–730.
