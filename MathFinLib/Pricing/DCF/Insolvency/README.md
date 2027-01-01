# Insolvency triggers in discrete-time DCF

[DCF valuation](../README.md) · [Legal background](#four-legal-approaches-to-corporate-insolvency) · [Definitions](../Insolvency.lean) · [Debt coverage](../DebtCoverage.lean) · [Worked example](../../../../MathFinLibExamples/Applications/InsolvencyExample.lean)

In the classical DCF model considered here, we usually assume that lenders
receive interest and principal in full when due. In practice, a firm may have
to ask its lenders to defer an interest payment. Lenders may even lose the
entire principal. To examine such cases, we distinguish three concepts.

Whether we regard a firm as *insolvent* depends on the criterion we use.
We call such a criterion an *insolvency trigger*. We may, for instance,
ask whether the firm is illiquid or whether it is over-indebted.

A *payment default* occurs when the firm fails to pay an amount due
under the loan agreement. A shortfall under the proposed
refinancing policy need not result in a payment default. The firm may, for
instance, obtain additional credit.

*Bankruptcy* refers here to formal legal proceedings. Whether proceedings
can be opened depends on the applicable law. A payment default need not
precede them. To illustrate how the grounds for opening proceedings differ,
we compare [Germany, the United States, Japan and France](#four-legal-approaches-to-corporate-insolvency)
below.

We examine which insolvency triggers we can define in the DCF model and
how they are related. The definitions require no assumptions about what lenders
ultimately receive or whether proceedings begin.

We can take a *structural* approach precisely because the DCF model already
specifies the firm's cash flows, its value and its debt obligations. Given
a financing policy, we can use these quantities to determine at each date
and in each state whether the firm is illiquid or over-indebted. We therefore
need no separate *reduced-form* model for the occurrence of these triggers.
For the distinction between the two approaches, see
[Jarrow and Protter (2004)](#scope-and-references).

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

Can a firm be illiquid without being over-indebted? In the
[worked example](../../../../MathFinLibExamples/Applications/InsolvencyExample.lean#L31),
a firm initially worth 100 borrows 50 for one period at 10%. When 55 falls
due, the cash flow is 14 and the remaining business is worth 70. To maintain
a debt ratio of 50%, the firm plans to borrow 35.

The firm is short of 6 since $14+35<55$. Yet $70+14\geq55$ and $70\geq35$.
Neither test of over-indebtedness is met. Borrowing 41 would close the gap
and leave positive equity, but would exceed the target debt ratio. We need
not assume that lenders would agree to advance 41.

## What does the contractual rate tell us?

**Application of the fundamental theorem of asset pricing (FTAP) to the lenders' claim.**
At date $t$ lenders advance $D_t>0$ for one period at par. We denote by
$R_{t+1}$ the amount they actually receive at maturity. The claim then
expires, so its ex-payment value at $t+1$ is zero.

In an arbitrage-free market that includes this traded claim, the
[FTAP](../../FTAP/DalangMortonWillinger.lean#L142) gives an equivalent
martingale measure $Q$ for discounted gains over the loan period.
With a positive risk-free gross rate and integrable receipts under $Q$,
the [one-period pricing equation](../DiscountedGains.lean#L91) for the
lenders' claim is

$$
(1+r_{f,t})D_t=E_t^Q[R_{t+1}].
$$

Now suppose lenders receive the contractual payment in full almost surely.
Both $D_t$ and $c_t$ are known at $t$, although $c_t$ may differ across
states at that date. Hence

$$
E_t^Q[R_{t+1}]=E_t^Q[(1+c_t)D_t]=(1+c_t)D_t.
$$

Dividing by $D_t>0$ gives $c_t=r_{f,t}$ almost surely under $Q$ and,
by equivalence, under $P$. A zero balance places no restriction on the rate.

The Lean [coupon lemma](../Insolvency.lean#L73) takes the first equation
as its hypothesis `hpar` and full payment as `hfull`. It uses the same
[conditional expectation argument](../FirmIncomeTax.lean#L104) as
[the debt interest theorem](../TaxShield.lean#L87), which derives the
pricing equation from the martingale property of discounted gains.
The trigger results below require no model of actual receipts.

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
discard the remaining balance. Suppose, for instance, that the firm in the
[example](../../../../MathFinLibExamples/Applications/InsolvencyExample.lean#L43)
starts with the proposed debt of 35. If the present value of cash flows
through $T$ falls short of 35, avoiding a shortfall at every date from
$t+1$ to $T$ requires strictly positive discounted conditional debt at $T$.

- **[Liquidation](../DebtCoverage.lean#L148).** Include liquidation proceeds
  in the final cash flow and assume $D_T=0$ almost surely. Under finite DCF
  valuation the right-hand side equals $V_t$.
- **[Perpetual firm](../DebtCoverage.lean#L164).** Assume that the discounted
  conditional cash-flow sums converge to $V_t$ and that
  $E_t^Q[D_T]/B(t,T)$ tends to zero, both almost surely under $Q$.
  If shortfalls are avoided at every later date, taking limits gives $D_t\leq V_t$.

In either case, suppose instead that $V_t<D_t$ almost surely on $A$.
The preceding argument gives a contradiction. Hence **some strictly later
date** $s$ has a positive conditional probability of illiquidity given $A$.
At a finite horizon that date is no later than liquidation.

For [ex ante over-indebtedness](../DebtCoverage.lean#L187) the shortfall
may already occur at $t$. If its conditional probability at $t$ given $A$ is zero,
then $CF_t+D_t$ covers the amount due while $CF_t+V_t$ falls short of it.
Thus $V_t<D_t$ almost surely on $A$, and the preceding result applies.

Lean expresses the conclusion as positive $P$-measure of the intersection
of $A$ with the [shortfall event](../DebtCoverage.lean#L55). With
[measurability at maturity](../DebtCoverage.lean#L82), dividing by $P(A)$
gives the conditional probability. The date may depend on $A$. The result
does not imply a shortfall on every path, a loss to lenders or the opening
of insolvency proceedings.

## Four legal approaches to corporate insolvency

The firm in the example lacks 6 under its proposed refinancing policy.
Does that suffice to open proceedings? The answer depends on the applicable
law and the procedure sought. We distinguish a shortfall under the policy,
what creditors actually receive and whether proceedings begin. The three
DCF triggers address only the firm's financial position under the policy.

The citations identify the provisions and editions used for this comparison.
If a link changes, the publication details or version identifiers below
allow the reader to locate the text independently of the URL.

### Germany

Under the *Insolvenzordnung* (InsO), inability to meet obligations when due
is the general ground for opening proceedings ([§ 17(1)–(2)](https://www.gesetze-im-internet.de/inso/__17.html)).
If the debtor petitions, it may also invoke impending inability to pay.
The forecast concerns existing obligations as they fall due and ordinarily
covers 24 months ([§ 18(1)–(2)](https://www.gesetze-im-internet.de/inso/__18.html)).
For a legal person, over-indebtedness is a further ground. If assets no longer
cover existing liabilities, the firm is generally over-indebted unless continuation
of the business over the next twelve months is more likely than not
([§ 19(1)–(2)](https://www.gesetze-im-internet.de/inso/__19.html)). Neither DCF balance-sheet test incorporates
that assessment.

The section links follow the consolidated InsO of 5 October 1994
(BGBl. I p. 2866, [official text and consolidation notice](https://www.gesetze-im-internet.de/inso/InsO.pdf)).
For the two horizons see SanInsFoG of 22 December 2020, BGBl. I p. 3256,
Art. 5 nos. 10–11 ([Bundesrat, Drucksache 762/20, p. 49](https://dserver.bundestag.de/brd/2020/0762-20.pdf#page=51)).

### United States

For an ordinary business corporation, [11 U.S.C. § 101(32)(A)](https://uscode.house.gov/us/usc/119-162not155/t11/s101/)
compares debts with property at fair valuation, subject to statutory exclusions.
An eligible debtor may file a voluntary petition under Chapter 7 or 11
without proving balance-sheet insolvency ([§ 301(a)](https://uscode.house.gov/us/usc/119-162not155/t11/s301/)).
In a contested involuntary case, one ground for an order for relief is
a general failure to pay debts as they fall due. The test excludes debts
subject to a bona fide dispute over liability or amount
([§ 303(h)(1)](https://uscode.house.gov/us/usc/119-162not155/t11/s303/)). A shortfall of 6 under a proposed policy
alone tells us little about the debtor's actual payment record.

The section links use the Office of the Law Revision Counsel release
`119-162not155` (17 December 2026). The [current text of § 101](https://uscode.house.gov/us/usc/t11/s101/)
provides a second route to the definition. For historical comparison, GovInfo
also preserves the 2024 edition of Title 11, package `USCODE-2024-title11`,
[§ 101](https://www.govinfo.gov/content/pkg/USCODE-2024-title11/pdf/USCODE-2024-title11-chap1-sec101.pdf),
[§ 301](https://www.govinfo.gov/content/pkg/USCODE-2024-title11/pdf/USCODE-2024-title11-chap3-subchapI-sec301.pdf) and
[§ 303](https://www.govinfo.gov/content/pkg/USCODE-2024-title11/pdf/USCODE-2024-title11-chap3-subchapI-sec303.pdf).

### Japan

Under the [Bankruptcy Act](https://laws.e-gov.go.jp/law/416AC0000000075?occasion_date=20261203) (破産法, Act No. 75 of 2004),
Art. 2(11) requires a general and continuing inability to pay debts as they
fall due. Art. 15(1) allows proceedings to begin on petition on that ground.
For a corporation, Art. 16(1) also permits proceedings when its property
cannot cover its debts. Art. 16(2) excludes existing general partnership
companies and limited partnership companies from this additional ground.

The e-Gov link selects 3 December 2026. The [revision effective 21 May 2026](https://laws.e-gov.go.jp/law/416AC0000000075/20260521_505AC0000000053)
has the identifier `416AC0000000075_20260521_505AC0000000053`.
An earlier English translation provides a reading aid for
[Art. 2](https://www.japaneselawtranslation.go.jp/ja/laws/download/4303/09/h16Aa000750306en8.0_h24A16.pdf#page=3) and
[Arts. 15–16](https://www.japaneselawtranslation.go.jp/ja/laws/download/4303/09/h16Aa000750306en8.0_h24A16.pdf#page=10).

### France

Under the *Code de commerce*, an eligible debtor is in *cessation des paiements*
when it cannot meet liabilities currently due with available assets.
The debtor may show that credit facilities or extensions granted by creditors
enable it to pay. This test applies to *redressement judiciaire*
([Art. L631-1](https://www.legifrance.gouv.fr/codes/article_lc/LEGIARTI000045178110/)).
For *liquidation judiciaire*, recovery must also be manifestly impossible
([Art. L640-1](https://www.legifrance.gouv.fr/codes/article_lc/LEGIARTI000006238437/2026-10-19)).
Before *cessation des paiements*, a debtor facing difficulties it cannot
overcome may apply for *sauvegarde* ([Art. L620-1](https://www.legifrance.gouv.fr/codes/article_lc/LEGIARTI000044052563/2026-03-20)).

Légifrance identifies the versions by article and effective date.

- L631-1, 15 May 2022, `LEGIARTI000045178110`.
- L640-1, 1 January 2006, `LEGIARTI000006238437`.
- L620-1, 1 October 2021, `LEGIARTI000044052563`.

## Scope and references

For a different use of firm value in
structural credit risk, see the [Merton model](../../../Models/Credit/KMVMertonStructural.lean).
No hazard rate or Merton dynamics enter the proofs.

- Lutz Kruschwitz and Andreas Löffler (2027), [*Stochastic Discounted Cash Flow*](https://link.springer.com/book/9783032391643), 2nd ed., Springer, Chapter 2.
- Robert A. Jarrow and Philip Protter (2004), “Structural Versus Reduced Form Models: A New Information Based Perspective,” [*Journal of Investment Management* 2(2)](https://joim.com/issue/2004q2/), 1–10.
- [Issue #1509](https://github.com/formal-applied-math/mathfinlib/issues/1509) gives the mathematical outline, the legal background and the separate example with asset sales.
