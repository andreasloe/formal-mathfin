# Insolvency triggers in discrete-time DCF

A firm owes 55 today. Its operating cash flow is 14 and it plans to borrow 35.
It is short of 6. Yet the business is worth 70 after payment of the operating
cash flow. Even before the firm sells any assets, the business and the cash
flow together are worth 84, more than the 55 due. The figures come from the
down state in [the loan example](../MathFinLibExamples/Applications/InsolvencyExample.lean).

To decide whether the firm can pay on the proposed terms, we compare 14 + 35
with 55. To decide whether its assets cover its debt, we must first specify
when we value the firm.

## Three tests at a payment date

At date $t$, let $B_t=(1+c_{t-1})D_{t-1}$ be the amount due on the old loan.
The firm receives operating cash flow $X_t$ and plans to borrow $D_t$.
The ex-payment value $V_t$ excludes $X_t$. We apply the tests before any
remedial sale or revision of the financing plan.

| Question | Condition | Lean predicate |
| --- | --- | --- |
| Do cash flow and planned refinancing fall short of the payment due? | $X_t+D_t < B_t$ | `Illiquid` |
| Immediately before payment, do the business and current cash flow together fall short of the old obligation? | $V_t+X_t < B_t$ | `OverIndebtedExAnte` |
| Immediately after the planned payments, is the remaining business worth less than the new debt? | $V_t < D_t$ | `OverIndebtedExPost` |

In the example, only the first condition holds.
Selling assets worth 12 reduces planned borrowing by 6 because the debt
ratio is 50%. The firm can now pay in full since $14+12+29=55$. [Insolvency.lean](../MathFinLib/Pricing/DCF/Insolvency.lean)
defines the three predicates. [DebtCoverage.lean](../MathFinLib/Pricing/DCF/DebtCoverage.lean)
studies the consequences of insufficient debt coverage for later funding gaps.
[AssetSale.lean](../MathFinLib/Pricing/DCF/AssetSale.lean) treats the sale and the
associated change in borrowing.

## What the statutes distinguish

The provisions below motivate the choice of questions. None of the three
predicates determines whether a payment was missed or a court can open
proceedings. In particular, *ex ante* and *ex post* describe the timing of
the valuation in this model. They do not designate two statutory grounds.

### Germany

Under [§ 17 InsO](https://www.gesetze-im-internet.de/inso/__17.html), inability
to meet obligations when due is the general ground for opening proceedings.
When the debtor petitions, [§ 18 InsO](https://www.gesetze-im-internet.de/inso/__18.html)
also allows a forecast of inability to meet existing obligations at maturity,
ordinarily over 24 months. For a legal person, [§ 19 InsO](https://www.gesetze-im-internet.de/inso/__19.html)
adds over-indebtedness. Insufficient assets to cover the relevant liabilities
do not establish this ground if continuation of the business over the next
twelve months is more likely than not. Neither of the model's debt comparisons
includes this continuation test.

### United States

For an ordinary business corporation, [11 USC § 101(32)(A)](https://uscode.house.gov/us/usc/t11/s101/)
compares debts with property at fair valuation, subject to statutory exclusions.
An eligible debtor can commence a voluntary case by petition under
[§ 301(a)](https://uscode.house.gov/us/usc/119-162not155/t11/s301/)
without satisfying that balance-sheet test. In a contested involuntary case,
one ground for an order for relief under
[§ 303(h)(1)](https://uscode.house.gov/us/usc/119-162not155/t11/s303/)
is general nonpayment of debts as they fall due, excluding debts genuinely
disputed as to liability or amount. A gap in planned funding alone tells us
nothing conclusive about actual nonpayment.

### Japan

The [Bankruptcy Act](https://laws.e-gov.go.jp/law/416AC0000000075?occasion_date=20261203)
requires a general and continuing inability to meet debts as they mature
(Art. 2(11)). Article 15 makes this a ground for commencement on petition.
For corporations, Art. 16 also allows insufficiency of property to cover all
debts, subject to the exception in Art. 16(2) for existing general and limited
partnership companies. A single shortfall satisfies `Illiquid` at that date.
It cannot by itself establish persistence.

English reading aids on JapanLaw cover [Art. 2](https://japanlaw.org/en/bankruptcy-act/ch-1/from-art-1)
and [Arts. 15–16](https://japanlaw.org/en/bankruptcy-act/ch-2/from-art-15).
The version identifier below refers to the Japanese text.

### France

Under [Code de commerce, Art. L631-1](https://www.legifrance.gouv.fr/codes/article_lc/LEGIARTI000045178110/),
*cessation des paiements* turns on whether available assets can cover
liabilities due. The debtor can show that credit reserves or extensions
granted by creditors allow it to meet those liabilities. In the model,
planned borrowing enters the calculation directly. Its inclusion does not
establish that a lender has committed the funds. Under
[Art. L620-1](https://www.legifrance.gouv.fr/codes/article_lc/LEGIARTI000044052563/2026-03-20),
an eligible debtor facing difficulties it cannot overcome may seek
*sauvegarde* before reaching *cessation des paiements*.

## Source record

Reviewed on 30 December 2026. The dates below identify the texts used.
A later amendment may change the legal comparison. It cannot change a
theorem proved from the stated mathematical assumptions.

* **Germany.** Insolvenzordnung of 5 October 1994, BGBl. I p. 2866, §§ 17–19.
  The [consolidation notice](https://www.gesetze-im-internet.de/inso/BJNR286600994.html)
  records Art. 6 of the Act of 15 July 2024 (BGBl. 2024 I no. 236) and takes
  account of Art. 33 of the Act of 8 December 2025 (BGBl. 2025 I no. 319).
  For the two forecast horizons see Art. 5 SanInsFoG of 22 December 2020,
  BGBl. I p. 3256. The ministry's section links follow the current text.
* **United States.** Title 11, [Office of the Law Revision Counsel](https://uscode.house.gov/priorreleasepoints.html),
  release point `119-162not155` (17 December 2026, through Public Law 119-162
  except Public Law 119-155). The § 101 link follows the current text.
  For an independent historical comparison, GovInfo preserves the 2024 edition
  of [§ 101](https://www.govinfo.gov/content/pkg/USCODE-2024-title11/html/USCODE-2024-title11-chap1-sec101.htm),
  [§ 301](https://www.govinfo.gov/content/pkg/USCODE-2024-title11/html/USCODE-2024-title11-chap3-subchapI-sec301.htm)
  and [§ 303](https://www.govinfo.gov/content/pkg/USCODE-2024-title11/html/USCODE-2024-title11-chap3-subchapI-sec303.htm).
* **Japan.** 破産法, Act No. 75 of 2004, Arts. 2(11), 15 and 16.
  The e-Gov view for 3 December 2026 identifies the revision effective
  21 May 2026 as `416AC0000000075_20260521_505AC0000000053`.
* **France.** Code de commerce, Légifrance. Art. L631-1,
  `LEGIARTI000045178110`, effective 15 May 2022 (Loi n° 2022-172, Art. 5).
  Art. L620-1, `LEGIARTI000044052563`, effective 1 October 2021
  (Ordonnance n° 2021-1193, Art. 11).
