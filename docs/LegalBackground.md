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

The Insolvenzordnung (InsO) asks three different questions.

* [§ 17](https://www.gesetze-im-internet.de/inso/__17.html). Can the debtor
  meet obligations already due? Inability to do so is the general ground for
  opening proceedings. A shortfall under the planned financing policy may
  still be covered by other means, as in the example above.
* [§ 18(1)–(2)](https://www.gesetze-im-internet.de/inso/__18.html). If the
  debtor petitions, impending inability to pay is also a ground. The forecast
  asks whether the debtor will probably be unable to meet existing obligations
  as they mature. It ordinarily covers **24 months**.
* [§ 19(1)–(2)](https://www.gesetze-im-internet.de/inso/__19.html). For a legal
  person, over-indebtedness is a further ground. If assets do not cover the
  relevant liabilities, the assessment turns on whether the business is more
  likely than not to continue for the next **12 months**. If it is, the
  shortfall does not establish over-indebtedness under this provision.

The model asks both valuation questions at the same payment date. Neither
comparison incorporates a statutory forecast.

### United States

For an ordinary business corporation, [11 U.S.C. § 101(32)](https://uscode.house.gov/us/usc/119-162not155/t11/s101/),
subparagraph (A), defines insolvency by comparing debts with property at fair
valuation, subject to statutory exclusions. Balance-sheet insolvency is not
a general prerequisite for bankruptcy proceedings.

Under [11 U.S.C. § 301](https://uscode.house.gov/us/usc/119-162not155/t11/s301/),
an eligible business debtor commences a voluntary Chapter 7 or Chapter 11
case by filing a petition. No proof of insolvency is required to commence
that case.

For an involuntary petition contested in time, [11 U.S.C. § 303(h)(1)](https://uscode.house.gov/us/usc/119-162not155/t11/s303/)
provides one ground for an order for relief after trial. The debtor must
generally be failing to pay debts as they fall due, disregarding debts subject
to a bona fide dispute over liability or amount. This inquiry concerns actual
payments. In the example, the firm meets the model's illiquidity test and
nevertheless pays in full.

### Japan

Under Japan's [Bankruptcy Act](https://laws.e-gov.go.jp/law/416AC0000000075?occasion_date=20261203),
Art. 2(11), inability to pay requires a general and continuing lack of capacity
to meet debts as they mature. Article 15(1) makes this a ground for commencing
proceedings on petition. A single funding gap cannot by itself establish
the persistence required by Art. 2(11).

For corporations, Art. 16(1) adds an alternative ground when the debtor's
property cannot cover its debts in full. Article 16(2) excludes existing
general partnerships (合名会社) and limited partnerships (合資会社) from
this additional ground. The inability-to-pay ground under Art. 15 remains
available for these entities.

### France

For an eligible business debtor, [Code de commerce, Art. L631-1](https://www.legifrance.gouv.fr/codes/article_lc/LEGIARTI000045178110/2026-09-29)
makes *cessation des paiements* the financial condition for opening
*redressement judiciaire*. The test is whether available assets fall short of
liabilities due. A debtor that shows it can cover those liabilities with
available credit reserves or extensions granted by creditors does not meet
this test. The model counts planned borrowing directly. The plan
alone does not establish access to credit.

Under [Art. L640-1](https://www.legifrance.gouv.fr/codes/article_lc/LEGIARTI000006238437/2026-10-19),
opening *liquidation judiciaire* also requires *cessation des paiements*,
and recovery must be manifestly impossible. A deficit of assets relative
to total liabilities is therefore no independent general ground for opening
corporate insolvency proceedings under these provisions.

[Article L620-1](https://www.legifrance.gouv.fr/codes/article_lc/LEGIARTI000044052563/2026-03-20)
allows an eligible debtor to request *sauvegarde* before *cessation des paiements*
if it can show that it faces difficulties it cannot overcome.
This preventive procedure defines neither imminent insolvency nor
balance-sheet insolvency.

## Source record

Reviewed on 30 December 2026. This is the review date. The versions used
below have their own dates. Later amendments may affect the legal comparison
without changing the mathematical implications of the three predicates.

### Current consolidation and legislative history

**Germany.** The section links above follow the current consolidated InsO
of 5 October 1994 (BGBl. I p. 2866). At review, the
[consolidation notice](https://www.gesetze-im-internet.de/inso/BJNR286600994.html)
recorded Art. 6 of the Act of 15 July 2024 (BGBl. 2024 I no. 236) and
took account of Art. 33 of the Act of 8 December 2025 (BGBl. 2025 I no. 319).
Article 5 of the SanInsFoG of 22 December 2020 (BGBl. I p. 3256)
introduced the ordinary forecast period in § 18(2), sentence 2 (item 10)
and the continuation period in § 19(2), sentence 1 (item 11).
See the [adopted text, Bundesrat printed paper 762/20, Art. 5, items 10–11](https://dserver.bundestag.de/brd/2020/0762-20.pdf#page=51).

### Fixed releases and dated statutory texts

**United States.** All three section links above point to Title 11 at release
point `119-162not155`. The [Office of the Law Revision Counsel](https://uscode.house.gov/download.html)
listed coverage through Public Law 119-162 except Public Law 119-155.
Its download page rolls forward. The fixed section headers give **17 December
2026** for that release point. GovInfo records **10 December 2026** as the
approval date of [Public Law 119-162](https://www.govinfo.gov/content/pkg/PLAW-119publ162/html/PLAW-119publ162.htm).

For historical comparison only, GovInfo preserves the **2024 edition** of
[§ 101](https://www.govinfo.gov/content/pkg/USCODE-2024-title11/html/USCODE-2024-title11-chap1-sec101.htm),
[§ 301](https://www.govinfo.gov/content/pkg/USCODE-2024-title11/html/USCODE-2024-title11-chap3-subchapI-sec301.htm)
and [§ 303](https://www.govinfo.gov/content/pkg/USCODE-2024-title11/html/USCODE-2024-title11-chap3-subchapI-sec303.htm).

**Japan.** 破産法, Act No. 75 of 2004, Arts. 2(11), 15 and 16.
The e-Gov link above selects 3 December 2026. The corresponding
[revision effective 21 May 2026](https://laws.e-gov.go.jp/law/416AC0000000075/20260521_505AC0000000053)
has Law Revision ID `416AC0000000075_20260521_505AC0000000053`.

**France.** The Légifrance links select dated views of the *Code de commerce*.
The dates below mark the start of each article version.

| Article | Légifrance version | Effective from |
| --- | --- | --- |
| L631-1 | `LEGIARTI000045178110` | 15 May 2022 (Loi n° 2022-172, Art. 5) |
| L620-1 | `LEGIARTI000044052563` | 1 October 2021 (Ordonnance n° 2021-1193, Art. 11) |
| L640-1 | `LEGIARTI000006238437` | 1 January 2006 |
