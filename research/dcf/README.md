# Infinite-horizon DCF — research checkpoint

## Status (2026-12-17)

This branch is based on upstream MathFin release v2.2.0. It is a research
checkpoint, not an upstream pull request. The files are deliberately not
imported by the production library yet.

- `PerpetualAdjustmentProof.lean`: the standalone draft passed Andreas
  Löffler's local `lake env lean` check with no diagnostics, after three
  corrections (the direction of the limit inequality and two unnecessary
  tactic sequences). Repository-wide build, lint and ledger were not run
  against this branch.
- `MilesEzzellResidual.lean`: new standalone Lean draft for the one-period
  residual identity; not yet compiler-checked.
- The following mathematical results and example are algebraic research
  notes, not claims of Lean verification.

Terminology: use **price-dividend ratio**, including for the deterministic
partial sums and their limits (the existing library helper is called
`cashFlowValueMultiplier`).

## Modeling convention: nonnegative unlevered cash flows

For the economic model of martingale-like unlevered cash flows we propose
the explicit additional assumption

    C_t >= 0 almost surely, for every t.

Assumption 2.1 of the book states conditional growth, not nonnegativity:
even the deterministic process C_t=-1 has martingale-like growth with g=0.
Nonnegativity is a separate economic assumption, not a mathematical
consequence of the growth identity. It concerns unlevered after-tax cash
flows; do not extend it silently to levered or equity cash flows, or the
tax base. The general growth definition and Gordon–Shapiro theorem are
unchanged; the latter needs convergence of the series and the appropriate
transversality, not nonnegative cash flows.

## Primary formulation: uniqueness, not an order on firm values

For a fixed cash-flow process and fixed pricing measure, the one-period
pricing recursion may have several solutions. The existing theorem
`infinite_valuation_iff_conditional_transversality` in
`MathFin/Pricing/DCF/Transversality.lean` proves that a solution is
transversal if and only if it equals the limit of the discounted cash-flow
partial sums. Thus any two transversal solutions coincide at each date
almost surely. If a transversal reference solution exists, another
solution agrees with it if and only if the other solution is transversal.
Existence is separate. Neither result requires cash-flow nonnegativity.
This is the explicit form of Problem 1.8(c) (p. 46) of the revised book.

`DCFValueUniqueness.lean` is a new, as yet compiler-unchecked draft deriving
these claims directly from that existing theorem, including the specialization
to the Miles–Ezzell adjusted recursion. It leaves the general theorem intact.

The FTAP itself is unchanged by taxes: with a specified actual after-tax
cash-flow stream, the risk-neutral valuation is unique under ordinary
transversality. When the financing policy specifies D_t=l_t V^l_t instead
of a debt path D_t, the interest tax shields and hence the actual levered
cash flows are endogenous. Fixing C^u and l therefore need not fix C^l
before solving the equations. Different solutions of that self-consistent
recursion satisfying ordinary transversality can correspond to different
actual cash-flow streams; they are not different fundamental prices of
a single fixed stream. Adjusted transversality selects a unique solution
if one exists. Almost-sure pointwise ordering of random variables is
available but is not needed for this uniqueness proof; the minimality
argument below is only a supplementary mathematical observation.

## 1. The proof and the distinction between the two transversality conditions

Write C_t for the unlevered after-tax cash flow and let
R_t = 1+r_t, K_t = 1+k_t^u and b_t = R_t - tau*r_t*l_t.
The market-value financing recursion is

    b_t V^l_t = E^Q_t[C_(t+1) + V^l_(t+1)].

When b_t > 0, finite iteration gives

    V^l_t = sum_(s=t+1)^T E^Q_t[C_s] / prod_(j=t)^(s-1) b_j
            + E^Q_t[V^l_T] / prod_(j=t)^(T-1) b_j.

Liquidation makes the last term zero in the finite-horizon theorem. In
the perpetual case, ordinary risk-neutral transversality with denominator
prod R_j does not imply the corresponding limit with denominator prod b_j.

The first standalone proof requires the latter limit for the forward
Miles–Ezzell adjustment. It also distinguishes subjective transversality
under P from ordinary transversality under Q. Equivalence of the measures
alone provides no general transfer of transversality between them.

## 2. Exact residual correction

Assume the conditional cash-flow change of measure (Theorem 2.3, with
its required hypotheses):

    E^Q_t[C_(t+1)] = (R_t/K_t) E^P_t[C_(t+1)].

If the price-dividend ratio A_(t+1) of the adjusted cash-flow series
exists and is deterministic, write

    V^l_(t+1) = A_(t+1) C_(t+1) + H_(t+1).

The one-period identity actually holds for any deterministic A_(t+1)
with such an integrable decomposition. Substitute the decomposition
in the pricing recursion and use linearity of the two conditional
expectations. With V^l_t nonzero and R_t,K_t nonzero, this yields

    1+WACC_t = K_t b_t/R_t
      + (E^P_t[H_(t+1)] - (K_t/R_t) E^Q_t[H_(t+1)]) / V^l_t.

Consequently, the adjustment holds if and only if

    E^P_t[H_(t+1)] / K_t = E^Q_t[H_(t+1)] / R_t.

This is strictly weaker than requiring the residual to vanish.
For example, when P=Q and K_t=R_t, it holds for every integrable residual.
The one-period identity does not require the convergence of an infinite
series; the interpretation of H as a continuation residual does.

## 3. Existence of the price-dividend ratio and minimality

Assume positive adjusted gross factors, nonnegative cash flows and
nonnegative levered firm values. Then the finite adjusted present values
are nondecreasing and bounded above by V^l_t, by the finite iteration.
Their limit U_t therefore exists and is finite almost surely.
If C_t is positive on a set of positive probability, deterministic
conditional growth gives a finite deterministic price-dividend ratio
at that date: the deterministic partial ratios cannot diverge while
their product with C_t is bounded almost surely.

Under conditional monotone convergence, U satisfies the same adjusted
pricing recursion. Every nonnegative solution of that recursion dominates
U, since it dominates every partial sum. Hence U is the minimal
nonnegative solution. H=V^l-U is nonnegative and satisfies
b_t H_t = E^Q_t[H_(t+1)]. With integrable values and cash flows, the
extra adjusted transversality condition selects precisely this minimal
solution (H=0). Equivalently, one could explicitly select the minimal
nonnegative self-consistent solution, but that is an additional
economic/modeling condition, not a consequence of ordinary
risk-neutral transversality.

The same selection can be expressed without referring to a terminal
limit of the infinite firm's market value: value a sequence of firms
with the same operating cash flows and prescribed leverage ratios up
to liquidation, zero terminal market value and zero terminal debt.
The finite-horizon adjusted valuation formula yields the partial
sums; their limit is exactly U. This is a limit of finite-liquidation
models, whose debt paths generally differ with the liquidation horizon,
not a proof that every infinite-horizon fixed point coincides with U.

This is a route to avoid a separate convergence assumption under the
stated nonnegativity and nonzero-cash-flow conditions. It is not yet a
formalized result.

## 4. Two-state example: failure of the usual adjustment

Let r=1/5, tau=1/2, l=1/2, b=23/20, C_0=1.
There are two states, revealed at date 1; the filtration is constant
thereafter. P=(1/2,1/2), Q=(3/4,1/4).
Let C_t=(4/5,6/5) for every t>=1, so that E^P_t[C_(t+1)]=C_t
at every date. All cash flows are strictly positive. 
For the unlevered firm,

    V^u_0 = 9/2, V^u_t = 5 C_t for t>=1.
    K_0 = 4/3, K_t = 6/5 for t>=1.

The Q pricing recursion follows directly from E^Q_0[C_1]=9/10;
the subjective one follows from E^P_0[C_1]=1.
Both measures are equivalent. The unlevered subjective continuation
vanishes.

For the levered firm choose

    V^l_0 = 7,
    V^l_t = (20/3) C_t + b^t for t>=1,
    D_t = V^l_t/2 for all t.

Then C^l_(t+1) = C_(t+1) + tau*r*D_t.
One can choose pre-tax cash flows equal to C_t, unlevered tax base zero,
and levered tax base equal to -r D_t at the next date, consistently
with the constant tariff, including negative tax bases.
The adjusted Q pricing recursion at t=0 is

    b V^l_0 = (23/3)*(9/10) + 23/20 = 161/20.

At subsequent dates it holds statewise. Thus ordinary Q pricing also
holds for the actual levered after-tax cash flows.

The ordinary discounted continuation of V^u, V^l and D tends to zero
at every valuation date: their growth is bounded by a constant times
b^T and b<R=6/5. Debt is one-period and default-free: at t+1 the
old balance D_t is repaid with interest rD_t, regardless of the new
balance D_(t+1). The latter is a new issue at its market value, not
an uncertainty in the repayment of the old bond. Equity is V^l-D>0.
All variables are integrable. The Q present values of the specified
cash flows equal the stated market values by recursion and ordinary
transversality. At date 0 the unlevered claim and the riskless bond
span the two states; thereafter there is no further uncertainty.

However,

    1+WACC_0 = ((23/3)*1 + 23/20)/7 = 529/420,
    K_0 b/R = (4/3)*(23/24) = 23/18.

Hence actual WACC_0 = 109/420 (25.9524%) and Miles–Ezzell would give
5/18 (27.7778%). All subsequent WACC equal 3/20. Thus even both
sets of capital costs are deterministic. Subjective WACC transversality
is violated, as expected: from t=1 onward its discount factor is b.
The adjusted continuation is
not zero: the residual is H_t=b^t (including H_0=1), and at date 0
E^P[H_1]=E^Q[H_1]=b, but K_0 != R.

The example does not invalidate finite-horizon Miles–Ezzell, nor does
it establish a conventional asset-price bubble under ordinary Q
discounting. Different self-consistent value solutions under a
market-value debt ratio imply different actual debt amounts and
therefore different tax shields. For a separately fixed debt path the
ordinary Q valuation does not suffer from this indeterminacy.

## 5. Next steps

1. Check the residual Lean draft locally, then connect it to the already
   proved perpetual change-of-measure result and adjusted tax recursion.
2. Formalize the minimality and convergence argument under positive
   cash flows and factors; investigate what additional economic
   restrictions select the minimal solution.
3. Only after discussion, formalize the example using existing MathFin
   objects and integrate the stable results into the library, with
   project-wide verification. No upstream PR without Andreas's review
   and approval of its text.
