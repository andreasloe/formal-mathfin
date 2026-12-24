# Perpetual DCF — retained research notes

These notes preserve two algebraic research arguments from the historical perpetual DCF branch. They are not claims of complete Lean formalization. They are retained for reference, not as prerequisites for the continuous-time development or a separate paper.

Source: [historical research checkpoint](https://github.com/andreasloe/formal-mathfin/blob/feat/dcf-perpetual/research/dcf/README.md). The original text of the two sections follows. Notation: C denotes unlevered after-tax cash flow; b_t = 1 + r_t - tau*r_t*l_t is the adjusted gross factor; R = 1+r. See the [upstream DCF guide](https://github.com/formal-applied-math/mathfinlib/blob/main/MathFinLib/Pricing/DCF/README.md) for the integrated theory.

## 3. Optional convergence argument (not the uniqueness criterion)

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
to the end of life, zero terminal market value and zero terminal debt.
The finite-horizon adjusted valuation formula yields the partial
sums; their limit is exactly U. This is a limit of finite end-of-life
models, whose debt paths generally differ with the end-of-life horizon,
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

