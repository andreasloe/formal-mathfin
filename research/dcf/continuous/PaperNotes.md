> Historical research notes. For the current conventions and verification status see the [DCF overview](README.md).

# Continuous-time Miles–Ezzell — research checkpoint

Source: Andreas Löffler, “Zwei Anmerkungen zu WACC”, ZfB 74 (2004),
933–942, Section C.

For deterministic risk-free rate r, payout rate δ and market-value leverage
ratio l, assume the risk-neutral levered ex-dividend value dynamics

    dVL = (r-δ) VL dt + σ VL dW^Q.

The discounted gains process, not the discounted ex-dividend value alone,
is a martingale. The Girsanov density is dQ/dP and its stochastic
exponential must be a true martingale. Where the expression divides by σ,
the market price of risk must be defined. Appropriate moment conditions
and joint measurability are needed for conditional Fubini.

Given the conditional mean

    E^Q_t[VL_s] = VL_t exp(∫_t^s (r_u-δ_u) du),

conditional Fubini gives

    TS_t = VL_t L_t,
    L_t = ∫_t^T τ r_s l_s exp(-∫_t^s δ_u du) ds.

APV gives VU_t = (1-L_t) VL_t. For differentiable L and 1-L>0,
the product rule gives σU=σL and the unlevered ex-dividend drift

    μU = kL - δ - L'/(1-L).

If one writes μU = rU-δ with the same levered δ, this yields
the paper's relation kL=rU+L'/(1-L). In a DCF model with identical
operating cash flows before the interest tax shield, actual unlevered
payout yield is (δ-τrl)/(1-L), not δ in general. Since
L'=δ L-τrl, the unlevered total return is then kU=kL. The instantaneous
WACC, defined with unlevered payout and levered value, is kL-τrl.
Confirm the intended rate notation before integrating the result.

For constant τ,r,l,δ and δ>0, the integral at infinity equals τrl/δ
and VL=VU/(1-τrl/δ), assuming a positive denominator and the relevant
infinite-horizon pricing condition. This is the formula in the paper.

The finite integration cutoff is not automatically an end of life
with zero terminal market value: a positive regular multiplicative SDE
does not reach zero at finite T. A terminal convention needs to be specified
separately.

Lean status: the file contains the integral identity conditional on the
given conditional mean, APV algebra, and payout-yield identity. The SDE
conditional mean, conditional Fubini, differentiation of L, continuous
transversality and the infinite-horizon exponential integral still need
to be connected to the existing stochastic-analysis library and checked.
No upstream PR has been opened.
