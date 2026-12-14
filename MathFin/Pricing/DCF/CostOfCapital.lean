/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFin.Init

public import Mathlib.Probability.Process.Filtration

/-!
# Conditional expected returns, debt financing and firm income tax

The value is given independently, in particular by risk-neutral asset pricing under Q.
The subjective measure P determines the conditional expected return of that value process.
The firm income tax concerns the production of cash flows, not investors' personal income.
Its signed tax base is specified separately from cash flows and financing.
A constant tariff strictly between zero and one applies to all signed bases.
If the tax bases of an unlevered and a levered firm differ only by deductible interest,
their tax liabilities differ by the rate times those interest payments.
No formula for either base is assumed.
Debt is modeled by a single given market-value process: at each positive date the preceding
balance is repaid without default at the risk-free rate, and a new balance is raised
at its market value. The payment identities themselves require no sign or integrability
assumptions on these inputs.

## Main definitions

* `costOfCapital`, `DeterministicCostOfCapital`, `ValuationInputs`
* `IsConstantTaxTariff`, `firmIncomeTax`
* `debtInterest`, `debtCashFlow`

## Main results

* `costOfCapital_measurable`, `return_iff_grossValue`, `grossValue_iff_discountedValue`,
  `onePeriodGrossValue`, `onePeriodValue`
* `firmIncomeTax_adapted`: an adapted tax base yields an adapted signed tax liability.
* `firmIncomeTax_difference`: the difference in tax liabilities equals the rate times interest.
* `debtInterest_measurable_succ`: next-date interest is known at the borrowing date.
* `debtInterest_adapted`, `debtCashFlow_adapted`: adaptedness of the financing payments.
* `debtCashFlow_add_value`: the next net payment plus the next debt value
  equals the old balance compounded at the risk-free rate.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027],
  §§1.4.2–1.4.3

## Tags

discounted cash flow, firm valuation, cost of capital, debt financing, firm income tax,
MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter

namespace MathFin.DCF

/-- A real-valued process with a state of the world and a natural-number date. -/
abbrev Process (Ω : Type*) := ℕ → Ω → ℝ

section FirmIncomeTax

open ProbabilityTheory

/-! ## Firm income tax -/

/-- The tariff is constant for every signed tax base, with a rate strictly
between zero and one. -/
def IsConstantTaxTariff (τ : ℝ → ℝ) : Prop :=
  ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ ∀ b : ℝ, τ b = τ₀

/-- The signed tax liability: positive for a payment and negative for a refund
under a constant strictly positive tariff. -/
noncomputable def firmIncomeTax {Ω : Type*} (τ : ℝ → ℝ) (B : Process Ω) : Process Ω :=
  fun t ω => τ (B t ω) * B t ω

/-- A constant tariff applied to an adapted tax base gives an adapted tax
liability, without requiring a probability measure or integrability. -/
theorem firmIncomeTax_adapted {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℕ m} {B : Process Ω} {τ : ℝ → ℝ}
    (hτ : IsConstantTaxTariff τ) (hB : Adapted F B) :
    Adapted F (firmIncomeTax τ B) := by
  obtain ⟨τ₀, _, _, hτ₀⟩ := hτ
  intro t
  have h : firmIncomeTax τ B t = fun ω => τ₀ * B t ω := by
    funext ω
    simp only [firmIncomeTax, hτ₀]
  rw [h]
  exact measurable_const.mul (hB t)

/-- Compare two firms subject to the same constant tariff. If the levered
firm's base differs from the unlevered firm's base only by deductible interest,
the unlevered tax liability minus the levered tax liability is the tax rate
times interest at every date and state. Neither base is specified by a formula
in terms of cash flows, and no sign assumption on either base is needed. -/
theorem firmIncomeTax_difference {Ω : Type*} {τ : ℝ → ℝ}
    {Bu Bl Z : Process Ω} (hτ : IsConstantTaxTariff τ)
    (hbase : ∀ t ω, Bl t ω = Bu t ω - Z t ω) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ (∀ b : ℝ, τ b = τ₀) ∧
      ∀ t ω, firmIncomeTax τ Bu t ω - firmIncomeTax τ Bl t ω = τ₀ * Z t ω := by
  obtain ⟨τ₀, hpos, hlt, hrate⟩ := hτ
  refine ⟨τ₀, hpos, hlt, hrate, ?_⟩
  intro t ω
  simp only [firmIncomeTax, hrate, hbase]
  rw [mul_sub, sub_sub_cancel]

end FirmIncomeTax

section DebtFinancing

open ProbabilityTheory

/-! ## One-period debt refinancing -/

/-- The interest due at date `t + 1` on the debt market value `D t`
raised at date `t`, with the same deterministic risk-free rate `r t` as in DCF
pricing. The zero-date payment is a placeholder since DCF payments start at date one. -/
noncomputable def debtInterest {Ω : Type*} (D : Process Ω) (r : ℕ → ℝ) : Process Ω
  | 0, _ => 0
  | t + 1, ω => r t * D t ω

/-- Net cash flow to debt holders: full repayment without default of the old
balance plus risk-free interest, less the new balance raised at the same date.
There is only one debt market-value process; the date-zero payment is a placeholder. -/
noncomputable def debtCashFlow {Ω : Type*} (D : Process Ω) (r : ℕ → ℝ) : Process Ω
  | 0, _ => 0
  | t + 1, ω => D t ω + debtInterest D r (t + 1) ω - D (t + 1) ω

/-- Interest on the current debt is already known at the borrowing date. -/
theorem debtInterest_measurable_succ {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℕ m} {D : Process Ω} {r : ℕ → ℝ} (hD : Adapted F D) (t : ℕ) :
    Measurable[F t] (debtInterest D r (t + 1)) :=
  measurable_const.mul (hD t)

/-- An adapted debt process yields adapted interest payments at the
deterministic risk-free rates. -/
theorem debtInterest_adapted {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℕ m} {D : Process Ω} {r : ℕ → ℝ} (hD : Adapted F D) :
    Adapted F (debtInterest D r) := by
  intro t
  cases t with
  | zero => exact measurable_const
  | succ t =>
    exact (debtInterest_measurable_succ (r := r) hD t).mono (F.mono (Nat.le_succ t)) le_rfl

/-- All net financing payments are adapted when the debt market-value process is adapted. -/
theorem debtCashFlow_adapted {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℕ m} {D : Process Ω} {r : ℕ → ℝ} (hD : Adapted F D) :
    Adapted F (debtCashFlow D r) := by
  have hZ : Adapted F (debtInterest D r) := debtInterest_adapted hD
  intro t
  cases t with
  | zero => exact measurable_const
  | succ t =>
    exact (((hD t).mono (F.mono (Nat.le_succ t)) le_rfl).add
      (hZ (t + 1))).sub (hD (t + 1))

/-- The debt holder's net payment plus the new debt value is the risk-free
gross payoff on the previous debt value. -/
theorem debtCashFlow_add_value {Ω : Type*} (D : Process Ω) (r : ℕ → ℝ) (t : ℕ) (ω : Ω) :
    debtCashFlow D r (t + 1) ω + D (t + 1) ω = (1 + r t) * D t ω := by
  change (D t ω + r t * D t ω - D (t + 1) ω) + D (t + 1) ω = _
  rw [sub_add_cancel, add_mul, one_mul]

end DebtFinancing

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- Definition 1.1. The next payment and ex-payment value form the investor's payoff.
The ratio represents an economic return when the total payoff is integrable and
the current value is nonzero. These conditions are supplied by `ValuationInputs`. -/
noncomputable def costOfCapital (P : Measure Ω) (F : Filtration ℕ m)
    (CF V : Process Ω) (t : ℕ) : Ω → ℝ :=
  fun ω => (P[CF (t + 1) + V (t + 1) | F t]) ω / V t ω - 1

/-- Assumption 1.2. At each preterminal date the conditional expected return
agrees almost surely with the specified deterministic rate for that date. -/
def DeterministicCostOfCapital (P : Measure Ω) (F : Filtration ℕ m)
    (CF V : Process Ω) (k : ℕ → ℝ) (T : ℕ) : Prop :=
  ∀ t < T, costOfCapital P F CF V t =ᵐ[P] fun _ => k t

/-- Economic and analytic assumptions through date `T`. Cash payments start at
date one. A terminal payoff condition, when needed, is a separate hypothesis. -/
structure ValuationInputs (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ m)
    (CF V : Process Ω) (k : ℕ → ℝ) (T : ℕ) : Prop where
  cash_integrable : ∀ i < T, Integrable (CF (i + 1)) P
  value_integrable : ∀ t ≤ T, Integrable (V t) P
  value_measurable : ∀ t ≤ T, Measurable[F t] (V t)
  value_ne_zero : ∀ t < T, ∀ᵐ ω ∂P, V t ω ≠ 0
  gross_ne_zero : ∀ t < T, 1 + k t ≠ 0
  deterministic : DeterministicCostOfCapital P F CF V k T

/-- Given observable current value, the conditional expected return is a
random variable measurable with respect to the same date's information. -/
theorem costOfCapital_measurable (P : Measure Ω) (F : Filtration ℕ m)
    (CF V : Process Ω) (t : ℕ) (hknown : Measurable[F t] (V t)) :
    Measurable[F t] (costOfCapital P F CF V t) :=
  (stronglyMeasurable_condExp.measurable.div hknown).sub measurable_const

variable {P : Measure Ω} {v payoff : Ω → ℝ}

/-- Clearing a nonzero current value converts the net return into a gross payoff. -/
theorem return_iff_grossValue {r : ℝ} (hv : ∀ᵐ ω ∂P, v ω ≠ 0) :
    ((fun ω => payoff ω / v ω - 1) =ᵐ[P] fun _ => r) ↔
      (1 + r) • v =ᵐ[P] payoff := by
  apply eventually_congr
  filter_upwards [hv] with ω hω
  change payoff ω / v ω - 1 = r ↔ (1 + r) * v ω = payoff ω
  rw [sub_eq_iff_eq_add, div_eq_iff_mul_eq hω, add_comm r 1]

/-- Multiplication by a nonzero gross rate and division by it give equivalent
almost sure one-period valuation equations. -/
theorem grossValue_iff_discountedValue {g : ℝ} (hg : g ≠ 0) :
    (g • v =ᵐ[P] payoff) ↔ v =ᵐ[P] fun ω => payoff ω / g := by
  apply eventually_congr
  apply Eventually.of_forall
  intro ω
  change g * v ω = payoff ω ↔ v ω = payoff ω / g
  rw [eq_div_iff hg, mul_comm g]

variable [IsProbabilityMeasure P] {F : Filtration ℕ m} {CF V : Process Ω}
  {k : ℕ → ℝ} {T t : ℕ}

/-- The deterministic gross return times invested capital equals the conditional
expected payoff. This direction only clears the current firm value. -/
theorem onePeriodGrossValue (h : ValuationInputs P F CF V k T) (ht : t < T) :
    (1 + k t) • V t =ᵐ[P] P[CF (t + 1) + V (t + 1) | F t] :=
  (return_iff_grossValue (h.value_ne_zero t ht)).mp (h.deterministic t ht)

/-- The one-period discounted value derived from Definition 1.1 and Assumption 1.2. -/
theorem onePeriodValue (h : ValuationInputs P F CF V k T) (ht : t < T) :
    V t =ᵐ[P] fun ω => (P[CF (t + 1) + V (t + 1) | F t]) ω / (1 + k t) :=
  (grossValue_iff_discountedValue (h.gross_ne_zero t ht)).mp (onePeriodGrossValue h ht)

end MathFin.DCF
