/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.Continuous.ContinuousTCF
public import MathFinLib.Pricing.DCF.Continuous.ContinuousGains


/-!
# Uniqueness of cash-flow differential equations

## Main definitions

`Solves` describes solutions of the cash-flow differential equation.

## Main results

`solution_gap` and `adjusted_unique` characterize uniqueness under a terminal limit.

## Tags

continuous time, discounted cash flow, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology NNReal
noncomputable section

namespace MathFinLib.DCF.ContinuousTCF

/-- A differentiable solution of the discounted cash-flow differential equation. -/
def Solves (a q y : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ s, t ≤ s → HasDerivAt y (-(q s + a s * y s)) s

/-- All solutions differ by a constant divided by the integrating factor. -/
theorem solution_gap {a q y z : ℝ → ℝ} {t s : ℝ}
    (ha : Continuous a) (hq : Continuous q)
    (hy : Solves a q y t) (hz : Solves a q z t) (hs : t ≤ s) :
    uplift a t s * (y s - z s) = y t - z t := by
  have h₁ := tcf_cutoff (y := y) (t := t) (T := s) ha hq (by
    rw [Set.uIcc_of_le hs]; exact fun u hu => hy u hu.1)
  have h₂ := tcf_cutoff (y := z) (t := t) (T := s) ha hq (by
    rw [Set.uIcc_of_le hs]; exact fun u hu => hz u hu.1)
  rw [h₁, h₂]
  ring

theorem solution_shift {a q y : ℝ → ℝ} {t : ℝ}
    (ha : Continuous a) (hy : Solves a q y t) (c : ℝ) :
    Solves a q (fun s => y s + c / uplift a t s) t := by
  intro s hs
  have hn : uplift a t s ≠ 0 := (Real.exp_pos _).ne'
  have h := (hy s hs).add ((hasDerivAt_const s c).div (uplift_deriv ha t s) hn)
  convert h using 1
  field_simp
  ring

theorem adjusted_unique {a q y z : ℝ → ℝ} {t : ℝ}
    (ha : Continuous a) (hq : Continuous q)
    (hy : Solves a q y t) (hz : Solves a q z t)
    (hyt : Tendsto (fun s => uplift a t s * y s) atTop (𝓝 0))
    (hzt : Tendsto (fun s => uplift a t s * z s) atTop (𝓝 0)) :
    Set.EqOn y z (Set.Ici t) := by
  have he := tendsto_nhds_unique (tcf_perpetual ha hq hy hyt) (tcf_perpetual ha hq hz hzt)
  intro s hs
  have h := solution_gap ha hq hy hz (show t ≤ s from hs)
  rw [he, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne')

namespace Example

/-- Discounted operating flow, levered value and total payment rate.
Take r = 4, tax rate = debt ratio = 1/2, hence the saving coefficient is 1. -/
def flow (s : ℝ) := Real.exp (-s) ^ 2
/-- Discounted value in the nonuniqueness example. -/
def price (c s : ℝ) := flow s + c * Real.exp (-s)
/-- Total discounted payment rate in the example. -/
def payment (c s : ℝ) := flow s + price c s

theorem price_solves (c : ℝ) : Solves (fun _ => 1) flow (price c) 0 := by
  intro s _
  have h := (hasDerivAt_id' s).neg.exp
  have hd := (h.pow 2).add (h.const_mul c)
  change HasDerivAt (fun z => Real.exp (-z) ^ 2 + c * Real.exp (-z))
    (-(flow s + 1 * price c s)) s
  convert hd using 1
  simp [price, flow]
  ring

theorem ordinary_limit (c : ℝ) : Tendsto (price c) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero
  unfold price flow
  simpa using (h.pow 2).add (h.const_mul c)

theorem adjusted_limit (c : ℝ) :
    Tendsto (fun s => uplift (fun _ => 1) 0 s * price c s) atTop (𝓝 c) := by
  have h : Tendsto (fun s : ℝ => Real.exp (-s) + c) atTop (𝓝 c) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.add_const c
  apply h.congr
  intro s
  simp [uplift, price, flow, Real.exp_neg]
  field_simp

theorem price_positive {c : ℝ} (hc : 0 ≤ c) (s : ℝ) : 0 < price c s := by
  unfold price flow
  positivity

theorem financing (c s : ℝ) :
    payment c s = flow s + (1/2 : ℝ) * 4 * (price c s / 2) := by
  unfold payment
  ring

theorem gains_constant (c : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    price c u + (∫ s in (0 : ℝ)..u, payment c s) = 1 + c := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun z => -price c z) (payment c s) s := by
    intro s hs
    rw [Set.uIcc_of_le hu] at hs
    have h := (price_solves c s hs.1).neg
    rw [one_mul, neg_neg] at h
    exact h
  have hp : Continuous (payment c) := by
    unfold payment price flow
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hp.intervalIntegrable 0 u)]
  have h0 : price c 0 = 1 + c := by simp [price, flow]
  rw [h0]
  ring

theorem total_payment_value (c : ℝ) :
    Tendsto (fun u => ∫ s in (0 : ℝ)..u, payment c s) atTop (𝓝 (1 + c)) := by
  have h : Tendsto (fun u => (1 + c) - price c u) atTop (𝓝 ((1 + c) - 0)) :=
    tendsto_const_nhds.sub (ordinary_limit c)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  exact sub_eq_iff_eq_add.mpr ((gains_constant c hu).symm.trans (add_comm _ _))

open MathFinLib.DCF.Continuous

/-- Each c gives a separate market with the same probability and filtration.
The process traded here includes reinvested discounted payments. -/
theorem market {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) (T : ℝ≥0) :
    let G := gains (fun u _ => price c u)
      (fun u _ => ∫ s in (0 : ℝ)..(u : ℝ), payment c s)
    IsEMM F P G T P ∧ ContinuousMarket.NoArbitrageSimple F P G T := by
  intro G
  have he : G = fun _ _ => 1 + c := by
    funext u ω
    exact gains_constant c u.coe_nonneg
  have hm : IsEMM F P G T P := by
    rw [he]
    exact IsEMM.of_martingale (martingale_const F P (1 + c)) (by rfl) (by rfl) T
  exact ⟨hm, ContinuousMarket.isEMM_noArbitrageSimple hm⟩

theorem ordinary_not_unique :
    ∃ y z : ℝ → ℝ, Solves (fun _ => 1) flow y 0 ∧ Solves (fun _ => 1) flow z 0 ∧
      (∀ s, 0 < y s ∧ 0 < z s) ∧ Tendsto y atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 0) ∧
      y 0 ≠ z 0 := by
  refine ⟨price 0, price 1, price_solves 0, price_solves 1,
    fun s => ⟨price_positive le_rfl s, price_positive zero_le_one s⟩,
    ordinary_limit 0, ordinary_limit 1, ?_⟩
  norm_num [price, flow]

end Example
end MathFinLib.DCF.ContinuousTCF

#print axioms MathFinLib.DCF.ContinuousTCF.solution_gap
#print axioms MathFinLib.DCF.ContinuousTCF.solution_shift
#print axioms MathFinLib.DCF.ContinuousTCF.adjusted_unique
#print axioms MathFinLib.DCF.ContinuousTCF.Example.price_solves
#print axioms MathFinLib.DCF.ContinuousTCF.Example.ordinary_limit
#print axioms MathFinLib.DCF.ContinuousTCF.Example.adjusted_limit
#print axioms MathFinLib.DCF.ContinuousTCF.Example.price_positive
#print axioms MathFinLib.DCF.ContinuousTCF.Example.financing
#print axioms MathFinLib.DCF.ContinuousTCF.Example.gains_constant
#print axioms MathFinLib.DCF.ContinuousTCF.Example.market
#print axioms MathFinLib.DCF.ContinuousTCF.Example.ordinary_not_unique
#print axioms MathFinLib.DCF.ContinuousTCF.Example.total_payment_value
