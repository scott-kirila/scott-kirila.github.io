/-
Copyright (c) 2026 Scott Kirila. All rights reserved.
Released under Apache 2.0 license.

# Riemann–von Mangoldt Zero-Counting Asymptotics & Unconditional Zero Enumeration
(`Kirila2020.ZeroCountingRvM`)

This self-contained Lean 4 (`v4.36.0` + Mathlib) module establishes:
1. A reusable **Weighted Rectangle Argument Principle** (`rect_weighted_argument_principle`) for any
   entire `f` and entire weight `g`, proved via explicit `log` + `arctan` primitives, `dslope`
   residue reduction, `entire_factor_finset_zeros`, and Cauchy–Goursat (`CauchyIntegral.lean`).
2. The entire Riemann $\xi$-function `riemannXi s := s * (s - 1) * completedRiemannZeta₀ s + 1`,
   its functional and conjugation symmetries (`riemannXi (1 - s) = riemannXi s`,
   `riemannXi (conj s) = conj (riemannXi s)`), and exact zero-multiplicity correspondence with
   `IsNontrivialZetaZero` and `zetaZeroMult`.
3. **Riemann–von Mangoldt Zero-Counting Theorem** (`riemann_von_mangoldt_linear_error`):
   `|(zetaCountUpTo T : ℝ) - (T / (2 * Real.pi)) * Real.log T| ≤ 18 * T` for all `T ≥ exp 2000`
   (and `≤ 16 * T + 1400 * Real.log T` for all `T ≥ 20`), yielding `rvm_bounds` and `rvm_dyadic` with
   `c_rvM = 1 / (4 * Real.pi)` and `C_rvM = 2 / Real.pi`.
4. Unconditional infinitude of nontrivial zeros (`zetaCountUpTo_unbounded`) and concrete
   instantiation of `zetaZeroAt : ℕ → ℂ` with `zetaZeroAt_spec`, `zetaCountUpTo_iff`,
   `sum_range_zetaZeroAt_eq`, and `sum_Ico_zetaZeroAt_eq` (`0 sorry`).
-/

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.LSeries.Dirichlet
import Kirila2020.ZetaPartialFraction

noncomputable section
open scoped Classical ComplexConjugate Topology
open MeasureTheory

namespace Kirila2020DiscreteMoments

/-! ## Part 1: Weighted Rectangle Argument Principle (`rect_weighted_argument_principle`) -/

/-- Counterclockwise boundary integral of `f : ℂ → ℂ` around `[a, b] × [c, d]`, matching
Mathlib's `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` convention. -/
def rectBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * Complex.I)) -
  (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * Complex.I)) +
  Complex.I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
  Complex.I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * Complex.I))

lemma rectBoundaryIntegral_congr {f g : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h_bot : ∀ x ∈ Set.Icc a b, f ((x : ℂ) + (c : ℂ) * Complex.I) = g ((x : ℂ) + (c : ℂ) * Complex.I))
    (h_top : ∀ x ∈ Set.Icc a b, f ((x : ℂ) + (d : ℂ) * Complex.I) = g ((x : ℂ) + (d : ℂ) * Complex.I))
    (h_left : ∀ y ∈ Set.Icc c d, f ((a : ℂ) + (y : ℂ) * Complex.I) = g ((a : ℂ) + (y : ℂ) * Complex.I))
    (h_right : ∀ y ∈ Set.Icc c d, f ((b : ℂ) + (y : ℂ) * Complex.I) = g ((b : ℂ) + (y : ℂ) * Complex.I)) :
    rectBoundaryIntegral f a b c d = rectBoundaryIntegral g a b c d := by
  unfold rectBoundaryIntegral
  have e1 : (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * Complex.I)) =
      ∫ x : ℝ in a..b, g ((x : ℂ) + (c : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr (by rw [Set.uIcc_of_le hab]; exact h_bot)
  have e2 : (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * Complex.I)) =
      ∫ x : ℝ in a..b, g ((x : ℂ) + (d : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr (by rw [Set.uIcc_of_le hab]; exact h_top)
  have e3 : (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ in c..d, g ((b : ℂ) + (y : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr (by rw [Set.uIcc_of_le hcd]; exact h_right)
  have e4 : (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ in c..d, g ((a : ℂ) + (y : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr (by rw [Set.uIcc_of_le hcd]; exact h_left)
  rw [e1, e2, e3, e4]

lemma rectBoundaryIntegral_add {f g : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf_bot : ContinuousOn (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * Complex.I)) (Set.Icc a b))
    (hf_top : ContinuousOn (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * Complex.I)) (Set.Icc a b))
    (hf_left : ContinuousOn (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc c d))
    (hf_right : ContinuousOn (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc c d))
    (hg_bot : ContinuousOn (fun x : ℝ => g ((x : ℂ) + (c : ℂ) * Complex.I)) (Set.Icc a b))
    (hg_top : ContinuousOn (fun x : ℝ => g ((x : ℂ) + (d : ℂ) * Complex.I)) (Set.Icc a b))
    (hg_left : ContinuousOn (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc c d))
    (hg_right : ContinuousOn (fun y : ℝ => g ((b : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc c d)) :
    rectBoundaryIntegral (fun z => f z + g z) a b c d =
      rectBoundaryIntegral f a b c d + rectBoundaryIntegral g a b c d := by
  unfold rectBoundaryIntegral
  have ib1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (c : ℂ) * Complex.I)) volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab])
  have ib2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (c : ℂ) * Complex.I)) volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab])
  have it1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * Complex.I)) volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab])
  have it2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (d : ℂ) * Complex.I)) volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab])
  have ir1 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * Complex.I)) volume c d :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hcd])
  have ir2 : IntervalIntegrable (fun y : ℝ => g ((b : ℂ) + (y : ℂ) * Complex.I)) volume c d :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hcd])
  have il1 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * Complex.I)) volume c d :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hcd])
  have il2 : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * Complex.I)) volume c d :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hcd])
  rw [intervalIntegral.integral_add ib1 ib2, intervalIntegral.integral_add it1 it2,
    intervalIntegral.integral_add ir1 ir2, intervalIntegral.integral_add il1 il2]
  ring

lemma rectBoundaryIntegral_const_mul (α : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectBoundaryIntegral (fun z => α * f z) a b c d = α * rectBoundaryIntegral f a b c d := by
  unfold rectBoundaryIntegral
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- Cauchy–Goursat rectangle vanishing theorem wrapped for `rectBoundaryIntegral`. -/
lemma rectBoundaryIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : DifferentiableOn ℂ f (Set.Icc a b ×ℂ Set.Icc c d)) :
    rectBoundaryIntegral f a b c d = 0 := by
  let z : ℂ := (a : ℂ) + (c : ℂ) * Complex.I
  let w : ℂ := (b : ℂ) + (d : ℂ) * Complex.I
  have hzre : z.re = a := by simp [z]
  have hwre : w.re = b := by simp [w]
  have hzim : z.im = c := by simp [z]
  have hwim : w.im = d := by simp [w]
  have hrect : (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) = (Set.Icc a b ×ℂ Set.Icc c d) := by
    rw [hzre, hwre, hzim, hwim, Set.uIcc_of_le hab, Set.uIcc_of_le hcd]
  have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w (by rwa [hrect])
  rw [hzre, hwre, hzim, hwim] at hcg
  simpa [rectBoundaryIntegral, smul_eq_mul] using hcg

/-- Horizontal segment integral of `1 / (z - ρ)` when `y - ρ.im ≠ 0`. -/
private lemma horiz_integral_inv_sub {a b y : ℝ} {ρ : ℂ} (hv : y - ρ.im ≠ 0) :
    (∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I - ρ)) =
      (((1 / 2 : ℝ) * (Real.log ((b - ρ.re) ^ (2 : ℕ) + (y - ρ.im) ^ (2 : ℕ)) -
        Real.log ((a - ρ.re) ^ (2 : ℕ) + (y - ρ.im) ^ (2 : ℕ))) : ℝ) : ℂ) -
      Complex.I * (((Real.arctan ((b - ρ.re) / (y - ρ.im)) -
        Real.arctan ((a - ρ.re) / (y - ρ.im))) : ℝ) : ℂ) := by
  let v : ℝ := y - ρ.im
  have hv_pos : 0 < v ^ (2 : ℕ) := sq_pos_of_ne_zero hv
  let F : ℝ → ℂ := fun x =>
    (((1 / 2 : ℝ) * Real.log ((x - ρ.re) ^ (2 : ℕ) + v ^ (2 : ℕ)) : ℝ) : ℂ) -
      Complex.I * ((Real.arctan ((x - ρ.re) / v) : ℝ) : ℂ)
  have hderiv : ∀ x : ℝ, HasDerivAt F ((1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I - ρ)) x := by
    intro x
    have hden_pos : 0 < (x - ρ.re) ^ (2 : ℕ) + v ^ (2 : ℕ) := by positivity
    have hd_quad : HasDerivAt (fun u : ℝ => (u - ρ.re) ^ (2 : ℕ) + v ^ (2 : ℕ))
        (2 * (x - ρ.re)) x := by
      simpa using (((hasDerivAt_id x).sub_const ρ.re).pow 2).add_const (v ^ (2 : ℕ))
    have hd_log : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * Real.log ((u - ρ.re) ^ (2 : ℕ) + v ^ (2 : ℕ)))
        ((x - ρ.re) / ((x - ρ.re) ^ (2 : ℕ) + v ^ (2 : ℕ))) x := by
      refine ((hd_quad.log (ne_of_gt hden_pos)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      ring
    have hd_lin : HasDerivAt (fun u : ℝ => (u - ρ.re) / v) (1 / v) x := by
      simpa using ((hasDerivAt_id x).sub_const ρ.re).div_const v
    have hd_atan : HasDerivAt (fun u : ℝ => Real.arctan ((u - ρ.re) / v))
        (v / ((x - ρ.re) ^ (2 : ℕ) + v ^ (2 : ℕ))) x := by
      refine ((Real.hasDerivAt_arctan' ((x - ρ.re) / v)).comp x hd_lin).congr_deriv ?_
      have hv2 : v ^ (2 : ℕ) ≠ 0 := ne_of_gt hv_pos
      have hd1 : v ^ (2 : ℕ) + (x - ρ.re) ^ (2 : ℕ) ≠ 0 := by positivity
      have hd2 : (x - ρ.re) ^ (2 : ℕ) + v ^ (2 : ℕ) ≠ 0 := ne_of_gt hden_pos
      rw [inv_eq_one_div, div_pow, one_add_div hv2, one_div_div,
        div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd1 hv) hd2]
      ring
    have hdF : HasDerivAt F
        ((((x - ρ.re) / ((x - ρ.re) ^ (2 : ℕ) + v ^ (2 : ℕ)) : ℝ) : ℂ) -
          Complex.I * (((v / ((x - ρ.re) ^ (2 : ℕ) + v ^ (2 : ℕ))) : ℝ) : ℂ)) x :=
      hd_log.ofReal_comp.sub (hd_atan.ofReal_comp.const_mul Complex.I)
    refine hdF.congr_deriv ?_
    have hw : (x : ℂ) + (y : ℂ) * Complex.I - ρ =
        ((x - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I := by
      dsimp [v]; apply Complex.ext <;> simp
    let den : ℝ := (x - ρ.re) ^ (2 : ℕ) + v ^ (2 : ℕ)
    have hden_c : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos)
    rw [hw, one_div]
    refine eq_inv_of_mul_eq_one_left ?_
    change ((((x - ρ.re) / den : ℝ) : ℂ) - Complex.I * (((v / den) : ℝ) : ℂ)) *
        (((x - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I) = 1
    rw [Complex.ofReal_div, Complex.ofReal_div]
    rw [show (((x - ρ.re : ℝ) : ℂ) / (den : ℂ) - Complex.I * ((v : ℂ) / (den : ℂ))) *
        (((x - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I) =
        ((((x - ρ.re : ℝ) : ℂ) - Complex.I * (v : ℂ)) *
          (((x - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) / (den : ℂ) by ring]
    rw [div_eq_one_iff_eq hden_c]
    dsimp [den]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hcont : Continuous (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I - ρ)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hc_den : Continuous (fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I - ρ) :=
      (Complex.continuous_ofReal.add continuous_const).sub continuous_const
    have hne : (x : ℂ) + (y : ℂ) * Complex.I - ρ ≠ 0 := fun h0 => by
      have him : (((x : ℂ) + (y : ℂ) * Complex.I - ρ)).im = 0 := by rw [h0]; simp
      simp at him; exact hv him
    simpa only [one_div, Pi.inv_def] using hc_den.continuousAt.inv₀ hne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hcont.intervalIntegrable a b)]
  dsimp [F, v]
  push_cast
  ring

/-- Vertical segment integral `I * ∫_{c}^d (1 / (x + y * I - ρ)) dy` when `x - ρ.re ≠ 0`. -/
private lemma vert_integral_inv_sub {c d x : ℝ} {ρ : ℂ} (hu : x - ρ.re ≠ 0) :
    Complex.I * (∫ y : ℝ in c..d, (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I - ρ)) =
      (((1 / 2 : ℝ) * (Real.log ((d - ρ.im) ^ (2 : ℕ) + (x - ρ.re) ^ (2 : ℕ)) -
        Real.log ((c - ρ.im) ^ (2 : ℕ) + (x - ρ.re) ^ (2 : ℕ))) : ℝ) : ℂ) +
      Complex.I * (((Real.arctan ((d - ρ.im) / (x - ρ.re)) -
        Real.arctan ((c - ρ.im) / (x - ρ.re))) : ℝ) : ℂ) := by
  let u : ℝ := x - ρ.re
  have hu_pos : 0 < u ^ (2 : ℕ) := sq_pos_of_ne_zero hu
  rw [← intervalIntegral.integral_const_mul]
  let G : ℝ → ℂ := fun y =>
    (((1 / 2 : ℝ) * Real.log ((y - ρ.im) ^ (2 : ℕ) + u ^ (2 : ℕ)) : ℝ) : ℂ) +
      Complex.I * ((Real.arctan ((y - ρ.im) / u) : ℝ) : ℂ)
  have hderiv : ∀ y : ℝ, HasDerivAt G (Complex.I * ((1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I - ρ))) y := by
    intro y
    have hden_pos : 0 < (y - ρ.im) ^ (2 : ℕ) + u ^ (2 : ℕ) := by positivity
    have hd_quad : HasDerivAt (fun t : ℝ => (t - ρ.im) ^ (2 : ℕ) + u ^ (2 : ℕ))
        (2 * (y - ρ.im)) y := by
      simpa using (((hasDerivAt_id y).sub_const ρ.im).pow 2).add_const (u ^ (2 : ℕ))
    have hd_log : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log ((t - ρ.im) ^ (2 : ℕ) + u ^ (2 : ℕ)))
        ((y - ρ.im) / ((y - ρ.im) ^ (2 : ℕ) + u ^ (2 : ℕ))) y := by
      refine ((hd_quad.log (ne_of_gt hden_pos)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      ring
    have hd_lin : HasDerivAt (fun t : ℝ => (t - ρ.im) / u) (1 / u) y := by
      simpa using ((hasDerivAt_id y).sub_const ρ.im).div_const u
    have hd_atan : HasDerivAt (fun t : ℝ => Real.arctan ((t - ρ.im) / u))
        (u / ((y - ρ.im) ^ (2 : ℕ) + u ^ (2 : ℕ))) y := by
      refine ((Real.hasDerivAt_arctan' ((y - ρ.im) / u)).comp y hd_lin).congr_deriv ?_
      have hu2 : u ^ (2 : ℕ) ≠ 0 := ne_of_gt hu_pos
      have hd1 : u ^ (2 : ℕ) + (y - ρ.im) ^ (2 : ℕ) ≠ 0 := by positivity
      have hd2 : (y - ρ.im) ^ (2 : ℕ) + u ^ (2 : ℕ) ≠ 0 := ne_of_gt hden_pos
      rw [inv_eq_one_div, div_pow, one_add_div hu2, one_div_div,
        div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd1 hu) hd2]
      ring
    have hdG : HasDerivAt G
        ((((y - ρ.im) / ((y - ρ.im) ^ (2 : ℕ) + u ^ (2 : ℕ)) : ℝ) : ℂ) +
           Complex.I * (((u / ((y - ρ.im) ^ (2 : ℕ) + u ^ (2 : ℕ))) : ℝ) : ℂ)) y :=
      hd_log.ofReal_comp.add (hd_atan.ofReal_comp.const_mul Complex.I)
    refine hdG.congr_deriv ?_
    have hw : (x : ℂ) + (y : ℂ) * Complex.I - ρ =
        (u : ℂ) + ((y - ρ.im : ℝ) : ℂ) * Complex.I := by
      dsimp [u]; apply Complex.ext <;> simp
    have hne : (u : ℂ) + ((y - ρ.im : ℝ) : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have hre : (((u : ℂ) + ((y - ρ.im : ℝ) : ℂ) * Complex.I)).re = 0 := by rw [h0]; simp
      simp at hre
      exact hu hre
    let den : ℝ := (y - ρ.im) ^ (2 : ℕ) + u ^ (2 : ℕ)
    have hden_c : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos)
    rw [hw, mul_one_div, eq_div_iff hne]
    change ((((y - ρ.im) / den : ℝ) : ℂ) + Complex.I * (((u / den) : ℝ) : ℂ)) *
        ((u : ℂ) + ((y - ρ.im : ℝ) : ℂ) * Complex.I) = Complex.I
    rw [Complex.ofReal_div, Complex.ofReal_div]
    rw [show ((((y - ρ.im : ℝ) : ℂ) / (den : ℂ) + Complex.I * ((u : ℂ) / (den : ℂ)))) *
        ((u : ℂ) + ((y - ρ.im : ℝ) : ℂ) * Complex.I) =
        ((((y - ρ.im : ℝ) : ℂ) + Complex.I * (u : ℂ)) *
          ((u : ℂ) + ((y - ρ.im : ℝ) : ℂ) * Complex.I)) / (den : ℂ) by ring]
    rw [div_eq_iff hden_c]
    dsimp [den]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hcont : Continuous (fun y : ℝ => Complex.I * ((1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I - ρ))) := by
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun y => ?_)
    have hc_den : Continuous (fun v : ℝ => (x : ℂ) + (v : ℂ) * Complex.I - ρ) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
    have hne : (x : ℂ) + (y : ℂ) * Complex.I - ρ ≠ 0 := fun h0 => by
      have hre : (((x : ℂ) + (y : ℂ) * Complex.I - ρ)).re = 0 := by rw [h0]; simp
      simp at hre; exact hu hre
    simpa only [one_div, Pi.inv_def] using hc_den.continuousAt.inv₀ hne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
    (hcont.intervalIntegrable c d)]
  dsimp [G, u]
  push_cast
  ring

/-- Fundamental pole integral around a rectangle: for `ρ ∈ (a, b) × (c, d)`,
`rectBoundaryIntegral (fun z => 1 / (z - ρ)) a b c d = 2 * Real.pi * Complex.I`. -/
theorem rectBoundaryIntegral_inv_sub {a b c d : ℝ} {ρ : ℂ}
    (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im) (hd : ρ.im < d) :
    rectBoundaryIntegral (fun z => (1 : ℂ) / (z - ρ)) a b c d =
      2 * (Real.pi : ℂ) * Complex.I := by
  unfold rectBoundaryIntegral
  rw [horiz_integral_inv_sub (by linarith : c - ρ.im ≠ 0),
    horiz_integral_inv_sub (by linarith : d - ρ.im ≠ 0),
    vert_integral_inv_sub (by linarith : b - ρ.re ≠ 0),
    vert_integral_inv_sub (by linarith : a - ρ.re ≠ 0)]
  let A : ℝ := b - ρ.re
  let B : ℝ := ρ.re - a
  let C : ℝ := ρ.im - c
  let D : ℝ := d - ρ.im
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hC : 0 < C := by dsimp [C]; linarith
  have hD : 0 < D := by dsimp [D]; linarith
  have hb_re : b - ρ.re = A := rfl
  have ha_re : a - ρ.re = -B := by dsimp [B]; ring
  have hc_im : c - ρ.im = -C := by dsimp [C]; ring
  have hd_im : d - ρ.im = D := rfl
  rw [hb_re, ha_re, hc_im, hd_im]
  have sqB : (-B) ^ (2 : ℕ) = B ^ (2 : ℕ) := by ring
  have sqC : (-C) ^ (2 : ℕ) = C ^ (2 : ℕ) := by ring
  have add_comm1 : D ^ (2 : ℕ) + A ^ (2 : ℕ) = A ^ (2 : ℕ) + D ^ (2 : ℕ) := add_comm _ _
  have add_comm2 : C ^ (2 : ℕ) + A ^ (2 : ℕ) = A ^ (2 : ℕ) + C ^ (2 : ℕ) := add_comm _ _
  have add_comm3 : D ^ (2 : ℕ) + B ^ (2 : ℕ) = B ^ (2 : ℕ) + D ^ (2 : ℕ) := add_comm _ _
  have add_comm4 : C ^ (2 : ℕ) + B ^ (2 : ℕ) = B ^ (2 : ℕ) + C ^ (2 : ℕ) := add_comm _ _
  simp_rw [sqB, sqC, add_comm1, add_comm2, add_comm3, add_comm4]
  have at1 : Real.arctan (A / (-C)) = -Real.arctan (A / C) := by
    rw [div_neg, Real.arctan_neg]
  have at2 : Real.arctan ((-B) / (-C)) = Real.arctan (B / C) := by
    rw [neg_div_neg_eq]
  have at3 : Real.arctan ((-B) / D) = -Real.arctan (B / D) := by
    rw [neg_div, Real.arctan_neg]
  have at4 : Real.arctan ((-C) / A) = -Real.arctan (C / A) := by
    rw [neg_div, Real.arctan_neg]
  have at5 : Real.arctan (D / (-B)) = -Real.arctan (D / B) := by
    rw [div_neg, Real.arctan_neg]
  have at6 : Real.arctan ((-C) / (-B)) = Real.arctan (C / B) := by
    rw [neg_div_neg_eq]
  rw [at1, at2, at3, at4, at5, at6]
  have p1 : Real.arctan (C / A) = Real.pi / 2 - Real.arctan (A / C) := by
    rw [show C / A = (A / C)⁻¹ by rw [inv_div]]
    exact Real.arctan_inv_of_pos (div_pos hA hC)
  have p2 : Real.arctan (C / B) = Real.pi / 2 - Real.arctan (B / C) := by
    rw [show C / B = (B / C)⁻¹ by rw [inv_div]]
    exact Real.arctan_inv_of_pos (div_pos hB hC)
  have p3 : Real.arctan (D / A) = Real.pi / 2 - Real.arctan (A / D) := by
    rw [show D / A = (A / D)⁻¹ by rw [inv_div]]
    exact Real.arctan_inv_of_pos (div_pos hA hD)
  have p4 : Real.arctan (D / B) = Real.pi / 2 - Real.arctan (B / D) := by
    rw [show D / B = (B / D)⁻¹ by rw [inv_div]]
    exact Real.arctan_inv_of_pos (div_pos hB hD)
  rw [p1, p2, p3, p4]
  push_cast
  ring

/-- Simple-pole Cauchy Integral Formula on `[a, b] × [c, d]` for any entire `g`:
`rectBoundaryIntegral (fun z => g z / (z - ρ)) a b c d = 2 * Real.pi * Complex.I * g ρ`. -/
theorem rectBoundaryIntegral_div_sub {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {a b c d : ℝ} {ρ : ℂ}
    (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im) (hd : ρ.im < d) :
    rectBoundaryIntegral (fun z => g z / (z - ρ)) a b c d =
      2 * (Real.pi : ℂ) * Complex.I * g ρ := by
  have hab : a ≤ b := le_of_lt (lt_trans ha hb)
  have hcd : c ≤ d := le_of_lt (lt_trans hc hd)
  have hd_dslope : Differentiable ℂ (dslope g ρ) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hg.differentiableOn
  have hdecomp : ∀ z : ℂ, z ≠ ρ → g z / (z - ρ) = dslope g ρ z + g ρ * ((1 : ℂ) / (z - ρ)) := by
    intro z hne
    rw [dslope_of_ne g hne, slope_def_field]
    have hsub : z - ρ ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hsub]
    ring
  have hne_bot : ∀ x ∈ Set.Icc a b, (x : ℂ) + (c : ℂ) * Complex.I ≠ ρ := fun x _ h => by
    have : (((x : ℂ) + (c : ℂ) * Complex.I)).im = ρ.im := congrArg Complex.im h
    simp at this; linarith
  have hne_top : ∀ x ∈ Set.Icc a b, (x : ℂ) + (d : ℂ) * Complex.I ≠ ρ := fun x _ h => by
    have : (((x : ℂ) + (d : ℂ) * Complex.I)).im = ρ.im := congrArg Complex.im h
    simp at this; linarith
  have hne_left : ∀ y ∈ Set.Icc c d, (a : ℂ) + (y : ℂ) * Complex.I ≠ ρ := fun y _ h => by
    have : (((a : ℂ) + (y : ℂ) * Complex.I)).re = ρ.re := congrArg Complex.re h
    simp at this; linarith
  have hne_right : ∀ y ∈ Set.Icc c d, (b : ℂ) + (y : ℂ) * Complex.I ≠ ρ := fun y _ h => by
    have : (((b : ℂ) + (y : ℂ) * Complex.I)).re = ρ.re := congrArg Complex.re h
    simp at this; linarith
  have hcongr := rectBoundaryIntegral_congr
    (f := fun z => g z / (z - ρ))
    (g := fun z => dslope g ρ z + g ρ * ((1 : ℂ) / (z - ρ))) hab hcd
    (fun x hx => hdecomp _ (hne_bot x hx))
    (fun x hx => hdecomp _ (hne_top x hx))
    (fun y hy => hdecomp _ (hne_left y hy))
    (fun y hy => hdecomp _ (hne_right y hy))
  have hc_h : Continuous (fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_t : Continuous (fun x : ℝ => (x : ℂ) + (d : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_l : Continuous (fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc_r : Continuous (fun y : ℝ => (b : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hp_cont : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ t, γ t ≠ ρ) →
      Continuous (fun t : ℝ => g ρ * ((1 : ℂ) / (γ t - ρ))) := by
    intro γ hγ hne
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t => ?_)
    have hsub : ContinuousAt (fun u : ℝ => γ u - ρ) t := hγ.continuousAt.sub continuousAt_const
    simpa only [one_div, Pi.inv_def] using hsub.inv₀ (sub_ne_zero.mpr (hne t))
  have hne_bot_all : ∀ x : ℝ, (x : ℂ) + (c : ℂ) * Complex.I ≠ ρ := fun x h => by
    have : (((x : ℂ) + (c : ℂ) * Complex.I)).im = ρ.im := congrArg Complex.im h
    simp at this; linarith
  have hne_top_all : ∀ x : ℝ, (x : ℂ) + (d : ℂ) * Complex.I ≠ ρ := fun x h => by
    have : (((x : ℂ) + (d : ℂ) * Complex.I)).im = ρ.im := congrArg Complex.im h
    simp at this; linarith
  have hne_left_all : ∀ y : ℝ, (a : ℂ) + (y : ℂ) * Complex.I ≠ ρ := fun y h => by
    have : (((a : ℂ) + (y : ℂ) * Complex.I)).re = ρ.re := congrArg Complex.re h
    simp at this; linarith
  have hne_right_all : ∀ y : ℝ, (b : ℂ) + (y : ℂ) * Complex.I ≠ ρ := fun y h => by
    have : (((b : ℂ) + (y : ℂ) * Complex.I)).re = ρ.re := congrArg Complex.re h
    simp at this; linarith
  rw [hcongr, rectBoundaryIntegral_add
    (f := dslope g ρ) (g := fun z => g ρ * ((1 : ℂ) / (z - ρ))) hab hcd
    (hd_dslope.continuous.comp hc_h).continuousOn
    (hd_dslope.continuous.comp hc_t).continuousOn
    (hd_dslope.continuous.comp hc_l).continuousOn
    (hd_dslope.continuous.comp hc_r).continuousOn
    (hp_cont hc_h hne_bot_all).continuousOn
    (hp_cont hc_t hne_top_all).continuousOn
    (hp_cont hc_l hne_left_all).continuousOn
    (hp_cont hc_r hne_right_all).continuousOn,
    rectBoundaryIntegral_eq_zero_of_differentiableOn hab hcd hd_dslope.differentiableOn,
    zero_add, rectBoundaryIntegral_const_mul, rectBoundaryIntegral_inv_sub ha hb hc hd]
  ring

private lemma continuous_weighted_pole {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (α : ℂ) (ρ : ℂ) (γ : ℝ → ℂ) (hγ : Continuous γ) (hne : ∀ t, γ t ≠ ρ) :
    Continuous (fun t : ℝ => α * (g (γ t) / (γ t - ρ))) := by
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t => ?_)
  have hnum : ContinuousAt (fun u : ℝ => g (γ u)) t :=
    (hg.continuous.comp hγ).continuousAt
  have hinv : ContinuousAt (fun u : ℝ => (γ u - ρ)⁻¹) t :=
    (hγ.continuousAt.sub continuousAt_const).inv₀ (sub_ne_zero.mpr (hne t))
  simpa only [div_eq_mul_inv, Pi.mul_def] using hnum.mul hinv

private lemma continuous_sum_weighted_poles {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (m : ℂ → ℕ) (S : Finset ℂ) (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hne : ∀ ρ ∈ S, ∀ t, γ t ≠ ρ) :
    Continuous (fun t : ℝ => ∑ ρ ∈ S, (m ρ : ℂ) * (g (γ t) / (γ t - ρ))) := by
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert q r hqr ihr =>
    simp_rw [Finset.sum_insert hqr]
    exact (continuous_weighted_pole hg (m q : ℂ) q γ hγ
      (hne q (Finset.mem_insert_self q r))).add
      (ihr fun ρ hρ => hne ρ (Finset.mem_insert_of_mem hρ))

/-- Finset sum linearity for weighted poles `∑ ρ ∈ S, (m ρ : ℂ) * (g z / (z - ρ))`. -/
private lemma rectBoundaryIntegral_sum_poles {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (m : ℂ → ℕ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, a < ρ.re ∧ ρ.re < b ∧ c < ρ.im ∧ ρ.im < d) :
    rectBoundaryIntegral (fun z => ∑ ρ ∈ S, (m ρ : ℂ) * (g z / (z - ρ))) a b c d =
      2 * (Real.pi : ℂ) * Complex.I * ∑ ρ ∈ S, (m ρ : ℂ) * g ρ := by
  have hc_h : Continuous (fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_t : Continuous (fun x : ℝ => (x : ℂ) + (d : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_l : Continuous (fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc_r : Continuous (fun y : ℝ => (b : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, mul_zero]
    exact rectBoundaryIntegral_eq_zero_of_differentiableOn (le_of_lt hab) (le_of_lt hcd)
      (differentiableOn_const 0)
  | @insert ρ₀ s hρ₀ ih =>
    have h₀ := hS ρ₀ (Finset.mem_insert_self ρ₀ s)
    have hs_in : ∀ ρ ∈ s, a < ρ.re ∧ ρ.re < b ∧ c < ρ.im ∧ ρ.im < d :=
      fun ρ hρ => hS ρ (Finset.mem_insert_of_mem hρ)
    have hne_bot : ∀ ρ : ℂ, c < ρ.im → ∀ x : ℝ, (x : ℂ) + (c : ℂ) * Complex.I ≠ ρ := fun ρ h x heq => by
      have : (((x : ℂ) + (c : ℂ) * Complex.I)).im = ρ.im := congrArg Complex.im heq
      simp at this; linarith
    have hne_top : ∀ ρ : ℂ, ρ.im < d → ∀ x : ℝ, (x : ℂ) + (d : ℂ) * Complex.I ≠ ρ := fun ρ h x heq => by
      have : (((x : ℂ) + (d : ℂ) * Complex.I)).im = ρ.im := congrArg Complex.im heq
      simp at this; linarith
    have hne_left : ∀ ρ : ℂ, a < ρ.re → ∀ y : ℝ, (a : ℂ) + (y : ℂ) * Complex.I ≠ ρ := fun ρ h y heq => by
      have : (((a : ℂ) + (y : ℂ) * Complex.I)).re = ρ.re := congrArg Complex.re heq
      simp at this; linarith
    have hne_right : ∀ ρ : ℂ, ρ.re < b → ∀ y : ℝ, (b : ℂ) + (y : ℂ) * Complex.I ≠ ρ := fun ρ h y heq => by
      have : (((b : ℂ) + (y : ℂ) * Complex.I)).re = ρ.re := congrArg Complex.re heq
      simp at this; linarith
    simp_rw [Finset.sum_insert hρ₀]
    rw [rectBoundaryIntegral_add
      (f := fun z => (m ρ₀ : ℂ) * (g z / (z - ρ₀)))
      (g := fun z => ∑ ρ ∈ s, (m ρ : ℂ) * (g z / (z - ρ)))
      (le_of_lt hab) (le_of_lt hcd)
      (continuous_weighted_pole hg (m ρ₀ : ℂ) ρ₀ _ hc_h (hne_bot ρ₀ h₀.2.2.1)).continuousOn
      (continuous_weighted_pole hg (m ρ₀ : ℂ) ρ₀ _ hc_t (hne_top ρ₀ h₀.2.2.2)).continuousOn
      (continuous_weighted_pole hg (m ρ₀ : ℂ) ρ₀ _ hc_l (hne_left ρ₀ h₀.1)).continuousOn
      (continuous_weighted_pole hg (m ρ₀ : ℂ) ρ₀ _ hc_r (hne_right ρ₀ h₀.2.1)).continuousOn
      (continuous_sum_weighted_poles hg m s _ hc_h (fun ρ hρ => hne_bot ρ (hs_in ρ hρ).2.2.1)).continuousOn
      (continuous_sum_weighted_poles hg m s _ hc_t (fun ρ hρ => hne_top ρ (hs_in ρ hρ).2.2.2)).continuousOn
      (continuous_sum_weighted_poles hg m s _ hc_l (fun ρ hρ => hne_left ρ (hs_in ρ hρ).1)).continuousOn
      (continuous_sum_weighted_poles hg m s _ hc_r (fun ρ hρ => hne_right ρ (hs_in ρ hρ).2.1)).continuousOn,
      rectBoundaryIntegral_const_mul,
      rectBoundaryIntegral_div_sub hg h₀.1 h₀.2.1 h₀.2.2.1 h₀.2.2.2,
      ih hs_in]
    ring

/-- **Weighted Rectangle Argument Principle (`rect_weighted_argument_principle`)**:
For any entire `f` (`f z₀ ≠ 0`, nonvanishing on all 4 boundary segments of `[a, b] × [c, d]`)
and any entire `g`, if `Z ⊆ (a, b) × (c, d)` contains all zeros of `f` in `[a, b] × [c, d]`, then
`rectBoundaryIntegral (fun z => logDeriv f z * g z) a b c d =
  2 * Real.pi * Complex.I * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ`. -/
theorem rect_weighted_argument_principle {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) {z₀ : ℂ} (hz₀ : f z₀ ≠ 0)
    (_h_bot : ∀ x ∈ Set.Icc a b, f ((x : ℂ) + (c : ℂ) * Complex.I) ≠ 0)
    (_h_top : ∀ x ∈ Set.Icc a b, f ((x : ℂ) + (d : ℂ) * Complex.I) ≠ 0)
    (_h_left : ∀ y ∈ Set.Icc c d, f ((a : ℂ) + (y : ℂ) * Complex.I) ≠ 0)
    (_h_right : ∀ y ∈ Set.Icc c d, f ((b : ℂ) + (y : ℂ) * Complex.I) ≠ 0)
    {Z : Finset ℂ}
    (hZ_in : ∀ ρ ∈ Z, a < ρ.re ∧ ρ.re < b ∧ c < ρ.im ∧ ρ.im < d)
    (hZ_all : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → c ≤ z.im → z.im ≤ d → f z = 0 → z ∈ Z) :
    rectBoundaryIntegral (fun z => logDeriv f z * g z) a b c d =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ := by
  obtain ⟨h, hh_diff, hh_eq, hh_ne_Z, hh_out⟩ := entire_factor_finset_zeros hf hz₀ Z
  have hh_ne_rect : ∀ z ∈ (Set.Icc a b ×ℂ Set.Icc c d), h z ≠ 0 := by
    intro z hz
    obtain ⟨hre, him⟩ := Complex.mem_reProdIm.mp hz
    by_cases hzZ : z ∈ Z
    · exact hh_ne_Z z hzZ
    · exact (hh_out z hzZ).1.not.mpr fun hfz0 =>
        hzZ (hZ_all z hre.1 hre.2 him.1 him.2 hfz0)
  have hld_h_diff : DifferentiableOn ℂ (fun z => logDeriv h z * g z)
      (Set.Icc a b ×ℂ Set.Icc c d) := by
    have hld_on : DifferentiableOn ℂ (logDeriv h) (Set.Icc a b ×ℂ Set.Icc c d) := by
      have heq : Set.EqOn (fun z => deriv h z / h z) (logDeriv h) (Set.Icc a b ×ℂ Set.Icc c d) :=
        fun _ _ => rfl
      exact (DifferentiableOn.fun_div hh_diff.deriv.differentiableOn hh_diff.differentiableOn
        hh_ne_rect).congr heq
    exact hld_on.mul hg.differentiableOn
  -- Pointwise identity on any point `z ∈ [a, b] × [c, d]` where `f z ≠ 0` and `∀ ρ ∈ Z, z ≠ ρ`!
  have hpt_id : ∀ z : ℂ, z ∈ (Set.Icc a b ×ℂ Set.Icc c d) →
      (∀ ρ ∈ Z, z ≠ ρ) →
      logDeriv f z * g z =
        (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * (g z / (z - ρ))) + logDeriv h z * g z := by
    intro z hz hne_Z
    let Z_pos := Z.filter (fun ρ => analyticOrderNatAt f ρ ≠ 0)
    have hprod_eq : ∀ w : ℂ,
        (∏ ρ ∈ Z, (w - ρ) ^ (analyticOrderNatAt f ρ)) =
          ∏ ρ ∈ Z_pos, (w - ρ) ^ (analyticOrderNatAt f ρ) := by
      intro w
      rw [← Finset.prod_filter_mul_prod_filter_not Z (fun ρ => analyticOrderNatAt f ρ ≠ 0)]
      have h1 : ∏ ρ ∈ Z.filter (fun ρ => ¬analyticOrderNatAt f ρ ≠ 0),
          (w - ρ) ^ (analyticOrderNatAt f ρ) = 1 :=
        Finset.prod_eq_one fun ρ hρ => by
          have h0 : analyticOrderNatAt f ρ = 0 := Classical.not_not.mp (Finset.mem_filter.mp hρ).2
          simp [h0]
      rw [h1, mul_one]
    have hf_fn : f = (fun w => ∏ ρ ∈ Z_pos, (w - ρ) ^ (analyticOrderNatAt f ρ)) * h := by
      ext w; simp [hh_eq w, hprod_eq w]
    have hp_ne : (∏ ρ ∈ Z_pos, (z - ρ) ^ (analyticOrderNatAt f ρ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ =>
        pow_ne_zero _ (sub_ne_zero.mpr (hne_Z ρ (Finset.mem_filter.mp hρ).1))
    have hp_diff : DifferentiableAt ℂ (fun w => ∏ ρ ∈ Z_pos, (w - ρ) ^ (analyticOrderNatAt f ρ)) z := by
      have key : ∀ T₀ : Finset ℂ, Differentiable ℂ (fun w => ∏ ρ ∈ T₀, (w - ρ) ^ (analyticOrderNatAt f ρ)) := by
        intro T₀; induction T₀ using Finset.induction_on with
        | empty => simp
        | @insert q r hqr ihr =>
          simp_rw [Finset.prod_insert hqr]
          exact ((differentiable_id.sub (differentiable_const q)).pow _).mul ihr
      exact (key Z_pos) z
    have hld_f : logDeriv f z =
        (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)) + logDeriv h z := by
      have hld_eq : logDeriv f z =
          logDeriv ((fun w => ∏ ρ ∈ Z_pos, (w - ρ) ^ (analyticOrderNatAt f ρ)) * h) z :=
        congrFun (congrArg logDeriv hf_fn) z
      rw [hld_eq, logDeriv_mul z hp_ne (hh_ne_rect z hz) hp_diff (hh_diff z)]
      congr 1
      have hp := logDeriv_prod (x := z) (s := Z_pos)
        (f := fun ρ w => (w - ρ) ^ (analyticOrderNatAt f ρ))
        (fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hne_Z ρ (Finset.mem_filter.mp hρ).1)))
        (fun ρ _ => ((differentiableAt_id (x := z)).sub_const ρ).pow _)
      have hfn : (∏ ρ ∈ Z_pos, fun w => (w - ρ) ^ (analyticOrderNatAt f ρ)) =
          (fun w => ∏ ρ ∈ Z_pos, (w - ρ) ^ (analyticOrderNatAt f ρ)) := by ext w; simp
      rw [← hfn, hp]
      have hsum_pos : (∑ ρ ∈ Z_pos, logDeriv (fun w => (w - ρ) ^ (analyticOrderNatAt f ρ)) z) =
          ∑ ρ ∈ Z_pos, (analyticOrderNatAt f ρ : ℂ) / (z - ρ) := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        have hpow := logDeriv_fun_pow ((differentiableAt_id (x := z)).sub_const ρ) (analyticOrderNatAt f ρ)
        dsimp [id] at hpow
        have hlin : logDeriv (fun w : ℂ => w - ρ) z = 1 / (z - ρ) := by
          rw [logDeriv_apply, deriv_sub_const, deriv_id'']
        rw [hpow, hlin]; ring
      rw [hsum_pos]
      dsimp only [Z_pos]
      rw [← Finset.sum_filter_add_sum_filter_not Z (fun ρ => analyticOrderNatAt f ρ ≠ 0)]
      have h0 : ∑ ρ ∈ Z.filter (fun ρ => ¬analyticOrderNatAt f ρ ≠ 0),
          ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)) = 0 :=
        Finset.sum_eq_zero fun ρ hρ => by
          have hz0 : analyticOrderNatAt f ρ = 0 := Classical.not_not.mp (Finset.mem_filter.mp hρ).2
          simp [hz0]
      rw [h0, add_zero]
    rw [hld_f, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    ring
  -- Check boundary membership and `z ≠ ρ` on the 4 segments!
  have hmem_bot : ∀ x ∈ Set.Icc a b, (x : ℂ) + (c : ℂ) * Complex.I ∈ Set.Icc a b ×ℂ Set.Icc c d := by
    intro x hx
    refine Complex.mem_reProdIm.mpr ⟨?_, ?_⟩
    · simpa using hx
    · refine ⟨?_, ?_⟩ <;> simp [le_of_lt hcd]
  have hmem_top : ∀ x ∈ Set.Icc a b, (x : ℂ) + (d : ℂ) * Complex.I ∈ Set.Icc a b ×ℂ Set.Icc c d := by
    intro x hx
    refine Complex.mem_reProdIm.mpr ⟨?_, ?_⟩
    · simpa using hx
    · refine ⟨?_, ?_⟩ <;> simp [le_of_lt hcd]
  have hmem_left : ∀ y ∈ Set.Icc c d, (a : ℂ) + (y : ℂ) * Complex.I ∈ Set.Icc a b ×ℂ Set.Icc c d := by
    intro y hy
    refine Complex.mem_reProdIm.mpr ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩ <;> simp [le_of_lt hab]
    · simpa using hy
  have hmem_right : ∀ y ∈ Set.Icc c d, (b : ℂ) + (y : ℂ) * Complex.I ∈ Set.Icc a b ×ℂ Set.Icc c d := by
    intro y hy
    refine Complex.mem_reProdIm.mpr ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩ <;> simp [le_of_lt hab]
    · simpa using hy
  have hcongr := rectBoundaryIntegral_congr
    (f := fun z => logDeriv f z * g z)
    (g := fun z => (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * (g z / (z - ρ))) + logDeriv h z * g z)
    (le_of_lt hab) (le_of_lt hcd)
    (fun x hx => hpt_id _ (hmem_bot x hx) fun ρ hρ heq => by
      have : c = ρ.im := by simpa using congrArg Complex.im heq
      linarith [(hZ_in ρ hρ).2.2.1])
    (fun x hx => hpt_id _ (hmem_top x hx) fun ρ hρ heq => by
      have : d = ρ.im := by simpa using congrArg Complex.im heq
      linarith [(hZ_in ρ hρ).2.2.2])
    (fun y hy => hpt_id _ (hmem_left y hy) fun ρ hρ heq => by
      have : a = ρ.re := by simpa using congrArg Complex.re heq
      linarith [(hZ_in ρ hρ).1])
    (fun y hy => hpt_id _ (hmem_right y hy) fun ρ hρ heq => by
      have : b = ρ.re := by simpa using congrArg Complex.re heq
      linarith [(hZ_in ρ hρ).2.1])
  -- Continuity of both summands along the 4 edges!
  have hc_h : Continuous (fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_t : Continuous (fun x : ℝ => (x : ℂ) + (d : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_l : Continuous (fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc_r : Continuous (fun y : ℝ => (b : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hld_h_cont_on := hld_h_diff.continuousOn
  rw [hcongr, rectBoundaryIntegral_add
    (f := fun z => ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * (g z / (z - ρ)))
    (g := fun z => logDeriv h z * g z)
    (le_of_lt hab) (le_of_lt hcd)
    (continuous_sum_weighted_poles hg (fun ρ => analyticOrderNatAt f ρ) Z _ hc_h fun ρ hρ x heq => by
      have : c = ρ.im := by simpa using congrArg Complex.im heq
      linarith [(hZ_in ρ hρ).2.2.1]).continuousOn
    (continuous_sum_weighted_poles hg (fun ρ => analyticOrderNatAt f ρ) Z _ hc_t fun ρ hρ x heq => by
      have : d = ρ.im := by simpa using congrArg Complex.im heq
      linarith [(hZ_in ρ hρ).2.2.2]).continuousOn
    (continuous_sum_weighted_poles hg (fun ρ => analyticOrderNatAt f ρ) Z _ hc_l fun ρ hρ y heq => by
      have : a = ρ.re := by simpa using congrArg Complex.re heq
      linarith [(hZ_in ρ hρ).1]).continuousOn
    (continuous_sum_weighted_poles hg (fun ρ => analyticOrderNatAt f ρ) Z _ hc_r fun ρ hρ y heq => by
      have : b = ρ.re := by simpa using congrArg Complex.re heq
      linarith [(hZ_in ρ hρ).2.1]).continuousOn
    (hld_h_cont_on.comp hc_h.continuousOn hmem_bot)
    (hld_h_cont_on.comp hc_t.continuousOn hmem_top)
    (hld_h_cont_on.comp hc_l.continuousOn hmem_left)
    (hld_h_cont_on.comp hc_r.continuousOn hmem_right),
    rectBoundaryIntegral_eq_zero_of_differentiableOn (le_of_lt hab) (le_of_lt hcd) hld_h_diff,
    add_zero]
  exact rectBoundaryIntegral_sum_poles hg hab hcd (fun ρ => analyticOrderNatAt f ρ) Z hZ_in

/-! ## Part 2: Entire Completed Zeta `riemannXi` & Symmetries -/

/-- Entire completed Riemann $\xi$-function (normalized without the `1 / 2` factor):
`riemannXi s = s * (s - 1) * completedRiemannZeta₀ s + 1`. -/
def riemannXi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

theorem differentiable_riemannXi : Differentiable ℂ riemannXi := by
  unfold riemannXi
  exact ((differentiable_id.mul (differentiable_id.sub (differentiable_const 1))).mul
    differentiable_completedZeta₀).add (differentiable_const 1)

@[simp] lemma riemannXi_zero : riemannXi 0 = 1 := by simp [riemannXi]
@[simp] lemma riemannXi_one : riemannXi 1 = 1 := by simp [riemannXi]

theorem riemannXi_eq_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannXi s = s * (s - 1) * completedRiemannZeta s := by
  unfold riemannXi
  rw [completedRiemannZeta_eq]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1s]
  ring

theorem riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  unfold riemannXi
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem riemannXi_conj (s : ℂ) : riemannXi (conj s) = conj (riemannXi s) := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  · by_cases hs1 : s = 1
    · subst hs1; simp
    · have hcs0 : conj s ≠ 0 := fun h => hs0 (by simpa using congrArg conj h)
      have hcs1 : conj s ≠ 1 := fun h => hs1 (by simpa using congrArg conj h)
      rw [riemannXi_eq_completedRiemannZeta hcs0 hcs1, riemannXi_eq_completedRiemannZeta hs0 hs1,
        completedRiemannZeta_conj]
      simp

lemma riemannXi_eq_zeta_of_re_pos {s : ℂ} (hs_re : 0 < s.re) (hs1 : s ≠ 1) :
    riemannXi s =
      (s * (s - 1) * ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2))) * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h0 => by rw [h0] at hs_re; simp at hs_re
  have hG_ne : s.Gammaℝ ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    rw [Complex.cpow_def_of_ne_zero hpi]
    exact Complex.exp_ne_zero _
  rw [riemannXi_eq_completedRiemannZeta hs0 hs1, riemannZeta_def_of_ne_zero hs0]
  have hdef : s.Gammaℝ = (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := Complex.Gammaℝ_def s
  rw [← hdef]
  field_simp [hG_ne]

lemma riemannXi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : riemannXi s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp
  · rw [riemannXi_eq_zeta_of_re_pos (by linarith) hs1]
    have hs0 : s ≠ 0 := fun h0 => by rw [h0] at hs; simp at hs; linarith
    refine mul_ne_zero ?_ (riemannZeta_ne_zero_of_one_le_re hs)
    refine mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) ?_
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))]
    exact Complex.exp_ne_zero _

lemma riemannXi_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) : riemannXi s ≠ 0 := by
  rw [← riemannXi_one_sub s]
  exact riemannXi_ne_zero_of_one_le_re (by simp; linarith)

/-- Exact zero set of `riemannXi`: `riemannXi s = 0 ↔ IsNontrivialZetaZero s`! -/
theorem riemannXi_eq_zero_iff_nontrivial {s : ℂ} :
    riemannXi s = 0 ↔ IsNontrivialZetaZero s := by
  constructor
  · intro h0
    have hre0 : 0 < s.re := by
      by_contra hle; exact riemannXi_ne_zero_of_re_nonpos (le_of_not_gt hle) h0
    have hre1 : s.re < 1 := by
      by_contra hge; exact riemannXi_ne_zero_of_one_le_re (le_of_not_gt hge) h0
    have hs1 : s ≠ 1 := fun h1 => by rw [h1] at hre1; simp at hre1
    rw [riemannXi_eq_zeta_of_re_pos hre0 hs1] at h0
    have hs0 : s ≠ 0 := fun h => by rw [h] at hre0; simp at hre0
    have hpre_ne : s * (s - 1) * ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (mul_ne_zero ?_ ?_)
      · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))]
        exact Complex.exp_ne_zero _
      · exact Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hzeta0 : riemannZeta s = 0 := (mul_eq_zero.mp h0).resolve_left hpre_ne
    refine ⟨hzeta0, ?_, hs1⟩
    rintro ⟨n, hn⟩
    have : s.re = -2 * ((n : ℝ) + 1) := by rw [hn]; simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro hnt
    obtain ⟨hre0, hre1⟩ := nontrivialZero_re_mem_Ioo hnt
    rw [riemannXi_eq_zeta_of_re_pos hre0 hnt.2.2, hnt.1, mul_zero]

/-- Exact zero-multiplicity equality `analyticOrderNatAt riemannXi ρ = zetaZeroMult ρ` on `0 < ρ.re < 1`. -/
theorem analyticOrderNatAt_riemannXi_eq_zetaZeroMult {ρ : ℂ} (hre0 : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    analyticOrderNatAt riemannXi ρ = zetaZeroMult ρ := by
  unfold zetaZeroMult
  let pre : ℂ → ℂ := fun z => z * (z - 1) * ((Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2))
  let U : Set ℂ := {z : ℂ | (0 : ℝ) < z.re} ∩ {z : ℂ | z ≠ (1 : ℂ)}
  have hopen1 : IsOpen {z : ℂ | (0 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hopen2 : IsOpen {z : ℂ | z ≠ (1 : ℂ)} := isOpen_ne
  have hopen : IsOpen U := hopen1.inter hopen2
  have heq : riemannXi =ᶠ[nhds ρ] (pre * riemannZeta) := by
    filter_upwards [hopen.mem_nhds ⟨hre0, hρ1⟩] with z hz
    exact riemannXi_eq_zeta_of_re_pos hz.1 hz.2
  have hpre_diff : DifferentiableOn ℂ pre U := by
    intro z hz
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    have hcpow_eq : (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) =
        fun w : ℂ => Complex.exp (Complex.log (Real.pi : ℂ) * (-w / 2)) := by
      ext w; exact Complex.cpow_def_of_ne_zero hpi (-w / 2)
    have hd1 : DifferentiableAt ℂ (fun w : ℂ => w * (w - 1)) z :=
      differentiableAt_id.mul (differentiableAt_id.sub_const 1)
    have hd2 : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) z := by
      rw [hcpow_eq]
      exact (((differentiableAt_id.neg.div_const (2 : ℂ)).const_mul _).cexp)
    have hd3 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (w / 2)) z := by
      have hG : DifferentiableAt ℂ Complex.Gamma (z / 2) :=
        Complex.differentiableAt_Gamma (z / 2) fun m hm => by
          have : (z / 2).re = -(m : ℝ) := by rw [hm]; simp
          simp at this
          have hz_re : (0 : ℝ) < z.re := hz.1
          linarith [hz_re, Nat.cast_nonneg (α := ℝ) m]
      exact (hG.hasDerivAt.comp z ((hasDerivAt_id z).div_const (2 : ℂ))).differentiableAt
    exact (hd1.mul (hd2.mul hd3)).differentiableWithinAt
  have hpre_an : AnalyticAt ℂ pre ρ := (hpre_diff.analyticOnNhd hopen) ρ ⟨hre0, hρ1⟩
  have hzeta_an : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ1
  have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hre0; simp at hre0
  have hpre_ne : pre ρ ≠ 0 := by
    dsimp [pre]
    refine mul_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)) (mul_ne_zero ?_ ?_)
    · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))]
      exact Complex.exp_ne_zero _
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have ha0 : analyticOrderAt pre ρ = 0 := hpre_an.analyticOrderAt_eq_zero.mpr hpre_ne
  have hpre_ne_top : analyticOrderAt pre ρ ≠ ⊤ := by simp [ha0]
  have hpre_ord0 : analyticOrderNatAt pre ρ = 0 := by simp [analyticOrderNatAt, ha0]
  have hzeta_ne_top : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    have hzero := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hconn hρ1 (analyticOrderAt_eq_top.mp htop)
    exact riemannZeta_ne_zero_of_one_le_re (s := 2) (by norm_num) (hzero (by norm_num : (2 : ℂ) ≠ 1))
  have hord_congr := analyticOrderAt_congr heq
  have hmul := analyticOrderNatAt_mul hpre_an hzeta_an hpre_ne_top hzeta_ne_top
  rw [hpre_ord0, zero_add] at hmul
  unfold analyticOrderNatAt at hmul ⊢
  rw [hord_congr, hmul]

/-- Conjugation preserves `analyticOrderNatAt riemannXi` (and hence `zetaZeroMult`). -/
lemma analyticOrderNatAt_riemannXi_conj (ρ : ℂ) :
    analyticOrderNatAt riemannXi (conj ρ) = analyticOrderNatAt riemannXi ρ := by
  have hsym : ∀ s : ℂ, analyticOrderNatAt riemannXi (conj s) ≤ analyticOrderNatAt riemannXi s := by
    intro s
    obtain ⟨h, hh_diff, hh_eq, hh_ne, _⟩ :=
      entire_peel_one_zero differentiable_riemannXi (z₀ := 0) (by simp) (conj s)
    let m := analyticOrderNatAt riemannXi (conj s)
    let h₁ : ℂ → ℂ := fun z => conj (h (conj z))
    have hh₁_diff : Differentiable ℂ h₁ :=
      fun z => differentiableAt_conj_conj_iff.mpr (hh_diff (conj z))
    have hh₁_eq : ∀ z : ℂ, riemannXi z = (z - s) ^ m * h₁ z := by
      intro z
      have h1 := congrArg conj (hh_eq (conj z))
      rw [riemannXi_conj, Complex.conj_conj] at h1
      simpa [h₁, m] using h1
    have han_xi : AnalyticAt ℂ riemannXi s :=
      (differentiable_riemannXi.differentiableOn.analyticOnNhd isOpen_univ) s trivial
    have han_p : AnalyticAt ℂ (fun z : ℂ => (z - s) ^ m) s :=
      (analyticAt_id.sub analyticAt_const).pow m
    have han_h₁ : AnalyticAt ℂ h₁ s :=
      (hh₁_diff.differentiableOn.analyticOnNhd isOpen_univ) s trivial
    have hh₁_ne : h₁ s ≠ 0 := by
      dsimp [h₁]; exact fun hc0 => hh_ne (by simpa using congrArg conj hc0)
    have hh₁_ord0 : analyticOrderNatAt h₁ s = 0 := by
      have ha0 := han_h₁.analyticOrderAt_eq_zero.mpr hh₁_ne
      simp [analyticOrderNatAt, ha0]
    have hp_ord : analyticOrderNatAt (fun z : ℂ => (z - s) ^ m) s = m := by
      have ha := analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := s) (n := m)
      have hfn_p : ((fun x : ℂ => x - s) ^ m) = (fun z : ℂ => (z - s) ^ m) := by ext z; rfl
      rw [hfn_p] at ha
      simp [analyticOrderNatAt, ha]
    have hp_ne_top : analyticOrderAt (fun z : ℂ => (z - s) ^ m) s ≠ ⊤ := by
      have ha := analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := s) (n := m)
      have hfn_p : ((fun x : ℂ => x - s) ^ m) = (fun z : ℂ => (z - s) ^ m) := by ext z; rfl
      rw [hfn_p] at ha
      simp [ha]
    have hh₁_ne_top : analyticOrderAt h₁ s ≠ ⊤ := by
      have ha0 := han_h₁.analyticOrderAt_eq_zero.mpr hh₁_ne
      simp [ha0]
    have hfn : riemannXi = (fun z : ℂ => (z - s) ^ m) * h₁ := funext hh₁_eq
    change m ≤ analyticOrderNatAt riemannXi s
    rw [hfn, analyticOrderNatAt_mul han_p han_h₁ hp_ne_top hh₁_ne_top, hp_ord, hh₁_ord0, add_zero]
  exact le_antisymm (hsym ρ) (by simpa using hsym (conj ρ))

/-- Functional equation for `logDeriv riemannXi`: `logDeriv riemannXi (1 - s) = -logDeriv riemannXi s`. -/
theorem logDeriv_riemannXi_one_sub (s : ℂ) :
    logDeriv riemannXi (1 - s) = -logDeriv riemannXi s := by
  have hd1 : HasDerivAt (fun z : ℂ => riemannXi (1 - z)) (deriv riemannXi (1 - s) * (-1)) s :=
    (differentiable_riemannXi (1 - s)).hasDerivAt.comp s ((hasDerivAt_id s).const_sub 1)
  have hfn : (fun z : ℂ => riemannXi (1 - z)) = riemannXi := funext riemannXi_one_sub
  rw [hfn] at hd1
  have hd_eq : deriv riemannXi s = -deriv riemannXi (1 - s) := by
    linear_combination hd1.deriv
  have hd_eq' : deriv riemannXi (1 - s) = -deriv riemannXi s := by linear_combination hd_eq
  rw [logDeriv_apply, logDeriv_apply, hd_eq', riemannXi_one_sub, neg_div]

/-- Conjugation symmetry for `logDeriv riemannXi`: `logDeriv riemannXi (conj s) = conj (logDeriv riemannXi s)`. -/
theorem logDeriv_riemannXi_conj (s : ℂ) :
    logDeriv riemannXi (conj s) = conj (logDeriv riemannXi s) := by
  have hfn : (conj ∘ riemannXi ∘ conj) = riemannXi := by
    ext z; simp [Function.comp_apply, riemannXi_conj]
  have hd := congrFun (deriv_conj_conj (f := riemannXi)) s
  rw [hfn] at hd
  have hd' : deriv riemannXi (conj s) = conj (deriv riemannXi s) := by
    have := congrArg conj hd
    simpa [Function.comp_apply] using this.symm
  rw [logDeriv_apply, logDeriv_apply, hd', riemannXi_conj, map_div₀]

/-- Explicit expansion of `logDeriv riemannXi s` on `{s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0}`. -/
theorem logDeriv_riemannXi_eq {s : ℂ} (hs_re : 0 < s.re) (hs1 : s ≠ 1)
    (hzeta : riemannZeta s ≠ 0) :
    logDeriv riemannXi s =
      1 / s + 1 / (s - 1) - (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
        (1 / 2 : ℂ) * Complex.digamma (s / 2) + logDeriv riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs_re; simp at hs_re
  let f1 : ℂ → ℂ := fun z => z * (z - 1)
  let f2 : ℂ → ℂ := fun z => (Real.pi : ℂ) ^ (-z / 2)
  let f3 : ℂ → ℂ := fun z => Complex.Gamma (z / 2)
  let U : Set ℂ := {z : ℂ | (0 : ℝ) < z.re} ∩ {z : ℂ | z ≠ (1 : ℂ)}
  have hopen1 : IsOpen {z : ℂ | (0 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hopen2 : IsOpen {z : ℂ | z ≠ (1 : ℂ)} := isOpen_ne
  have hopen : IsOpen U := hopen1.inter hopen2
  have heq : riemannXi =ᶠ[nhds s] (((f1 * f2) * f3) * riemannZeta) := by
    filter_upwards [hopen.mem_nhds ⟨hs_re, hs1⟩] with z hz
    dsimp [f1, f2, f3]
    rw [riemannXi_eq_zeta_of_re_pos hz.1 hz.2]; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hf2_exp : f2 = fun z : ℂ => Complex.exp ((Real.log Real.pi : ℂ) * (-z / 2)) := by
    ext z; dsimp [f2]
    rw [Complex.cpow_def_of_ne_zero hpi, ← Complex.ofReal_log (le_of_lt Real.pi_pos)]
  have hf1_ne : f1 s ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
  have hf2_ne : f2 s ≠ 0 := by rw [hf2_exp]; exact Complex.exp_ne_zero _
  have hf3_ne : f3 s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hd_f1 : DifferentiableAt ℂ f1 s :=
    differentiableAt_id.mul (differentiableAt_id.sub_const 1)
  have hd_f2 : HasDerivAt f2 (f2 s * ((Real.log Real.pi : ℂ) * (-(1 / 2 : ℂ)))) s := by
    rw [hf2_exp]
    have hlin : HasDerivAt (fun z : ℂ => (Real.log Real.pi : ℂ) * (-z / 2))
        ((Real.log Real.pi : ℂ) * (-(1 / 2 : ℂ))) s := by
      simpa [neg_div] using (((hasDerivAt_id s).neg.div_const (2 : ℂ)).const_mul (Real.log Real.pi : ℂ))
    exact hlin.cexp
  have hd_f3 : HasDerivAt f3 (deriv Complex.Gamma (s / 2) * (1 / 2 : ℂ)) s := by
    have hG : DifferentiableAt ℂ Complex.Gamma (s / 2) :=
      Complex.differentiableAt_Gamma (s / 2) fun m hm => by
        have : (s / 2).re = -(m : ℝ) := by rw [hm]; simp
        simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (hG.hasDerivAt.comp s ((hasDerivAt_id s).div_const (2 : ℂ))).congr_deriv (by ring)
  have hf12_ne : (f1 * f2) s ≠ 0 := mul_ne_zero hf1_ne hf2_ne
  have hf123_ne : ((f1 * f2) * f3) s ≠ 0 := mul_ne_zero hf12_ne hf3_ne
  have hm1234 := logDeriv_mul (f := (f1 * f2) * f3) (g := riemannZeta) s hf123_ne hzeta
    ((hd_f1.mul hd_f2.differentiableAt).mul hd_f3.differentiableAt)
    (differentiableAt_riemannZeta hs1)
  have hm123 := logDeriv_mul (f := f1 * f2) (g := f3) s hf12_ne hf3_ne
    (hd_f1.mul hd_f2.differentiableAt) hd_f3.differentiableAt
  have hm12 := logDeriv_mul (f := f1) (g := f2) s hf1_ne hf2_ne hd_f1 hd_f2.differentiableAt
  rw [(logDeriv_congr_nhds heq).eq_of_nhds, hm1234, hm123, hm12]
  have hld1 : logDeriv f1 s = 1 / s + 1 / (s - 1) := by
    have hm := logDeriv_mul (f := id) (g := fun z : ℂ => z - 1) s hs0 (sub_ne_zero.mpr hs1)
      (differentiableAt_id (x := s)) ((differentiableAt_id (x := s)).sub_const (1 : ℂ))
    change logDeriv f1 s = logDeriv id s + logDeriv (fun z : ℂ => z - 1) s at hm
    rw [hm, logDeriv_id, logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
  have hld2 : logDeriv f2 s = -(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) := by
    rw [logDeriv_apply, hd_f2.deriv, mul_div_cancel_left₀ _ hf2_ne]; ring
  have hld3 : logDeriv f3 s = (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
    rw [logDeriv_apply, hd_f3.deriv, Complex.digamma_def, logDeriv_apply]
    dsimp [f3]; ring
  rw [hld1, hld2, hld3]
  ring

/-! ## Part 3: Vertical-Line `ζ'/ζ` Bound (`s.re ≥ 2`) & Bounded `[0, 2]` Digamma -/

/-- Explicit bound `‖logDeriv riemannZeta s‖ ≤ 12` for all `s : ℂ` with `2 ≤ s.re`,
proved from `LSeries_vonMangoldt_eq_deriv_riemannZeta_div` + elementary `1 / √k` telescoping. -/
theorem norm_logDeriv_riemannZeta_le_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖logDeriv riemannZeta s‖ ≤ 12 := by
  have hs1 : 1 < s.re := by linarith
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1
  have hld : logDeriv riemannZeta s = -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    rw [logDeriv_apply, hL]; ring
  rw [hld, norm_neg]
  let maj : ℕ → ℝ := fun n => if n = 0 then 0 else (ArithmeticFunction.vonMangoldt n) / ((n : ℝ) ^ (2 : ℕ))
  have hterm_le : ∀ n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖ ≤ maj n := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp [maj, LSeries.term]
    · simp only [maj, LSeries.term, hn0, ↓reduceIte]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
      refine div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity) ?_
      rw [← Real.rpow_ofNat (n : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0) hs
  have hmaj_sum : Summable maj := by
    have hdom : Summable (fun k : ℕ => 12 * (1 / Real.sqrt ((k : ℝ) + 1) - 1 / Real.sqrt ((k : ℝ) + 2))) := by
      have htend : Filter.Tendsto (fun N : ℕ => 12 * (1 - 1 / Real.sqrt ((N : ℝ) + 1)))
          Filter.atTop (nhds 12) := by
        have hsq_top : Filter.Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) + 1)) Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop]
          intro B
          refine Filter.eventually_atTop.mpr ⟨⌈max B 0 ^ (2 : ℕ)⌉₊, fun N hN => ?_⟩
          have h1 : max B 0 ^ (2 : ℕ) ≤ (N : ℝ) + 1 := by
            have : max B 0 ^ (2 : ℕ) ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
            linarith
          have h2 := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_sq (le_max_right B 0)] at h2
          exact le_trans (le_max_left B 0) h2
        have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / Real.sqrt ((N : ℝ) + 1))
            Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hsq_top
        have h1_c : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
        have hlim := (h1_c.sub h0).const_mul 12
        simpa using hlim
      refine (hasSum_iff_tendsto_nat_of_nonneg (fun k => ?_) 12).mpr ?_ |>.summable
      · have hs1' : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((k : ℝ) + 2) :=
          Real.sqrt_le_sqrt (by linarith)
        have hd : 0 ≤ 1 / Real.sqrt ((k : ℝ) + 1) - 1 / Real.sqrt ((k : ℝ) + 2) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hs1')
        linarith
      · refine htend.congr fun N => ?_
        induction N with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ← ihm]
          push_cast; ring
    have hmaj_shift : ∀ k : ℕ, maj (k + 2) ≤
        12 * (1 / Real.sqrt ((k : ℝ) + 1) - 1 / Real.sqrt ((k : ℝ) + 2)) := by
      intro k
      have hk2_ne : k + 2 ≠ 0 := by omega
      simp only [maj, hk2_ne, ↓reduceIte]
      have hx_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hlog_le : Real.log ((k : ℝ) + 2) ≤ 2 * Real.sqrt ((k : ℝ) + 2) := by
        have hsq : Real.sqrt ((k : ℝ) + 2) ^ (2 : ℕ) = (k : ℝ) + 2 := Real.sq_sqrt (le_of_lt hx_pos)
        have hl : Real.log ((k : ℝ) + 2) = 2 * Real.log (Real.sqrt ((k : ℝ) + 2)) := by
          conv_lhs => rw [← hsq, Real.log_pow]
          push_cast; ring
        have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)
        linarith
      have hΛ_le : ArithmeticFunction.vonMangoldt (k + 2) ≤ 2 * Real.sqrt ((k : ℝ) + 2) := by
        have hv := ArithmeticFunction.vonMangoldt_le_log (n := k + 2)
        push_cast at hv
        linarith
      -- Check `2 * √(k+2) / (k+2)^2 ≤ 12 * (1 / √(k+1) - 1 / √(k+2))`:
      set a := Real.sqrt ((k : ℝ) + 1)
      set b := Real.sqrt ((k : ℝ) + 2)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr hk1_pos
      have hb_pos : 0 < b := Real.sqrt_pos.mpr hx_pos
      have ha2 : a ^ (2 : ℕ) = (k : ℝ) + 1 := Real.sq_sqrt (le_of_lt hk1_pos)
      have hb2 : b ^ (2 : ℕ) = (k : ℝ) + 2 := Real.sq_sqrt (le_of_lt hx_pos)
      have hb_sub_a : (b - a) * (b + a) = 1 := by nlinarith [ha2, hb2]
      have hb_le_2a : b ≤ 2 * a := by
        have : b ^ (2 : ℕ) ≤ (2 * a) ^ (2 : ℕ) := by nlinarith [ha2, hb2, Nat.cast_nonneg (α := ℝ) k]
        nlinarith [ha_pos, hb_pos]
      have hprod_le : a * (b + a) ≤ 6 * (b ^ (2 : ℕ)) := by nlinarith [ha_pos, hb_pos, hb_le_2a]
      have hdiff_eq : 12 * (1 / a - 1 / b) = 12 / (a * b * (b + a)) := by
        rw [div_sub_div _ _ (ne_of_gt ha_pos) (ne_of_gt hb_pos), mul_div_assoc',
          div_eq_div_iff (mul_ne_zero (ne_of_gt ha_pos) (ne_of_gt hb_pos)) (by positivity)]
        linear_combination 12 * a * b * hb_sub_a
      rw [hdiff_eq]
      have hcast : ((k + 2 : ℕ) : ℝ) ^ (2 : ℕ) = b ^ (4 : ℕ) := by
        push_cast; rw [← hb2]; ring
      rw [hcast]
      calc
        ArithmeticFunction.vonMangoldt (k + 2) / (b ^ (4 : ℕ))
          ≤ (2 * b) / (b ^ (4 : ℕ)) :=
            div_le_div_of_nonneg_right hΛ_le (by positivity)
        _ = 2 / (b ^ (3 : ℕ)) := by field_simp [ne_of_gt hb_pos]
        _ ≤ 12 / (a * b * (b + a)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [hprod_le, hb_pos]
    refine (summable_nat_add_iff 2).mp ?_
    exact Summable.of_nonneg_of_le
      (fun k => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      hmaj_shift hdom
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj_sum
  have hpart_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, maj n ≤ 12 := by
    intro N
    cases N with
    | zero => simp
    | succ M =>
      cases M with
      | zero => simp [maj]
      | succ K =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hm0 : maj 0 = 0 := by simp [maj]
        have hm1 : maj 1 = 0 := by simp [maj]
        rw [hm0, hm1, add_zero, add_zero]
        have h_tele : ∀ J : ℕ, ∑ k ∈ Finset.range J, maj (k + 2) ≤
            12 * (1 - 1 / Real.sqrt ((J : ℝ) + 1)) := by
          intro J
          induction J with
          | zero => simp
          | succ j ihj =>
            rw [Finset.sum_range_succ]
            -- Reuse the single-step bound `maj (j + 2) ≤ 12 * (1/√(j+1) - 1/√(j+2))`!
            have hx_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
            have hk1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
            have hlog_le : Real.log ((j : ℝ) + 2) ≤ 2 * Real.sqrt ((j : ℝ) + 2) := by
              have hsq : Real.sqrt ((j : ℝ) + 2) ^ (2 : ℕ) = (j : ℝ) + 2 := Real.sq_sqrt (le_of_lt hx_pos)
              have hl : Real.log ((j : ℝ) + 2) = 2 * Real.log (Real.sqrt ((j : ℝ) + 2)) := by
                conv_lhs => rw [← hsq, Real.log_pow]
                push_cast; ring
              linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)]
            have hΛ_le : ArithmeticFunction.vonMangoldt (j + 2) ≤ 2 * Real.sqrt ((j : ℝ) + 2) := by
              have hv := ArithmeticFunction.vonMangoldt_le_log (n := j + 2)
              push_cast at hv; linarith
            set a := Real.sqrt ((j : ℝ) + 1)
            set b := Real.sqrt ((j : ℝ) + 2)
            have ha_pos : 0 < a := Real.sqrt_pos.mpr hk1_pos
            have hb_pos : 0 < b := Real.sqrt_pos.mpr hx_pos
            have ha2 : a ^ (2 : ℕ) = (j : ℝ) + 1 := Real.sq_sqrt (le_of_lt hk1_pos)
            have hb2 : b ^ (2 : ℕ) = (j : ℝ) + 2 := Real.sq_sqrt (le_of_lt hx_pos)
            have hb_sub_a : (b - a) * (b + a) = 1 := by nlinarith [ha2, hb2]
            have hb_le_2a : b ≤ 2 * a := by
              have : b ^ (2 : ℕ) ≤ (2 * a) ^ (2 : ℕ) := by nlinarith [ha2, hb2, Nat.cast_nonneg (α := ℝ) j]
              nlinarith [ha_pos, hb_pos]
            have hprod_le : a * (b + a) ≤ 6 * (b ^ (2 : ℕ)) := by nlinarith [ha_pos, hb_pos, hb_le_2a]
            have hdiff_eq : 12 * (1 / a - 1 / b) = 12 / (a * b * (b + a)) := by
              rw [div_sub_div _ _ (ne_of_gt ha_pos) (ne_of_gt hb_pos), mul_div_assoc',
                div_eq_div_iff (mul_ne_zero (ne_of_gt ha_pos) (ne_of_gt hb_pos)) (by positivity)]
              linear_combination 12 * a * b * hb_sub_a
            have hstep : maj (j + 2) ≤ 12 * (1 / a - 1 / b) := by
              have hj2_ne : j + 2 ≠ 0 := by omega
              simp only [maj, hj2_ne, ↓reduceIte]
              have hcast : ((j + 2 : ℕ) : ℝ) ^ (2 : ℕ) = b ^ (4 : ℕ) := by
                push_cast; rw [← hb2]; ring
              rw [hcast, hdiff_eq]
              calc
                ArithmeticFunction.vonMangoldt (j + 2) / (b ^ (4 : ℕ))
                  ≤ (2 * b) / (b ^ (4 : ℕ)) := div_le_div_of_nonneg_right hΛ_le (by positivity)
                _ = 2 / (b ^ (3 : ℕ)) := by field_simp [ne_of_gt hb_pos]
                _ ≤ 12 / (a * b * (b + a)) := by
                    rw [div_le_div_iff₀ (by positivity) (by positivity)]
                    nlinarith [hprod_le, hb_pos]
            have hcast_b : Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) = b := by
              dsimp [b]; congr 1; push_cast; ring
            rw [hcast_b]
            linarith [ihj, hstep]
        have hk := h_tele K
        have hpos_end : 0 ≤ 1 / Real.sqrt ((K : ℝ) + 1) := by positivity
        linarith
  calc
    ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, maj n := hsum_norm.tsum_le_tsum hterm_le hmaj_sum
    _ ≤ 12 := le_of_tendsto hmaj_sum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpart_le)

/-- Explicit bound `‖Complex.digamma (1 + u * I)‖ ≤ 19` for all `|u| ≤ 1`, comparing with `1 + I`
via `digamma_eq_gauss_tsum` and `norm_digamma_sub_log_le`. -/
lemma norm_digamma_one_add_im_le {u : ℝ} (hu : |u| ≤ 1) :
    ‖Complex.digamma ((1 : ℂ) + (u : ℂ) * Complex.I)‖ ≤ 19 := by
  let z : ℂ := (1 : ℂ) + (u : ℂ) * Complex.I
  let z₀ : ℂ := (1 : ℂ) + Complex.I
  have hz₀_norm : ‖Complex.digamma z₀‖ ≤ 15 := by
    have h := norm_digamma_sub_log_le (z := z₀) (by simp [z₀]) (by simp [z₀])
      (by simp [z₀])
    simpa [z₀] using h
  have hz_re : 0 < z.re := by simp [z]
  have hz₀_re : 0 < z₀.re := by simp [z₀]
  have hs1 := summable_digammaGaussTerm hz_re
  have hs0 := summable_digammaGaussTerm hz₀_re
  have hdiff : Complex.digamma z - Complex.digamma z₀ =
      ∑' k : ℕ, (digammaGaussTerm k z - digammaGaussTerm k z₀) := by
    rw [digamma_eq_gauss_tsum hz_re, digamma_eq_gauss_tsum hz₀_re,
      add_sub_add_left_eq_sub, ← hs1.tsum_sub hs0]
  have hdom : Summable (fun k : ℕ => 2 * (1 / (((k : ℝ) + 1) ^ (2 : ℕ)))) := by
    have h1 : Summable (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact (h1.congr fun k => by push_cast; rfl).mul_left 2
  have hterm_le : ∀ k : ℕ, ‖digammaGaussTerm k z - digammaGaussTerm k z₀‖ ≤
      2 * (1 / (((k : ℝ) + 1) ^ (2 : ℕ))) := by
    intro k
    have hre1 : (k : ℝ) + 1 ≤ ‖z + (k : ℂ)‖ :=
      le_trans (by simp [z]; linarith) (Complex.re_le_norm (z + (k : ℂ)))
    have hre0 : (k : ℝ) + 1 ≤ ‖z₀ + (k : ℂ)‖ :=
      le_trans (by simp [z₀]; linarith) (Complex.re_le_norm (z₀ + (k : ℂ)))
    have hne1 : z + (k : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hre1)
    have hne0 : z₀ + (k : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hre0)
    have halg : digammaGaussTerm k z - digammaGaussTerm k z₀ =
        (z - z₀) / ((z + (k : ℂ)) * (z₀ + (k : ℂ))) := by
      unfold digammaGaussTerm
      field_simp [hne1, hne0]
      ring
    have hzz₀ : ‖z - z₀‖ ≤ 2 := by
      have hw : z - z₀ = ((u - 1 : ℝ) : ℂ) * Complex.I := by dsimp [z, z₀]; push_cast; ring
      rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
    rw [halg, norm_div, norm_mul]
    calc
      ‖z - z₀‖ / (‖z + (k : ℂ)‖ * ‖z₀ + (k : ℂ)‖)
        ≤ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 1)) :=
          div_le_div₀ (by norm_num) hzz₀ (by positivity)
            (mul_le_mul hre1 hre0 (by positivity) (norm_nonneg _))
      _ = 2 * (1 / (((k : ℝ) + 1) ^ (2 : ℕ))) := by ring
  have hsum_norm : Summable (fun k : ℕ => ‖digammaGaussTerm k z - digammaGaussTerm k z₀‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hdom
  have hpart_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, (2 * (1 / (((k : ℝ) + 1) ^ (2 : ℕ)))) ≤ 4 := by
    intro N
    cases N with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add]
      have h_tele : ∀ J : ℕ, ∑ j ∈ Finset.range J, (2 * (1 / ((((j + 1 : ℕ) : ℝ) + 1) ^ (2 : ℕ)))) ≤
          2 * (1 - 1 / ((J : ℝ) + 1)) := by
        intro J
        induction J with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ]
          have hp1 : 0 < (m : ℝ) + 1 := by positivity
          have hp2 : 0 < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
          have hstep : 1 / ((((m + 1 : ℕ) : ℝ) + 1) ^ (2 : ℕ)) ≤
              1 / ((m : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
            rw [div_sub_div _ _ (ne_of_gt hp1) (ne_of_gt hp2)]
            have hnum : 1 * (((m + 1 : ℕ) : ℝ) + 1) - ((m : ℝ) + 1) * 1 = 1 := by push_cast; ring
            rw [hnum]
            exact one_div_le_one_div_of_le (mul_pos hp1 hp2) (by push_cast; nlinarith)
          linarith
      have hk := h_tele M
      have hpos_end : 0 ≤ 1 / ((M : ℝ) + 1) := by positivity
      have h0 : 2 * ((1 : ℝ) / ((1 : ℝ) ^ (2 : ℕ))) = 2 := by norm_num
      rw [h0]; linarith
  have hdiff_le : ‖Complex.digamma z - Complex.digamma z₀‖ ≤ 4 := by
    rw [hdiff]
    calc
      ‖∑' k : ℕ, (digammaGaussTerm k z - digammaGaussTerm k z₀)‖
        ≤ ∑' k : ℕ, ‖digammaGaussTerm k z - digammaGaussTerm k z₀‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, (2 * (1 / (((k : ℝ) + 1) ^ (2 : ℕ)))) := hsum_norm.tsum_le_tsum hterm_le hdom
      _ ≤ 4 := le_of_tendsto hdom.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpart_le)
  have hsplit : Complex.digamma z = (Complex.digamma z - Complex.digamma z₀) + Complex.digamma z₀ := by ring
  rw [hsplit]
  exact le_trans (norm_add_le _ _) (by linarith)

/-! ## Part 4: Riemann–von Mangoldt Contour Proof & Unconditional Zero Enumeration -/

/-- Symmetry reduction of `(rectBoundaryIntegral (logDeriv riemannXi) (-1) 2 (-t) t).im` (`0 < t`). -/
private lemma riemannXi_rect_im_eq {t : ℝ} (_ht : 0 < t)
    (h_nz_top : ∀ σ ∈ Set.Icc (-1 : ℝ) 2, riemannXi ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    (rectBoundaryIntegral (logDeriv riemannXi) (-1) 2 (-t) t).im =
      4 * (∫ y : ℝ in (0 : ℝ)..t, (logDeriv riemannXi ((2 : ℂ) + (y : ℂ) * Complex.I)).re) -
      4 * (∫ σ : ℝ in (1 / 2 : ℝ)..2, (logDeriv riemannXi ((σ : ℂ) + (t : ℂ) * Complex.I)).im) := by
  let F : ℂ → ℂ := logDeriv riemannXi
  have hF_diff_at : ∀ z : ℂ, riemannXi z ≠ 0 → ContinuousAt F z := by
    intro z hnz
    exact (differentiable_riemannXi.deriv.continuous.continuousAt.div
      differentiable_riemannXi.continuous.continuousAt hnz)
  have h_nz_bot : ∀ σ ∈ Set.Icc (-1 : ℝ) 2, riemannXi ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro σ hσ
    have hc : (σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = conj ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [hc, riemannXi_conj]
    exact fun hc0 => h_nz_top σ hσ (by simpa using congrArg conj hc0)
  have hc_top : ContinuousOn (fun σ : ℝ => F ((σ : ℂ) + (t : ℂ) * Complex.I)) (Set.Icc (-1 : ℝ) 2) := by
    intro σ hσ
    have hmap : Continuous (fun u : ℝ => (u : ℂ) + (t : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.add continuous_const
    exact (ContinuousAt.comp (f := fun u : ℝ => (u : ℂ) + (t : ℂ) * Complex.I) (g := F)
      (hF_diff_at _ (h_nz_top σ hσ)) hmap.continuousAt).continuousWithinAt
  have hc_right : Continuous (fun y : ℝ => F ((2 : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hmap : Continuous (fun v : ℝ => (2 : ℂ) + (v : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact ContinuousAt.comp (f := fun v : ℝ => (2 : ℂ) + (v : ℂ) * Complex.I) (g := F)
      (hF_diff_at _ (riemannXi_ne_zero_of_one_le_re (by simp))) hmap.continuousAt
  -- Relate bottom to top and left to right!
  have hbot_eq : ∀ σ : ℝ, F ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
      conj (F ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro σ
    have hc : (σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = conj ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    dsimp only [F]; rw [hc, logDeriv_riemannXi_conj]
  have hleft_eq : ∀ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * Complex.I) =
      -conj (F ((2 : ℂ) + (y : ℂ) * Complex.I)) := by
    intro y
    have hc : (-1 : ℂ) + (y : ℂ) * Complex.I = 1 - conj ((2 : ℂ) + (y : ℂ) * Complex.I) := by
      (apply Complex.ext <;> simp); ring
    dsimp only [F]; rw [hc, logDeriv_riemannXi_one_sub, logDeriv_riemannXi_conj]
  -- Pull `.im` inside the 4 interval integrals via `Complex.imCLM.intervalIntegral_comp_comm`!
  unfold rectBoundaryIntegral
  change ((∫ x : ℝ in (-1 : ℝ)..2, F ((x : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) -
    (∫ x : ℝ in (-1 : ℝ)..2, F ((x : ℂ) + (t : ℂ) * Complex.I)) +
    Complex.I * (∫ y : ℝ in (-t : ℝ)..t, F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I * (∫ y : ℝ in (-t : ℝ)..t, F ((-1 : ℂ) + (y : ℂ) * Complex.I))).im = _
  simp_rw [hbot_eq, hleft_eq]
  have hi_top : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (t : ℂ) * Complex.I)) volume (-1) 2 :=
    hc_top.intervalIntegrable_of_Icc (by norm_num)
  have hi_bot : IntervalIntegrable (fun x : ℝ => conj (F ((x : ℂ) + (t : ℂ) * Complex.I))) volume (-1) 2 :=
    (Complex.continuous_conj.comp_continuousOn hc_top).intervalIntegrable_of_Icc (by norm_num)
  have hi_r : IntervalIntegrable (fun y : ℝ => F ((2 : ℂ) + (y : ℂ) * Complex.I)) volume (-t) t :=
    hc_right.intervalIntegrable (-t) t
  have hi_l : IntervalIntegrable (fun y : ℝ => -conj (F ((2 : ℂ) + (y : ℂ) * Complex.I))) volume (-t) t :=
    (continuous_neg.comp (Complex.continuous_conj.comp hc_right)).intervalIntegrable (-t) t
  have him_eq : ((∫ x : ℝ in (-1 : ℝ)..2, conj (F ((x : ℂ) + (t : ℂ) * Complex.I))) -
      (∫ x : ℝ in (-1 : ℝ)..2, F ((x : ℂ) + (t : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in (-t : ℝ)..t, F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in (-t : ℝ)..t, -conj (F ((2 : ℂ) + (y : ℂ) * Complex.I)))).im =
      (∫ x : ℝ in (-1 : ℝ)..2, conj (F ((x : ℂ) + (t : ℂ) * Complex.I))).im -
      (∫ x : ℝ in (-1 : ℝ)..2, F ((x : ℂ) + (t : ℂ) * Complex.I)).im +
      (∫ y : ℝ in (-t : ℝ)..t, F ((2 : ℂ) + (y : ℂ) * Complex.I)).re -
      (∫ y : ℝ in (-t : ℝ)..t, -conj (F ((2 : ℂ) + (y : ℂ) * Complex.I))).re := by simp
  have him_bot := (Complex.imCLM.intervalIntegral_comp_comm hi_bot).symm
  have him_top := (Complex.imCLM.intervalIntegral_comp_comm hi_top).symm
  have hre_r := (Complex.reCLM.intervalIntegral_comp_comm hi_r).symm
  have hre_l := (Complex.reCLM.intervalIntegral_comp_comm hi_l).symm
  dsimp [Complex.imCLM, Complex.reCLM] at him_bot him_top hre_r hre_l
  rw [him_eq, him_bot, him_top, hre_r, hre_l,
    intervalIntegral.integral_neg, intervalIntegral.integral_neg]
  -- Fold vertical integral `∫_{-t}^t g(y) dy = 2 * ∫_0^t g(y) dy` (evenness)!
  have hvert_even : (∫ y : ℝ in (-t : ℝ)..t, (F ((2 : ℂ) + (y : ℂ) * Complex.I)).re) =
      2 * (∫ y : ℝ in (0 : ℝ)..t, (F ((2 : ℂ) + (y : ℂ) * Complex.I)).re) := by
    let gr : ℝ → ℝ := fun y => (F ((2 : ℂ) + (y : ℂ) * Complex.I)).re
    have hgr_cont : Continuous gr := Complex.continuous_re.comp hc_right
    have hgr_even : ∀ y : ℝ, gr (-y) = gr y := by
      intro y
      dsimp only [gr, F]
      have hc : (2 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I = conj ((2 : ℂ) + (y : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp
      rw [hc, logDeriv_riemannXi_conj, Complex.conj_re]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hgr_cont.intervalIntegrable (-t) 0) (hgr_cont.intervalIntegrable 0 t)]
    have hneg := intervalIntegral.integral_comp_neg gr (a := 0) (b := t)
    simp only [neg_zero, hgr_even] at hneg
    dsimp only [gr] at hneg
    linarith [hneg]
  -- Fold horizontal integral `∫_{-1}^2 h(x) dx = 2 * ∫_{1/2}^2 h(x) dx` (`1 - x` reflection)!
  have hhoriz_sym : (∫ x : ℝ in (-1 : ℝ)..2, (F ((x : ℂ) + (t : ℂ) * Complex.I)).im) =
      2 * (∫ σ : ℝ in (1 / 2 : ℝ)..2, (F ((σ : ℂ) + (t : ℂ) * Complex.I)).im) := by
    let hh : ℝ → ℝ := fun x => (F ((x : ℂ) + (t : ℂ) * Complex.I)).im
    have hhh_cont : ContinuousOn hh (Set.Icc (-1 : ℝ) 2) := Complex.continuous_im.comp_continuousOn hc_top
    have hi1 : IntervalIntegrable hh volume (-1) (1 / 2) :=
      (hhh_cont.mono (Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable hh volume (1 / 2) 2 :=
      (hhh_cont.mono (Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hrefl : ∀ u : ℝ, hh (1 - u) = hh u := by
      intro u
      dsimp only [hh, F]
      have hc : ((1 - u : ℝ) : ℂ) + (t : ℂ) * Complex.I =
          1 - conj ((u : ℂ) + (t : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp
      rw [hc, logDeriv_riemannXi_one_sub, logDeriv_riemannXi_conj, Complex.neg_im, Complex.conj_im, neg_neg]
    have hsub := intervalIntegral.integral_comp_sub_left hh (1 : ℝ) (a := (1 / 2 : ℝ)) (b := 2)
    have ha1 : (1 : ℝ) - 2 = -1 := by norm_num
    have hb1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [ha1, hb1] at hsub
    simp_rw [hrefl] at hsub
    dsimp only [hh] at hsub
    linarith [hsub]
  linarith [hvert_even, hhoriz_sym]

/-- **Riemann–von Mangoldt Zero-Counting Asymptotic (`riemann_von_mangoldt_asymptotic`)**:
For all `20 ≤ T`, `|(zetaCountUpTo T : ℝ) - (T / (2 * Real.pi)) * Real.log T| ≤
16 * T + 1400 * Real.log T`. -/
theorem riemann_von_mangoldt_asymptotic {T : ℝ} (hT : 20 ≤ T) :
    |(zetaCountUpTo T : ℝ) - (T / (2 * Real.pi)) * Real.log T| ≤
      16 * T + 1400 * Real.log T := by
  obtain ⟨t, ht_icc, h_nz_zeta, _, h_backlund⟩ :=
    exists_good_ordinate_in_Icc (by linarith : 15 ≤ T)
  have ht_ge20 : 20 ≤ t := le_trans hT ht_icc.1
  have ht_pos : 0 < t := by linarith
  have hlogT_gt2 : 2 < Real.log T := by
    have he2 : Real.exp 2 < 20 := by
      have h3 : (Real.exp 1) ^ (2 : ℕ) < (3 : ℝ) ^ (2 : ℕ) :=
        pow_lt_pow_left₀ Real.exp_one_lt_three (le_of_lt (Real.exp_pos 1)) (by norm_num)
      have hrw : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hrw] at h3; norm_num at h3; linarith
    have hl := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le he2 hT)
    rwa [Real.log_exp] at hl
  have hlogt_le : Real.log t ≤ Real.log T + 1 := by
    have ht_le : t ≤ 2 * T := by linarith [ht_icc.2]
    have hl := Real.log_le_log ht_pos ht_le
    rw [Real.log_mul (by norm_num) (by linarith)] at hl
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    linarith
  -- 1. Nonvanishing of `riemannXi` on all 4 edges of `[-1, 2] × [-t, t]`!
  have h_nz_top : ∀ σ ∈ Set.Icc (-1 : ℝ) 2, riemannXi ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro σ hσ h0
    have hnt := riemannXi_eq_zero_iff_nontrivial.mp h0
    exact h_nz_zeta σ ⟨hσ.1, by linarith [hσ.2]⟩ hnt.1
  have h_nz_bot : ∀ σ ∈ Set.Icc (-1 : ℝ) 2, riemannXi ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro σ hσ
    have hc : (σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = conj ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [hc, riemannXi_conj]
    exact fun hc0 => h_nz_top σ hσ (by simpa using congrArg conj hc0)
  -- 2. Apply `rect_weighted_argument_principle` (`g = 1`) on `[-1, 2] × [-t, t]`!
  let Z_pos := zetaZeroSetUpTo t
  let Z_neg := Z_pos.image conj
  have hdisj : Disjoint Z_pos Z_neg := by
    rw [Finset.disjoint_left]
    intro ρ hpos hneg
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hneg
    have h1 := (mem_zetaZeroSetUpTo.mp hpos).2.1
    have h2 := (mem_zetaZeroSetUpTo.mp hq).2.1
    simp at h1
    linarith
  let Z := Z_pos ∪ Z_neg
  have hZ_in : ∀ ρ ∈ Z, (-1 : ℝ) < ρ.re ∧ ρ.re < 2 ∧ -t < ρ.im ∧ ρ.im < t := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with hp | hn
    · obtain ⟨hnt, him0, him_le⟩ := mem_zetaZeroSetUpTo.mp hp
      obtain ⟨hre0, hre1⟩ := nontrivialZero_re_mem_Ioo hnt
      have him_ne_t : ρ.im ≠ t := fun heq => by
        have h_eq_c : ρ = (ρ.re : ℂ) + (t : ℂ) * Complex.I := by
          rw [← heq]; exact (Complex.re_add_im ρ).symm
        rw [h_eq_c] at hnt
        exact h_nz_zeta ρ.re ⟨by linarith, by linarith⟩ hnt.1
      exact ⟨by linarith, by linarith, by linarith, lt_of_le_of_ne him_le him_ne_t⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hnt, him0, him_le⟩ := mem_zetaZeroSetUpTo.mp hq
      obtain ⟨hre0, hre1⟩ := nontrivialZero_re_mem_Ioo hnt
      have him_ne_t : q.im ≠ t := fun heq => by
        have h_eq_c : q = (q.re : ℂ) + (t : ℂ) * Complex.I := by
          rw [← heq]; exact (Complex.re_add_im q).symm
        rw [h_eq_c] at hnt
        exact h_nz_zeta q.re ⟨by linarith, by linarith⟩ hnt.1
      have hlt : q.im < t := lt_of_le_of_ne him_le him_ne_t
      simp only [Complex.conj_re, Complex.conj_im]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hZ_all : ∀ z : ℂ, (-1 : ℝ) ≤ z.re → z.re ≤ 2 → -t ≤ z.im → z.im ≤ t →
      riemannXi z = 0 → z ∈ Z := by
    intro z _ _ hzim_lo hzim_hi hxi0
    have hnt := riemannXi_eq_zero_iff_nontrivial.mp hxi0
    have habs := nontrivialZero_abs_im_gt_three_halves hnt
    rcases lt_trichotomy 0 z.im with hpos | hzero | hneg
    · exact Finset.mem_union_left _ (mem_zetaZeroSetUpTo.mpr ⟨hnt, hpos, hzim_hi⟩)
    · rw [← hzero, abs_zero] at habs; linarith
    · have hcz_nt : IsNontrivialZetaZero (conj z) := by
        refine riemannXi_eq_zero_iff_nontrivial.mp ?_
        rw [riemannXi_conj, hxi0, map_zero]
      have hcz_mem : conj z ∈ Z_pos :=
        mem_zetaZeroSetUpTo.mpr ⟨hcz_nt, by simp; linarith, by simp; linarith⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨conj z, hcz_mem, Complex.conj_conj z⟩)
  have hap := rect_weighted_argument_principle differentiable_riemannXi (differentiable_const 1)
    (by norm_num : (-1 : ℝ) < 2) (by linarith : -t < t) (z₀ := 0) (by simp)
    h_nz_bot h_nz_top
    (fun y _ => riemannXi_ne_zero_of_re_nonpos (by simp))
    (fun y _ => riemannXi_ne_zero_of_one_le_re (by simp))
    hZ_in hZ_all
  simp only [mul_one] at hap
  have hZ_sum : (∑ ρ ∈ Z, (analyticOrderNatAt riemannXi ρ : ℂ)) =
      2 * (zetaCountUpTo t : ℂ) := by
    dsimp [Z]
    rw [Finset.sum_union hdisj]
    have hneg_sum : (∑ ρ ∈ Z_neg, (analyticOrderNatAt riemannXi ρ : ℂ)) =
        ∑ ρ ∈ Z_pos, (analyticOrderNatAt riemannXi ρ : ℂ) := by
      dsimp [Z_neg]
      rw [Finset.sum_image fun x _ y _ hxy => by simpa using congrArg conj hxy]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [analyticOrderNatAt_riemannXi_conj]
    have hpos_sum : (∑ ρ ∈ Z_pos, (analyticOrderNatAt riemannXi ρ : ℂ)) =
        (zetaCountUpTo t : ℂ) := by
      unfold zetaCountUpTo
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      obtain ⟨hnt, _, _⟩ := mem_zetaZeroSetUpTo.mp hρ
      obtain ⟨hre0, _⟩ := nontrivialZero_re_mem_Ioo hnt
      rw [analyticOrderNatAt_riemannXi_eq_zetaZeroMult hre0 hnt.2.2]
    rw [hneg_sum, hpos_sum]; ring
  rw [hZ_sum] at hap
  have hap_im : (rectBoundaryIntegral (logDeriv riemannXi) (-1) 2 (-t) t).im =
      4 * Real.pi * (zetaCountUpTo t : ℝ) := by
    have h := congrArg Complex.im hap
    have hrhs : (2 * (Real.pi : ℂ) * Complex.I * (2 * (zetaCountUpTo t : ℂ))).im =
        4 * Real.pi * (zetaCountUpTo t : ℝ) := by
      have hcast : 2 * (Real.pi : ℂ) * Complex.I * (2 * (zetaCountUpTo t : ℂ)) =
          ((4 * Real.pi * (zetaCountUpTo t : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hcast]; simp
    rwa [hrhs] at h
  have hsym_eq := riemannXi_rect_im_eq ht_pos h_nz_top
  rw [hap_im] at hsym_eq
  -- 3. Evaluate `∫_0^t (logDeriv riemannXi (2 + y * I)).re dy = (1/2) * t * log t + O(t)`!
  let Fv : ℝ → ℝ := fun y => (logDeriv riemannXi ((2 : ℂ) + (y : ℂ) * Complex.I)).re
  have hFv_cont : Continuous Fv := by
    refine Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun y => ?_)
    have hmap : Continuous (fun v : ℝ => (2 : ℂ) + (v : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact ContinuousAt.comp (f := fun v : ℝ => (2 : ℂ) + (v : ℂ) * Complex.I) (g := logDeriv riemannXi)
      (differentiable_riemannXi.deriv.continuous.continuousAt.div
        differentiable_riemannXi.continuous.continuousAt
        (riemannXi_ne_zero_of_one_le_re (by simp))) hmap.continuousAt
  have hlogpi : |Real.log Real.pi| ≤ 2 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
    have hpi_e2 : Real.pi ≤ Real.exp 2 := by
      have he2 : (4 : ℝ) ≤ (Real.exp 1) ^ (2 : ℕ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num]
        exact pow_le_pow_left₀ zero_le_two (le_of_lt Real.exp_one_gt_two) 2
      have hrw : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith [Real.pi_le_four, he2, hrw]
    exact (Real.log_le_iff_le_exp Real.pi_pos).mpr hpi_e2
  have hFv_exp : ∀ y : ℝ, logDeriv riemannXi ((2 : ℂ) + (y : ℂ) * Complex.I) =
      1 / ((2 : ℂ) + (y : ℂ) * Complex.I) + 1 / ((1 : ℂ) + (y : ℂ) * Complex.I) -
        (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
        (1 / 2 : ℂ) * Complex.digamma ((1 : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) +
        logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) := by
    intro y
    have hs1 : (2 : ℂ) + (y : ℂ) * Complex.I ≠ 1 := by
      intro h; have : (((2 : ℂ) + (y : ℂ) * Complex.I)).re = 1 := by rw [h]; simp
      simp at this
    rw [logDeriv_riemannXi_eq (by simp) hs1
      (riemannZeta_ne_zero_of_one_le_re (by simp))]
    have hsub1 : (2 : ℂ) + (y : ℂ) * Complex.I - 1 = (1 : ℂ) + (y : ℂ) * Complex.I := by ring
    have hdiv2 : ((2 : ℂ) + (y : ℂ) * Complex.I) / 2 =
        (1 : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hsub1, hdiv2]
  have hFv_02 : |∫ y : ℝ in (0 : ℝ)..2, Fv y| ≤ 50 := by
    have hpt : ∀ y ∈ Set.uIoc (0 : ℝ) 2, ‖Fv y‖ ≤ 25 := by
      intro y hy
      rw [Set.uIoc_of_le zero_le_two] at hy
      rw [Real.norm_eq_abs]
      refine le_trans (Complex.abs_re_le_norm _) ?_
      rw [hFv_exp y]
      have b1 : ‖1 / ((2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 1 := by
        rw [one_div, norm_inv]
        exact inv_le_one_of_one_le₀ (le_trans (by norm_num : (1 : ℝ) ≤ 2)
          (by simpa using Complex.re_le_norm ((2 : ℂ) + (y : ℂ) * Complex.I)))
      have b2 : ‖1 / ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 1 := by
        rw [one_div, norm_inv]
        exact inv_le_one_of_one_le₀ (by simpa using Complex.re_le_norm ((1 : ℂ) + (y : ℂ) * Complex.I))
      have b3 : ‖(1 / 2 : ℂ) * (Real.log Real.pi : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        linarith
      have b4 : ‖(1 / 2 : ℂ) * Complex.digamma ((1 : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ 10 := by
        rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
        have hd := norm_digamma_one_add_im_le (u := y / 2) (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        linarith
      have b5 : ‖logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 12 :=
        norm_logDeriv_riemannZeta_le_of_two_le_re (by simp)
      have t1 := norm_add_le (1 / ((2 : ℂ) + (y : ℂ) * Complex.I) + 1 / ((1 : ℂ) + (y : ℂ) * Complex.I) -
        (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
        (1 / 2 : ℂ) * Complex.digamma ((1 : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I))
        (logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I))
      have t2 := norm_add_le (1 / ((2 : ℂ) + (y : ℂ) * Complex.I) + 1 / ((1 : ℂ) + (y : ℂ) * Complex.I) -
        (1 / 2 : ℂ) * (Real.log Real.pi : ℂ))
        ((1 / 2 : ℂ) * Complex.digamma ((1 : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I))
      have t3 := norm_sub_le (1 / ((2 : ℂ) + (y : ℂ) * Complex.I) + 1 / ((1 : ℂ) + (y : ℂ) * Complex.I))
        ((1 / 2 : ℂ) * (Real.log Real.pi : ℂ))
      have t4 := norm_add_le (1 / ((2 : ℂ) + (y : ℂ) * Complex.I)) (1 / ((1 : ℂ) + (y : ℂ) * Complex.I))
      linarith
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hb
    norm_num at hb
    exact hb
  have hFv_2t : |(∫ y : ℝ in (2 : ℝ)..t, Fv y) - (1 / 2 : ℝ) * t * Real.log t| ≤ 26 * t := by
    have hlog_int : (∫ y : ℝ in (2 : ℝ)..t, (1 / 2 : ℝ) * Real.log y) =
        (1 / 2 : ℝ) * (t * Real.log t - t - (2 * Real.log 2 - 2)) := by
      let G : ℝ → ℝ := fun y => (1 / 2 : ℝ) * (y * Real.log y - y)
      have hG : ∀ y ∈ Set.uIcc (2 : ℝ) t, HasDerivAt G ((1 / 2 : ℝ) * Real.log y) y := by
        intro y hy
        rw [Set.uIcc_of_le (by linarith)] at hy
        have hy_pos : 0 < y := by linarith [hy.1]
        have hd : HasDerivAt (fun u : ℝ => u * Real.log u - u) (1 * Real.log y + y * y⁻¹ - 1) y :=
          ((hasDerivAt_id y).mul (Real.hasDerivAt_log (ne_of_gt hy_pos))).sub (hasDerivAt_id y)
        refine (hd.const_mul (1 / 2 : ℝ)).congr_deriv ?_
        field_simp [ne_of_gt hy_pos]; ring
      have hcont_log : ContinuousOn (fun y : ℝ => (1 / 2 : ℝ) * Real.log y) (Set.uIcc (2 : ℝ) t) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact continuousOn_const.mul (Real.continuousOn_log.mono fun y hy => ne_of_gt (by linarith [hy.1]))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont_log.intervalIntegrable)]
      dsimp [G]; ring
    have hdiff_2t : |∫ y : ℝ in (2 : ℝ)..t, (Fv y - (1 / 2 : ℝ) * Real.log y)| ≤ 24 * t := by
      have hpt : ∀ y ∈ Set.uIoc (2 : ℝ) t, ‖Fv y - (1 / 2 : ℝ) * Real.log y‖ ≤ 24 := by
        intro y hy
        rw [Set.uIoc_of_le (by linarith)] at hy
        rw [Real.norm_eq_abs]
        have hc_eq : Fv y - (1 / 2 : ℝ) * Real.log y =
            (logDeriv riemannXi ((2 : ℂ) + (y : ℂ) * Complex.I) -
              (1 / 2 : ℂ) * (Real.log y : ℂ)).re := by
          dsimp [Fv]; simp
        rw [hc_eq]
        refine le_trans (Complex.abs_re_le_norm _) ?_
        rw [hFv_exp y]
        have hrew : 1 / ((2 : ℂ) + (y : ℂ) * Complex.I) + 1 / ((1 : ℂ) + (y : ℂ) * Complex.I) -
            (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
            (1 / 2 : ℂ) * Complex.digamma ((1 : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) +
            logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) -
            (1 / 2 : ℂ) * (Real.log y : ℂ) =
            1 / ((2 : ℂ) + (y : ℂ) * Complex.I) + 1 / ((1 : ℂ) + (y : ℂ) * Complex.I) -
            (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
            (1 / 2 : ℂ) * (Complex.digamma ((1 : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) -
              (Real.log (y / 2) : ℂ)) -
            (1 / 2 : ℂ) * (Real.log 2 : ℂ) +
            logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I) := by
          have hl : Real.log (y / 2) = Real.log y - Real.log 2 :=
            Real.log_div (by linarith [hy.1]) (by norm_num)
          rw [hl]; push_cast; ring
        rw [hrew]
        have b1 : ‖1 / ((2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 1 := by
          rw [one_div, norm_inv]
          exact inv_le_one_of_one_le₀ (le_trans (by norm_num : (1 : ℝ) ≤ 2)
            (by simpa using Complex.re_le_norm ((2 : ℂ) + (y : ℂ) * Complex.I)))
        have b2 : ‖1 / ((1 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 1 := by
          rw [one_div, norm_inv]
          exact inv_le_one_of_one_le₀ (by simpa using Complex.re_le_norm ((1 : ℂ) + (y : ℂ) * Complex.I))
        have b3 : ‖(1 / 2 : ℂ) * (Real.log Real.pi : ℂ)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
          linarith
        have b4 : ‖(1 / 2 : ℂ) * (Complex.digamma ((1 : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) -
            (Real.log (y / 2) : ℂ))‖ ≤ 8 := by
          rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
          have hd := norm_digamma_sub_log_le
            (z := (1 : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)
            (by simp) (by simp) (by simp; rw [abs_of_pos (by linarith [hy.1])]; linarith [hy.1])
          simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add,
            abs_of_pos (show 0 < y / 2 by linarith [hy.1])] at hd
          linarith
        have b4b : ‖(1 / 2 : ℂ) * (Real.log 2 : ℂ)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg one_le_two)]
          linarith [Real.log_le_sub_one_of_pos zero_lt_two]
        have b5 : ‖logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 12 :=
          norm_logDeriv_riemannZeta_le_of_two_le_re (by simp)
        have t1 := norm_add_le
          (1 / ((2 : ℂ) + (y : ℂ) * Complex.I) + 1 / ((1 : ℂ) + (y : ℂ) * Complex.I) -
            (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
            (1 / 2 : ℂ) * (Complex.digamma ((1 : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) -
              (Real.log (y / 2) : ℂ)) -
            (1 / 2 : ℂ) * (Real.log 2 : ℂ))
          (logDeriv riemannZeta ((2 : ℂ) + (y : ℂ) * Complex.I))
        have t2 := norm_sub_le
          (1 / ((2 : ℂ) + (y : ℂ) * Complex.I) + 1 / ((1 : ℂ) + (y : ℂ) * Complex.I) -
            (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
            (1 / 2 : ℂ) * (Complex.digamma ((1 : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) -
              (Real.log (y / 2) : ℂ)))
          ((1 / 2 : ℂ) * (Real.log 2 : ℂ))
        have t3 := norm_add_le
          (1 / ((2 : ℂ) + (y : ℂ) * Complex.I) + 1 / ((1 : ℂ) + (y : ℂ) * Complex.I) -
            (1 / 2 : ℂ) * (Real.log Real.pi : ℂ))
          ((1 / 2 : ℂ) * (Complex.digamma ((1 : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) -
              (Real.log (y / 2) : ℂ)))
        have t4 := norm_sub_le
          (1 / ((2 : ℂ) + (y : ℂ) * Complex.I) + 1 / ((1 : ℂ) + (y : ℂ) * Complex.I))
          ((1 / 2 : ℂ) * (Real.log Real.pi : ℂ))
        have t5 := norm_add_le
          (1 / ((2 : ℂ) + (y : ℂ) * Complex.I)) (1 / ((1 : ℂ) + (y : ℂ) * Complex.I))
        linarith
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t - 2)] at hb
      linarith
    have hi_log : IntervalIntegrable (fun y : ℝ => (1 / 2 : ℝ) * Real.log y) volume 2 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      exact continuousOn_const.mul (Real.continuousOn_log.mono fun y hy => ne_of_gt (by linarith [hy.1]))
    have hint_sub := intervalIntegral.integral_sub (hFv_cont.intervalIntegrable 2 t) hi_log
    rw [hint_sub, hlog_int] at hdiff_2t
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have hrem : |(1 / 2 : ℝ) * (t * Real.log t - t - (2 * Real.log 2 - 2)) -
        (1 / 2 : ℝ) * t * Real.log t| ≤ 2 * t := by
      have hrw : (1 / 2 : ℝ) * (t * Real.log t - t - (2 * Real.log 2 - 2)) -
          (1 / 2 : ℝ) * t * Real.log t = -(1 / 2 : ℝ) * t - Real.log 2 + 1 := by ring
      rw [hrw]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsplit : (∫ y : ℝ in (2 : ℝ)..t, Fv y) - (1 / 2 : ℝ) * t * Real.log t =
        ((∫ y : ℝ in (2 : ℝ)..t, Fv y) -
          (1 / 2 : ℝ) * (t * Real.log t - t - (2 * Real.log 2 - 2))) +
        ((1 / 2 : ℝ) * (t * Real.log t - t - (2 * Real.log 2 - 2)) -
          (1 / 2 : ℝ) * t * Real.log t) := by ring
    rw [hsplit]
    exact le_trans (abs_add_le _ _) (by linarith)
  have hFv_0t : |(∫ y : ℝ in (0 : ℝ)..t, Fv y) - (1 / 2 : ℝ) * t * Real.log t| ≤ 29 * t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hFv_cont.intervalIntegrable 0 2) (hFv_cont.intervalIntegrable 2 t)]
    have hsplit : ((∫ y : ℝ in (0 : ℝ)..2, Fv y) + ∫ y : ℝ in (2 : ℝ)..t, Fv y) -
        (1 / 2 : ℝ) * t * Real.log t =
        (∫ y : ℝ in (0 : ℝ)..2, Fv y) +
          ((∫ y : ℝ in (2 : ℝ)..t, Fv y) - (1 / 2 : ℝ) * t * Real.log t) := by ring
    rw [hsplit]
    exact le_trans (abs_add_le _ _) (by linarith [hFv_02, hFv_2t, ht_ge20])
  -- 4. Bound the horizontal term `|∫_{1/2}^2 (logDeriv riemannXi (σ + t * I)).im dσ| ≤ 2100 * Real.log T`!
  have hFh_bound : |∫ σ : ℝ in (1 / 2 : ℝ)..2,
      (logDeriv riemannXi ((σ : ℂ) + (t : ℂ) * Complex.I)).im| ≤ 2100 * Real.log T := by
    let preIm : ℝ → ℝ := fun σ =>
      (1 / ((σ : ℂ) + (t : ℂ) * Complex.I) + 1 / ((σ : ℂ) + (t : ℂ) * Complex.I - 1) -
        (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
        (1 / 2 : ℂ) * Complex.digamma (((σ : ℂ) + (t : ℂ) * Complex.I) / 2)).im
    let zIm : ℝ → ℝ := fun σ => (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).im
    have hpt_eq : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) 2,
        (logDeriv riemannXi ((σ : ℂ) + (t : ℂ) * Complex.I)).im = preIm σ + zIm σ := by
      intro σ hσ
      rw [Set.uIcc_of_le (by norm_num)] at hσ
      have hs1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
        have : (((σ : ℂ) + (t : ℂ) * Complex.I)).im = 0 := by rw [h]; simp
        simp at this; linarith
      rw [logDeriv_riemannXi_eq (by simp; linarith [hσ.1]) hs1
        (h_nz_zeta σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)]
      dsimp [preIm, zIm]
    have hcont_xi : ContinuousOn (fun σ : ℝ =>
        (logDeriv riemannXi ((σ : ℂ) + (t : ℂ) * Complex.I)).im) (Set.Icc (1 / 2 : ℝ) 2) := by
      intro σ hσ
      have hmap : Continuous (fun u : ℝ => (u : ℂ) + (t : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      have hc := ContinuousAt.comp (f := fun u : ℝ => (u : ℂ) + (t : ℂ) * Complex.I)
        (g := logDeriv riemannXi)
        (differentiable_riemannXi.deriv.continuous.continuousAt.div
          differentiable_riemannXi.continuous.continuousAt
          (h_nz_top σ ⟨by linarith [hσ.1], hσ.2⟩)) hmap.continuousAt
      exact (Complex.continuous_im.continuousAt.comp hc).continuousWithinAt
    have hcont_z : ContinuousOn zIm (Set.Icc (1 / 2 : ℝ) 2) := by
      intro σ hσ
      let seg : ℝ → ℂ := fun u => (u : ℂ) + (t : ℂ) * Complex.I
      have hseg : Continuous seg := Complex.continuous_ofReal.add continuous_const
      have hs1 : seg σ ≠ 1 := fun h => by
        have : (seg σ).im = 0 := by rw [h]; simp
        simp [seg] at this; linarith
      have han := analyticOn_riemannZeta (seg σ) hs1
      have hc := ContinuousAt.comp (f := seg) (g := logDeriv riemannZeta)
        (han.deriv.continuousAt.div han.continuousAt
          (h_nz_zeta σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)) hseg.continuousAt
      exact (Complex.continuous_im.continuousAt.comp hc).continuousWithinAt
    have hcont_pre : ContinuousOn preIm (Set.Icc (1 / 2 : ℝ) 2) := by
      have heq : Set.EqOn (fun σ : ℝ => (logDeriv riemannXi ((σ : ℂ) + (t : ℂ) * Complex.I)).im - zIm σ)
          preIm (Set.Icc (1 / 2 : ℝ) 2) := fun σ hσ => by
        have h := hpt_eq σ (by rwa [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)])
        dsimp only; linarith
      exact (hcont_xi.sub hcont_z).congr heq.symm
    rw [intervalIntegral.integral_congr hpt_eq,
      intervalIntegral.integral_add (hcont_pre.intervalIntegrable_of_Icc (by norm_num))
        (hcont_z.intervalIntegrable_of_Icc (by norm_num))]
    have hpre_int : |∫ σ : ℝ in (1 / 2 : ℝ)..2, preIm σ| ≤ 100 * Real.log T := by
      have hpt : ∀ σ ∈ Set.uIoc (1 / 2 : ℝ) 2, ‖preIm σ‖ ≤ 20 * Real.log T := by
        intro σ hσ
        rw [Set.uIoc_of_le (by norm_num)] at hσ
        rw [Real.norm_eq_abs]
        refine le_trans (Complex.abs_im_le_norm _) ?_
        have b1 : ‖1 / ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 := by
          rw [one_div, norm_inv]
          have him : t ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
            simpa [abs_of_pos ht_pos] using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
          exact inv_le_one_of_one_le₀ (by linarith)
        have b2 : ‖1 / ((σ : ℂ) + (t : ℂ) * Complex.I - 1)‖ ≤ 1 := by
          rw [one_div, norm_inv]
          have him : t ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I - 1‖ := by
            simpa [abs_of_pos ht_pos] using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I - 1)
          exact inv_le_one_of_one_le₀ (by linarith)
        have b3 : ‖(1 / 2 : ℂ) * (Real.log Real.pi : ℂ)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
          linarith
        have b4 : ‖(1 / 2 : ℂ) * Complex.digamma (((σ : ℂ) + (t : ℂ) * Complex.I) / 2)‖ ≤
            Real.log T + 10 := by
          rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
          have hw : (((σ : ℂ) + (t : ℂ) * Complex.I) / 2) =
              ((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hw]
          have hd := norm_digamma_le (z := ((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)
            (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2])
            (by simp; rw [abs_of_pos (by linarith)]; linarith)
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
            abs_of_pos (show 0 < t / 2 by linarith)] at hd
          have hlog_half : Real.log (t / 2 + 2) ≤ Real.log t :=
            Real.log_le_log (by linarith) (by linarith)
          linarith [hlogt_le]
        have t1 := norm_add_le
          (1 / ((σ : ℂ) + (t : ℂ) * Complex.I) + 1 / ((σ : ℂ) + (t : ℂ) * Complex.I - 1) -
            (1 / 2 : ℂ) * (Real.log Real.pi : ℂ))
          ((1 / 2 : ℂ) * Complex.digamma (((σ : ℂ) + (t : ℂ) * Complex.I) / 2))
        have t2 := norm_sub_le
          (1 / ((σ : ℂ) + (t : ℂ) * Complex.I) + 1 / ((σ : ℂ) + (t : ℂ) * Complex.I - 1))
          ((1 / 2 : ℂ) * (Real.log Real.pi : ℂ))
        have t3 := norm_add_le
          (1 / ((σ : ℂ) + (t : ℂ) * Complex.I)) (1 / ((σ : ℂ) + (t : ℂ) * Complex.I - 1))
        linarith [hlogT_gt2]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs] at hb
      norm_num at hb
      linarith [hlogT_gt2]
    exact le_trans (abs_add_le _ _) (by linarith [hpre_int, h_backlund])
  -- 5. Combine `4 * π * N(t)` with `N(t) - N(T)` and `t * log t - T * log T`!
  have hNt_err : |4 * Real.pi * (zetaCountUpTo t : ℝ) - 2 * t * Real.log t| ≤
      116 * t + 8400 * Real.log T := by
    have h1 : 4 * Real.pi * (zetaCountUpTo t : ℝ) - 2 * t * Real.log t =
        4 * ((∫ y : ℝ in (0 : ℝ)..t, Fv y) - (1 / 2 : ℝ) * t * Real.log t) -
        4 * (∫ σ : ℝ in (1 / 2 : ℝ)..2, (logDeriv riemannXi ((σ : ℂ) + (t : ℂ) * Complex.I)).im) := by
      dsimp [Fv] at hFv_0t ⊢
      linarith [hsym_eq]
    rw [h1]
    have htri := abs_sub (4 * ((∫ y : ℝ in (0 : ℝ)..t, Fv y) - (1 / 2 : ℝ) * t * Real.log t))
      (4 * (∫ σ : ℝ in (1 / 2 : ℝ)..2, (logDeriv riemannXi ((σ : ℂ) + (t : ℂ) * Complex.I)).im))
    rw [abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num] at htri
    linarith [hFv_0t, hFh_bound]
  have hNt_div : |(zetaCountUpTo t : ℝ) - (t / (2 * Real.pi)) * Real.log t| ≤
      15.5 * T + 1060 * Real.log T := by
    have h4pi : (8 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
    have hdiv := div_le_div_of_nonneg_right hNt_err (by positivity : 0 ≤ 4 * Real.pi)
    have hlhs : |4 * Real.pi * (zetaCountUpTo t : ℝ) - 2 * t * Real.log t| / (4 * Real.pi) =
        |(zetaCountUpTo t : ℝ) - (t / (2 * Real.pi)) * Real.log t| := by
      have hid : 4 * Real.pi * (zetaCountUpTo t : ℝ) - 2 * t * Real.log t =
          (4 * Real.pi) * ((zetaCountUpTo t : ℝ) - (t / (2 * Real.pi)) * Real.log t) := by
        have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp [hpi0]; ring
      rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
        mul_div_cancel_left₀ _ (by positivity : (4 * Real.pi) ≠ 0)]
    rw [hlhs] at hdiv
    have hrhs : (116 * t + 8400 * Real.log T) / (4 * Real.pi) ≤ (116 * t + 8400 * Real.log T) / 8 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h4pi
    have ht_le : t ≤ T + 1 := ht_icc.2
    linarith [hdiv, hrhs, hlogT_gt2, hT]
  -- Bound `|(zetaCountUpTo t : ℝ) - (zetaCountUpTo T : ℝ)| ≤ 300 * Real.log T`!
  have hN_diff : |(zetaCountUpTo t : ℝ) - (zetaCountUpTo T : ℝ)| ≤ 300 * Real.log T := by
    have hmono1 : zetaCountUpTo T ≤ zetaCountUpTo t := zetaCountUpTo_mono ht_icc.1
    have hmono2 : zetaCountUpTo t ≤ zetaCountUpTo ((T + 1) + 2) :=
      zetaCountUpTo_mono (by linarith [ht_icc.2])
    have hmono0 : zetaCountUpTo ((T + 1) - 2) ≤ zetaCountUpTo T :=
      zetaCountUpTo_mono (by linarith)
    have hstrip := zetaCountUpTo_strip_le (T := T + 1) (by linarith)
    have hnat : zetaCountUpTo t - zetaCountUpTo T ≤
        zetaCountUpTo ((T + 1) + 2) - zetaCountUpTo ((T + 1) - 2) := by omega
    have hcast : (zetaCountUpTo t : ℝ) - (zetaCountUpTo T : ℝ) =
        ((zetaCountUpTo t - zetaCountUpTo T : ℕ) : ℝ) := (Nat.cast_sub hmono1).symm
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmono1)), hcast]
    have hlogT1 : Real.log (T + 1) ≤ Real.log T + 1 := by
      have hl := Real.log_le_log (by linarith) (by linarith : T + 1 ≤ 2 * T)
      rw [Real.log_mul (by norm_num) (by linarith)] at hl
      linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    exact le_trans (Nat.cast_le.mpr hnat) (by linarith [hstrip, hlogT1, hlogT_gt2])
  -- Bound `|(t / (2 * π)) * log t - (T / (2 * π)) * log T| ≤ Real.log T`!
  have hmain_diff : |(t / (2 * Real.pi)) * Real.log t - (T / (2 * Real.pi)) * Real.log T| ≤
      Real.log T := by
    have hge : T * Real.log T ≤ t * Real.log t :=
      mul_le_mul ht_icc.1 (Real.log_le_log (by linarith) ht_icc.1)
        (le_of_lt (lt_trans zero_lt_two hlogT_gt2)) (le_of_lt ht_pos)
    have hup : t * Real.log t - T * Real.log T ≤ Real.log T + 2 := by
      have hlt_ratio : Real.log (t / T) ≤ (t - T) / T := by
        have h := Real.log_le_sub_one_of_pos (div_pos ht_pos (by linarith : 0 < T))
        have hrw : t / T - 1 = (t - T) / T := by field_simp [ne_of_gt (by linarith : 0 < T)]
        linarith
      have hlog_sub : Real.log t - Real.log T ≤ (t - T) / T := by
        rwa [← Real.log_div (ne_of_gt ht_pos) (ne_of_gt (by linarith : 0 < T))]
      have hmul : T * (Real.log t - Real.log T) ≤ t - T := by
        have hm := mul_le_mul_of_nonneg_left hlog_sub (by linarith : 0 ≤ T)
        rwa [mul_div_cancel₀ _ (ne_of_gt (by linarith : 0 < T))] at hm
      have hid : t * Real.log t - T * Real.log T =
          (t - T) * Real.log t + T * (Real.log t - Real.log T) := by ring
      rw [hid]
      have h1 : (t - T) * Real.log t ≤ 1 * (Real.log T + 1) :=
        mul_le_mul (by linarith [ht_icc.2]) hlogt_le
          (le_of_lt (Real.log_pos (by linarith))) zero_le_one
      linarith [ht_icc.2]
    have hrw : (t / (2 * Real.pi)) * Real.log t - (T / (2 * Real.pi)) * Real.log T =
        (t * Real.log t - T * Real.log T) / (2 * Real.pi) := by ring
    rw [hrw, abs_div, abs_of_nonneg (sub_nonneg.mpr hge), abs_of_pos (by positivity)]
    have h2pi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    calc
      (t * Real.log t - T * Real.log T) / (2 * Real.pi)
        ≤ (Real.log T + 2) / 4 := div_le_div₀ (by linarith) hup (by norm_num) h2pi
      _ ≤ Real.log T := by linarith [hlogT_gt2]
  have hsplit : (zetaCountUpTo T : ℝ) - (T / (2 * Real.pi)) * Real.log T =
      ((zetaCountUpTo T : ℝ) - (zetaCountUpTo t : ℝ)) +
      ((zetaCountUpTo t : ℝ) - (t / (2 * Real.pi)) * Real.log t) +
      ((t / (2 * Real.pi)) * Real.log t - (T / (2 * Real.pi)) * Real.log T) := by ring
  rw [hsplit]
  have ha1 := abs_add_le (((zetaCountUpTo T : ℝ) - (zetaCountUpTo t : ℝ)) +
    ((zetaCountUpTo t : ℝ) - (t / (2 * Real.pi)) * Real.log t))
    ((t / (2 * Real.pi)) * Real.log t - (T / (2 * Real.pi)) * Real.log T)
  have ha2 := abs_add_le ((zetaCountUpTo T : ℝ) - (zetaCountUpTo t : ℝ))
    ((zetaCountUpTo t : ℝ) - (t / (2 * Real.pi)) * Real.log t)
  rw [abs_sub_comm (zetaCountUpTo T : ℝ) (zetaCountUpTo t : ℝ)] at ha2
  linarith [ha1, ha2, hN_diff, hNt_div, hmain_diff]

/-- Clean `18 * T` error specialization for `T ≥ Real.exp 2000`. -/
theorem riemann_von_mangoldt_linear_error {T : ℝ} (hT : Real.exp 2000 ≤ T) :
    |(zetaCountUpTo T : ℝ) - (T / (2 * Real.pi)) * Real.log T| ≤ 18 * T := by
  have he2000 : (2000 : ℝ) < Real.exp 2000 := by
    linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hT20 : 20 ≤ T := by linarith
  have hlogT_ge : 2000 ≤ Real.log T := by
    have hl := Real.log_le_log (Real.exp_pos 2000) hT
    rwa [Real.log_exp] at hl
  have hlog_le_T : 1000 * Real.log T ≤ T := by
    set u := Real.log T
    have hu_pos : 0 < u := by linarith
    have hquad : 1 + u + u ^ (2 : ℕ) / 2 ≤ Real.exp u := by
      have h := Real.sum_le_exp_of_nonneg (le_of_lt hu_pos) 3
      simp [Finset.sum_range_succ] at h
      linarith
    have hexp_u : Real.exp u = T := Real.exp_log (by linarith)
    rw [hexp_u] at hquad
    nlinarith
  linarith [riemann_von_mangoldt_asymptotic hT20, hlog_le_T]

/-- **Riemann–von Mangoldt Global & Dyadic Bounds (`rvm_bounds_thm`, `rvm_dyadic_thm`)**
with `c_rvM = 1 / (4 * Real.pi)` and `C_rvM = 2 / Real.pi` for all `T ≥ Real.exp 2000`. -/
theorem rvm_bounds_thm {T : ℝ} (hT : Real.exp 2000 ≤ T) :
    (1 / (4 * Real.pi)) * T * Real.log T ≤ (zetaCountUpTo T : ℝ) ∧
      (zetaCountUpTo T : ℝ) ≤ (2 / Real.pi) * T * Real.log T := by
  have he2000 : (2000 : ℝ) < Real.exp 2000 := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hT_pos : 0 < T := by linarith
  have hlogT : 2000 ≤ Real.log T := by
    have hl := Real.log_le_log (Real.exp_pos 2000) hT
    rwa [Real.log_exp] at hl
  have herr := abs_le.mp (riemann_von_mangoldt_linear_error hT)
  have h4pi_le : 4 * Real.pi ≤ 16 := by linarith [Real.pi_le_four]
  have h18 : 18 * T ≤ (1 / (4 * Real.pi)) * T * Real.log T := by
    have h1 : (18 : ℝ) ≤ (1 / 16 : ℝ) * Real.log T := by linarith
    have h2 : (1 / 16 : ℝ) ≤ 1 / (4 * Real.pi) :=
      one_div_le_one_div_of_le (by positivity) h4pi_le
    calc
      18 * T ≤ ((1 / 16 : ℝ) * Real.log T) * T := mul_le_mul_of_nonneg_right h1 (le_of_lt hT_pos)
      _ ≤ ((1 / (4 * Real.pi)) * Real.log T) * T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by linarith)) (le_of_lt hT_pos)
      _ = (1 / (4 * Real.pi)) * T * Real.log T := by ring
  have hhalf : (T / (2 * Real.pi)) * Real.log T = 2 * ((1 / (4 * Real.pi)) * T * Real.log T) := by ring
  have hup : (2 * ((1 / (4 * Real.pi)) * T * Real.log T)) + ((1 / (4 * Real.pi)) * T * Real.log T) ≤
      (2 / Real.pi) * T * Real.log T := by
    have hrw1 : 2 * ((1 / (4 * Real.pi)) * T * Real.log T) + ((1 / (4 * Real.pi)) * T * Real.log T) =
        (3 / (4 * Real.pi)) * (T * Real.log T) := by ring
    have hrw2 : (2 / Real.pi) * T * Real.log T = (8 / (4 * Real.pi)) * (T * Real.log T) := by ring
    rw [hrw1, hrw2]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  exact ⟨by linarith [herr.1, h18, hhalf], by linarith [herr.2, h18, hhalf, hup]⟩

theorem rvm_dyadic_thm {T : ℝ} (hT : Real.exp 2000 ≤ T) :
    (1 / (4 * Real.pi)) * T * Real.log T ≤
        ((zetaCountUpTo (2 * T) - zetaCountUpTo T : ℕ) : ℝ) ∧
      ((zetaCountUpTo (2 * T) - zetaCountUpTo T : ℕ) : ℝ) ≤
        (2 / Real.pi) * T * Real.log T := by
  have he2000 : (2000 : ℝ) < Real.exp 2000 := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hT_pos : 0 < T := by linarith
  have hlogT : 2000 ≤ Real.log T := by
    have hl := Real.log_le_log (Real.exp_pos 2000) hT
    rwa [Real.log_exp] at hl
  have h2T : Real.exp 2000 ≤ 2 * T := by linarith
  have herr1 := abs_le.mp (riemann_von_mangoldt_linear_error hT)
  have herr2 := abs_le.mp (riemann_von_mangoldt_linear_error h2T)
  have hmono : zetaCountUpTo T ≤ zetaCountUpTo (2 * T) := zetaCountUpTo_mono (by linarith)
  rw [Nat.cast_sub hmono]
  have hlog2T : Real.log (2 * T) = Real.log 2 + Real.log T :=
    Real.log_mul (by norm_num) (ne_of_gt hT_pos)
  have h2T_main : ((2 * T) / (2 * Real.pi)) * Real.log (2 * T) =
      2 * ((T / (2 * Real.pi)) * Real.log T) + (T / Real.pi) * Real.log 2 := by
    rw [hlog2T]; ring
  have hlog2_nn : 0 ≤ (T / Real.pi) * Real.log 2 :=
    mul_nonneg (div_nonneg (le_of_lt hT_pos) (le_of_lt Real.pi_pos)) (Real.log_nonneg one_le_two)
  have hlog2_le : (T / Real.pi) * Real.log 2 ≤ T := by
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have hp : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    calc
      (T / Real.pi) * Real.log 2 ≤ (T / 1) * 1 :=
        mul_le_mul (div_le_div_of_nonneg_left (le_of_lt hT_pos) zero_lt_one hp) hl2
          (Real.log_nonneg one_le_two) (by positivity)
      _ = T := by ring
  have h4pi_le : 4 * Real.pi ≤ 16 := by linarith [Real.pi_le_four]
  have h54 : 54 * T ≤ (1 / (4 * Real.pi)) * T * Real.log T := by
    have h1 : (54 : ℝ) ≤ (1 / 16 : ℝ) * Real.log T := by linarith
    have h2 : (1 / 16 : ℝ) ≤ 1 / (4 * Real.pi) :=
      one_div_le_one_div_of_le (by positivity) h4pi_le
    calc
      54 * T ≤ ((1 / 16 : ℝ) * Real.log T) * T := mul_le_mul_of_nonneg_right h1 (le_of_lt hT_pos)
      _ ≤ ((1 / (4 * Real.pi)) * Real.log T) * T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by linarith)) (le_of_lt hT_pos)
      _ = (1 / (4 * Real.pi)) * T * Real.log T := by ring
  have hhalf : (T / (2 * Real.pi)) * Real.log T = 2 * ((1 / (4 * Real.pi)) * T * Real.log T) := by ring
  constructor
  · linarith [herr2.1, herr1.2, h2T_main, hlog2_nn, h54, hhalf]
  · have hNT_nn : (0 : ℝ) ≤ (zetaCountUpTo T : ℝ) := Nat.cast_nonneg _
    have h37 : 37 * T ≤ (1 / Real.pi) * T * Real.log T := by
      have h1 : (37 : ℝ) ≤ (1 / 4 : ℝ) * Real.log T := by linarith
      have h2 : (1 / 4 : ℝ) ≤ 1 / Real.pi :=
        one_div_le_one_div_of_le Real.pi_pos Real.pi_le_four
      calc
        37 * T ≤ ((1 / 4 : ℝ) * Real.log T) * T := mul_le_mul_of_nonneg_right h1 (le_of_lt hT_pos)
        _ ≤ ((1 / Real.pi) * Real.log T) * T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by linarith)) (le_of_lt hT_pos)
        _ = (1 / Real.pi) * T * Real.log T := by ring
    have hid2 : 2 * ((T / (2 * Real.pi)) * Real.log T) = (1 / Real.pi) * T * Real.log T := by ring
    have hid3 : (1 / Real.pi) * T * Real.log T + (1 / Real.pi) * T * Real.log T =
        (2 / Real.pi) * T * Real.log T := by ring
    linarith [herr2.2, h2T_main, hlog2_le, hNT_nn, h37, hid2, hid3]

/-- **Unconditional Infinitude of Upper-Half-Plane Nontrivial Zeros (`zetaCountUpTo_unbounded`)**! -/
theorem zetaCountUpTo_unbounded : ∀ M : ℕ, ∃ K : ℕ, M < zetaCountUpTo (K : ℝ) := by
  intro M
  let K : ℕ := max (M + 1) (⌈Real.exp 2000⌉₊ + 1)
  refine ⟨K, ?_⟩
  have hK_exp : Real.exp 2000 ≤ (K : ℝ) := by
    have h1 : Real.exp 2000 ≤ (⌈Real.exp 2000⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp 2000⌉₊ + 1 : ℕ) : ℝ) ≤ (K : ℝ) :=
      by exact_mod_cast le_max_right (M + 1) (⌈Real.exp 2000⌉₊ + 1)
    push_cast at h2; linarith
  have hlow := (rvm_bounds_thm hK_exp).1
  have hlogK : 2000 ≤ Real.log (K : ℝ) := by
    have hl := Real.log_le_log (Real.exp_pos 2000) hK_exp
    rwa [Real.log_exp] at hl
  have h4pi : (1 / 16 : ℝ) ≤ 1 / (4 * Real.pi) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_le_four])
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hK_exp
  have hgt_K : (K : ℝ) ≤ (zetaCountUpTo (K : ℝ) : ℝ) := by
    calc
      (K : ℝ) = 1 * (K : ℝ) := (one_mul _).symm
      _ ≤ ((1 / 16 : ℝ) * Real.log (K : ℝ)) * (K : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hK_pos)
      _ ≤ ((1 / (4 * Real.pi)) * Real.log (K : ℝ)) * (K : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4pi (by linarith)) (le_of_lt hK_pos)
      _ = (1 / (4 * Real.pi)) * (K : ℝ) * Real.log (K : ℝ) := by ring
      _ ≤ (zetaCountUpTo (K : ℝ) : ℝ) := hlow
  have hMK : M < K := lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _)
  exact lt_of_lt_of_le hMK (Nat.cast_le.mp hgt_K)

/-- **Unconditional Ordinate-Ordered Multiplicity-Counted Nontrivial Zero Sequence (`zetaZeroAt`)**! -/
def zetaZeroAt : ℕ → ℂ :=
  zetaZeroAtOfUnbdd zetaCountUpTo_unbounded

theorem zetaZeroAt_spec (idx : ℕ) :
    IsNontrivialZetaZero (zetaZeroAt idx) ∧ (1 : ℝ) < (zetaZeroAt idx).im :=
  zetaZeroAtOfUnbdd_spec zetaCountUpTo_unbounded idx

theorem zetaCountUpTo_iff (T : ℝ) (hT : 0 < T) (idx : ℕ) :
    idx < zetaCountUpTo T ↔ (zetaZeroAt idx).im ≤ T :=
  zetaCountUpTo_iff_of_unbdd zetaCountUpTo_unbounded T hT idx

theorem sum_range_zetaZeroAt_eq {M : Type*} [AddCommMonoid M]
    {T : ℝ} (hT : 0 < T) (f : ℂ → M) :
    ∑ idx ∈ Finset.range (zetaCountUpTo T), f (zetaZeroAt idx) =
      ∑ ρ ∈ zetaZeroSetUpTo T, (zetaZeroMult ρ) • f ρ :=
  sum_range_zetaZeroAtOfUnbdd_eq zetaCountUpTo_unbounded hT f

theorem sum_Ico_zetaZeroAt_eq {G : Type*} [AddCommGroup G]
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (h₁₂ : T₁ ≤ T₂) (f : ℂ → G) :
    ∑ idx ∈ Finset.Ico (zetaCountUpTo T₁) (zetaCountUpTo T₂), f (zetaZeroAt idx) =
      ∑ ρ ∈ zetaZeroSetIoc T₁ T₂, (zetaZeroMult ρ) • f ρ :=
  sum_Ico_zetaZeroAtOfUnbdd_eq zetaCountUpTo_unbounded hT₁ h₁₂ f

end Kirila2020DiscreteMoments
