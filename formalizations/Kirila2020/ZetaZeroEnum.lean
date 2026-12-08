/-
Copyright (c) 2026 Scott Kirila. All rights reserved.
Released under Apache 2.0 license.

# Nontrivial Zero Analytic Continuation, Zero-Free Strip, & Multiplicity Enumeration
(`Kirila2020.ZetaZeroEnum`)

Proves unconditionally on top of Mathlib `v4.36.0`:
1. Every nontrivial zero `ρ` of `riemannZeta` satisfies `0 < ρ.re < 1`.
2. Second-order Euler–Maclaurin continuation of `riemannZeta` to `{s : ℂ | 0 < s.re}`, yielding both
   a quantitative upper bound on `‖riemannZeta₁ s‖` for `0 < s.re` and the unconditional low-ordinate
   zero-free strip `(3 / 2 : ℝ) < |ρ.im|` (`γ₁ > 3/2 > 1`).
3. Multiplicity-counted zero sets `zetaZeroSetIoc`, `zetaZeroSetUpTo`, `zetaCountUpTo` (`N(T)`), and
   ordinate-ordered multiplicity enumeration `zetaZeroAtOfUnbdd` with exact `analyticOrderNatAt`
   bridge identities (`0 sorry`).
-/

import Kirila2020.DiscreteMomentsCore
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.LSeries.ZetaZeros

noncomputable section
open scoped Classical Topology
open Complex Finset Set Filter MeasureTheory

namespace Kirila2020DiscreteMoments

/-! ## Part 1: Critical Strip `0 < ρ.re < 1` & Upper-Half-Plane Characterization -/

theorem isNontrivialZetaZero_iff_of_im_ne_zero {z : ℂ} (hz_im : z.im ≠ 0) :
    IsNontrivialZetaZero z ↔ riemannZeta z = 0 := by
  unfold IsNontrivialZetaZero
  refine ⟨fun h => h.1, fun hz => ⟨hz, ?_, ?_⟩⟩
  · rintro ⟨n, rfl⟩
    apply hz_im
    simp
  · rintro rfl
    exact hz_im Complex.one_im

theorem nontrivialZero_re_mem_Ioo {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    0 < ρ.re ∧ ρ.re < 1 := by
  rcases hρ with ⟨hz, hnot_triv, _⟩
  constructor
  · by_contra hle
    have hre_le : ρ.re ≤ 0 := le_of_not_gt hle
    have htriv := (riemannZeta_eq_zero_iff_of_re_nonpos hre_le).mp hz
    exact hnot_triv (by
      rcases htriv with ⟨n, rfl⟩
      exact ⟨n, by ring⟩)
  · by_contra hge
    have hre_ge : 1 ≤ ρ.re := le_of_not_gt hge
    exact riemannZeta_ne_zero_of_one_le_re hre_ge hz

/-! ## Part 2: 2nd-Order Euler–Maclaurin Continuation & Unconditional `|ρ.im| > 3 / 2` -/

/-- Second-order Bernoulli kernel `((x - m)(m + 1 - x) / 2) * x^{-s - 2}` integrated over `[m, m + 1]`. -/
def emTerm2 (m : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (m : ℝ)..((m : ℝ) + 1),
    ((((x - (m : ℝ)) * ((m : ℝ) + 1 - x) / 2) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)

/-- Entire closed-form expression equal to `(s - 1) * s * (s + 1) * emTerm2 m s` on `0 < s.re`. -/
def emClosedTerm (m : ℕ) (s : ℂ) : ℂ :=
  (((m : ℂ) + 1) ^ (1 - s) - (m : ℂ) ^ (1 - s)) +
    ((s - 1) / 2) * ((m : ℂ) ^ (-s) + ((m : ℂ) + 1) ^ (-s))

lemma bernoulli2_kernel_bounds {m : ℕ} {x : ℝ} (hx1 : (m : ℝ) ≤ x) (hx2 : x ≤ (m : ℝ) + 1) :
    0 ≤ (x - (m : ℝ)) * ((m : ℝ) + 1 - x) / 2 ∧
      (x - (m : ℝ)) * ((m : ℝ) + 1 - x) / 2 ≤ 1 / 8 := by
  constructor
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two
  · have hsq : 0 ≤ (x - (m : ℝ) - 1 / 2) ^ (2 : ℕ) := sq_nonneg _
    nlinarith

lemma norm_emTerm2_le {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 0 < s.re) :
    ‖emTerm2 m s‖ ≤
      (1 / (8 * (s.re + 1))) *
        ((m : ℝ) ^ (-s.re - 1) - ((m : ℝ) + 1) ^ (-s.re - 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hle_m : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hbound : ∀ x ∈ Set.Ioc (m : ℝ) ((m : ℝ) + 1),
      ‖((((x - (m : ℝ)) * ((m : ℝ) + 1 - x) / 2) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)‖ ≤
        (1 / 8 : ℝ) * (x ^ (-s.re - 2)) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hm_pos hx.1
    obtain ⟨hnn, hle8⟩ := bernoulli2_kernel_bounds (le_of_lt hx.1) hx.2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : (-s - 2).re = -s.re - 2 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right hle8 (Real.rpow_nonneg (le_of_lt hx_pos) _)
  have hint_rhs : IntervalIntegrable (fun x : ℝ => (1 / 8 : ℝ) * (x ^ (-s.re - 2)))
      volume (m : ℝ) ((m : ℝ) + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle_m]
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx.1
    exact (continuousAt_const.mul
      (continuousAt_id.rpow_const (Or.inl (ne_of_gt hx_pos)))).continuousWithinAt
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le hle_m
    (Filter.Eventually.of_forall fun x hx => hbound x hx) hint_rhs
  have hftc : ∫ x : ℝ in (m : ℝ)..((m : ℝ) + 1), (1 / 8 : ℝ) * (x ^ (-s.re - 2)) =
      (1 / (8 * (s.re + 1))) *
        ((m : ℝ) ^ (-s.re - 1) - ((m : ℝ) + 1) ^ (-s.re - 1)) := by
    let F : ℝ → ℝ := fun x => -(1 / (8 * (s.re + 1))) * (x ^ (-s.re - 1))
    have hderiv : ∀ x ∈ Set.uIcc (m : ℝ) ((m : ℝ) + 1),
        HasDerivAt F ((1 / 8 : ℝ) * (x ^ (-s.re - 2))) x := by
      intro x hx
      rw [Set.uIcc_of_le hle_m] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx.1
      have hd := (Real.hasDerivAt_rpow_const (p := -s.re - 1) (Or.inl (ne_of_gt hx_pos))).const_mul
        (-(1 / (8 * (s.re + 1))))
      refine hd.congr_deriv ?_
      have hsub : -s.re - 1 - 1 = -s.re - 2 := by ring
      rw [hsub]
      have hden_ne : s.re + 1 ≠ 0 := by linarith
      field_simp [hden_ne]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs]
    dsimp [F]
    ring
  rw [← hftc]
  exact hnorm_int

lemma summable_emTerm2 {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ => emTerm2 (n + 1) s) ∧
      ‖∑' n : ℕ, emTerm2 (n + 1) s‖ ≤ 1 / (8 * (s.re + 1)) := by
  let b : ℕ → ℝ := fun n =>
    (1 / (8 * (s.re + 1))) *
      (((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) - ((n + 2 : ℕ) : ℝ) ^ (-s.re - 1))
  have hb_nn : ∀ n : ℕ, 0 ≤ b n := by
    intro n
    dsimp [b]
    have h1 : ((n + 2 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
      have hexp : -s.re - 1 = -(s.re + 1) := by ring
      rw [hexp, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by linarith))
    exact mul_nonneg (by positivity) (by linarith)
  have hb_hasSum : HasSum b (1 / (8 * (s.re + 1))) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hb_nn]
    have htele : ∀ N : ℕ, ∑ n ∈ Finset.range N, b n =
        (1 / (8 * (s.re + 1))) * (1 - ((N + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [b]
        push_cast
        ring
    simp_rw [htele]
    have htend0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-s.re - 1)) atTop (𝓝 0) := by
      exact ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re + 1)).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr fun N => by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          congr 1; ring
    have hlim := (tendsto_const_nhds (x := (1 / (8 * (s.re + 1)) : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub htend0)
    simpa using hlim
  have hle_b : ∀ n : ℕ, ‖emTerm2 (n + 1) s‖ ≤ b n := by
    intro n
    have h := norm_emTerm2_le (Nat.le_add_left 1 n) hs
    simpa [b, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h
  have hsum_norm : Summable (fun n : ℕ => ‖emTerm2 (n + 1) s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_b hb_hasSum.summable
  refine ⟨hsum_norm.of_norm, ?_⟩
  calc
    ‖∑' n : ℕ, emTerm2 (n + 1) s‖
      ≤ ∑' n : ℕ, ‖emTerm2 (n + 1) s‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, b n := hsum_norm.tsum_le_tsum hle_b hb_hasSum.summable
    _ = 1 / (8 * (s.re + 1)) := hb_hasSum.tsum_eq

lemma hasDerivAt_real_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    HasDerivAt (fun u : ℝ => (u : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x := by
  have hx_mem : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  have hd := ((Complex.hasStrictDerivAt_cpow_const (c := w) hx_mem).hasDerivAt).comp_ofReal
  simpa [mul_comm] using hd

lemma mul_emTerm2_eq_emClosedTerm {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 0 < s.re) :
    (s - 1) * s * (s + 1) * emTerm2 m s = emClosedTerm m s := by
  by_cases hs1 : s = 1
  · subst hs1
    simp [emClosedTerm]
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hsm1 : s + 1 ≠ 0 := fun h => by
    have : (s + 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hle_m : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  let P : ℝ → ℂ := fun x =>
    (1 / (2 * (s - 1))) * (x : ℂ) ^ (1 - s) -
      (((2 * (m : ℝ) + 1 : ℝ) : ℂ) / (2 * s)) * (x : ℂ) ^ (-s) +
      ((((m : ℝ) * ((m : ℝ) + 1) : ℝ) : ℂ) / (2 * (s + 1))) * (x : ℂ) ^ (-s - 1)
  have hderiv : ∀ x ∈ Set.uIcc (m : ℝ) ((m : ℝ) + 1),
      HasDerivAt P (((((x - (m : ℝ)) * ((m : ℝ) + 1 - x) / 2) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le hle_m] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx.1
    have hd1 := (hasDerivAt_real_cpow hx_pos (1 - s)).const_mul (1 / (2 * (s - 1)))
    have hd2 := (hasDerivAt_real_cpow hx_pos (-s)).const_mul ((((2 * (m : ℝ) + 1 : ℝ) : ℂ) / (2 * s)))
    have hd3 := (hasDerivAt_real_cpow hx_pos (-s - 1)).const_mul
      (((((m : ℝ) * ((m : ℝ) + 1) : ℝ) : ℂ) / (2 * (s + 1))))
    refine ((hd1.sub hd2).add hd3).congr_deriv ?_
    have he1 : 1 - s - 1 = -s := by ring
    have he2 : -s - 1 - 1 = -s - 2 := by ring
    rw [he1, he2]
    have hx_c_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)
    have hpow0 : (x : ℂ) ^ (-s) = (x : ℂ) ^ (2 : ℕ) * (x : ℂ) ^ (-s - 2) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hx_c_ne]
      congr 1; push_cast; ring
    have hpow1 : (x : ℂ) ^ (-s - 1) = (x : ℂ) * (x : ℂ) ^ (-s - 2) := by
      conv_lhs => rw [show -s - 1 = (1 : ℂ) + (-s - 2) by ring]
      rw [Complex.cpow_add _ _ hx_c_ne, Complex.cpow_one]
    rw [hpow0, hpow1]
    push_cast
    field_simp [hsub1, hs0, hsm1]
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ => ((((x - (m : ℝ)) * ((m : ℝ) + 1 - x) / 2) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))
      volume (m : ℝ) ((m : ℝ) + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle_m]
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx.1
    have hcont1 : ContinuousAt
        (fun u : ℝ => ((((u - (m : ℝ)) * ((m : ℝ) + 1 - u) / 2) : ℝ) : ℂ)) x := by
      exact Complex.continuous_ofReal.continuousAt.comp (by fun_prop)
    have hcont2 : ContinuousAt (fun u : ℝ => (u : ℂ) ^ (-s - 2)) x :=
      (hasDerivAt_real_cpow hx_pos (-s - 2)).continuousAt
    exact (hcont1.mul hcont2).continuousWithinAt
  have hint_eq : emTerm2 m s = P ((m : ℝ) + 1) - P (m : ℝ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hint_eq]
  dsimp [P, emClosedTerm]
  have hm_c_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_c_ne : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  have hpm1 : (m : ℂ) ^ (1 - s) = (m : ℂ) * (m : ℂ) ^ (-s) := by
    rw [show (1 : ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ hm_c_ne, Complex.cpow_one]
  have hpm_sub : (m : ℂ) ^ (-s) = (m : ℂ) * (m : ℂ) ^ (-s - 1) := by
    conv_lhs => rw [show -s = (1 : ℂ) + (-s - 1) by ring]
    rw [Complex.cpow_add _ _ hm_c_ne, Complex.cpow_one]
  have hpm1_1 : ((m : ℂ) + 1) ^ (1 - s) = ((m : ℂ) + 1) * ((m : ℂ) + 1) ^ (-s) := by
    rw [show (1 : ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ hm1_c_ne, Complex.cpow_one]
  have hpm1_sub : ((m : ℂ) + 1) ^ (-s) = ((m : ℂ) + 1) * ((m : ℂ) + 1) ^ (-s - 1) := by
    conv_lhs => rw [show -s = (1 : ℂ) + (-s - 1) by ring]
    rw [Complex.cpow_add _ _ hm1_c_ne, Complex.cpow_one]
  push_cast
  rw [hpm1, hpm_sub, hpm1_1, hpm1_sub]
  field_simp [hsub1, hs0, hsm1]
  ring

lemma differentiable_emClosedTerm {m : ℕ} (hm : 1 ≤ m) :
    Differentiable ℂ (emClosedTerm m) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  unfold emClosedTerm
  intro s
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => ((m : ℂ) + 1) ^ (1 - z)) s :=
    (differentiableAt_const (1 : ℂ) |>.sub differentiableAt_id).const_cpow (Or.inl hm1_ne)
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => (m : ℂ) ^ (1 - z)) s :=
    (differentiableAt_const (1 : ℂ) |>.sub differentiableAt_id).const_cpow (Or.inl hm_ne)
  have hd3 : DifferentiableAt ℂ (fun z : ℂ => (m : ℂ) ^ (-z)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hm_ne)
  have hd4 : DifferentiableAt ℂ (fun z : ℂ => ((m : ℂ) + 1) ^ (-z)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hm1_ne)
  exact (hd1.sub hd2).add (((differentiableAt_id.sub (differentiableAt_const 1)).div_const 2).mul
    (hd3.add hd4))

lemma analyticOnNhd_tsum_emClosedTerm :
    AnalyticOnNhd ℂ (fun s : ℂ => ∑' n : ℕ, emClosedTerm (n + 1) s) {s : ℂ | 0 < s.re} := by
  have hopen_U : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen_U
  intro s₀ hs₀
  have hre₀ : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2
  have hr_pos : 0 < r := half_pos hre₀
  let B := Metric.ball s₀ r
  have hB_sub : B ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs_B
    rw [Metric.mem_ball, dist_eq_norm] at hs_B
    have hre_diff := le_trans (Complex.abs_re_le_norm (s - s₀)) (le_of_lt hs_B)
    simp only [Complex.sub_re] at hre_diff
    have := (abs_le.mp hre_diff).1
    dsimp [r] at this
    change 0 < s.re
    linarith
  set R₀ : ℝ := ‖s₀‖ + r + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  set C₀ : ℝ := R₀ ^ (3 : ℕ) / (8 * (r + 1))
  let u : ℕ → ℝ := fun n => C₀ * (((n + 1 : ℕ) : ℝ) ^ (-r - 1))
  have hu_sum : Summable u := by
    have h1 : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ (r + 1))) :=
      Real.summable_one_div_nat_rpow.mpr (by linarith)
    have h2 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-r - 1)) := by
      refine ((summable_nat_add_iff 1).mpr h1).congr fun n => ?_
      rw [show -r - 1 = -(r + 1) by ring, Real.rpow_neg (by positivity), one_div]
    exact h2.mul_left C₀
  have hbound_B : ∀ (n : ℕ) (s : ℂ), s ∈ B → ‖emClosedTerm (n + 1) s‖ ≤ u n := by
    intro n s hs_B
    have hs_re : r ≤ s.re := by
      rw [Metric.mem_ball, dist_eq_norm] at hs_B
      have hre_diff := le_trans (Complex.abs_re_le_norm (s - s₀)) (le_of_lt hs_B)
      simp only [Complex.sub_re] at hre_diff
      linarith [(abs_le.mp hre_diff).1, show s₀.re - r = r by dsimp [r]; ring]
    have hs_re_pos : 0 < s.re := lt_of_lt_of_le hr_pos hs_re
    rw [← mul_emTerm2_eq_emClosedTerm (Nat.le_add_left 1 n) hs_re_pos]
    have hnorm_s : ‖s‖ ≤ ‖s₀‖ + r := by
      rw [Metric.mem_ball, dist_eq_norm] at hs_B
      have := norm_sub_norm_le s s₀
      linarith
    have hs_m1 : ‖s - 1‖ ≤ R₀ := le_trans (norm_sub_le s 1) (by simp [R₀]; linarith)
    have hs_0 : ‖s‖ ≤ R₀ := by dsimp [R₀]; linarith
    have hs_p1 : ‖s + 1‖ ≤ R₀ := le_trans (norm_add_le s 1) (by simp [R₀]; linarith)
    have hpoly : ‖(s - 1) * s * (s + 1)‖ ≤ R₀ ^ (3 : ℕ) := by
      rw [norm_mul, norm_mul]
      calc
        ‖s - 1‖ * ‖s‖ * ‖s + 1‖
          ≤ (R₀ * R₀) * R₀ :=
            mul_le_mul (mul_le_mul hs_m1 hs_0 (norm_nonneg _) (le_of_lt hR₀_pos))
              hs_p1 (norm_nonneg _) (by positivity)
        _ = R₀ ^ (3 : ℕ) := by ring
    have hem := norm_emTerm2_le (Nat.le_add_left 1 n) hs_re_pos
    have h_term_le : ‖emTerm2 (n + 1) s‖ ≤
        (1 / (8 * (r + 1))) * (((n + 1 : ℕ) : ℝ) ^ (-r - 1)) := by
      have hdrop : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) - (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re - 1) ≤
          ((n + 1 : ℕ) : ℝ) ^ (-r - 1) := by
        have hpos2 : 0 ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re - 1) := by positivity
        have hmono : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-r - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.le_add_left 1 n) (by linarith)
        linarith
      have hden : 1 / (8 * (s.re + 1)) ≤ 1 / (8 * (r + 1)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      calc
        ‖emTerm2 (n + 1) s‖
          ≤ (1 / (8 * (s.re + 1))) *
              (((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) - (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re - 1)) := hem
        _ ≤ (1 / (8 * (r + 1))) * (((n + 1 : ℕ) : ℝ) ^ (-r - 1)) := by
            have hsub_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) -
                (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re - 1) := by
              have hle_b : (((n + 1 : ℕ) : ℝ) + 1) ^ (s.re + 1) ≥
                  ((n + 1 : ℕ) : ℝ) ^ (s.re + 1) :=
                Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
              rw [show -s.re - 1 = -(s.re + 1) by ring, Real.rpow_neg (by positivity),
                Real.rpow_neg (by positivity)]
              exact sub_nonneg.mpr (inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hle_b)
            exact mul_le_mul hden hdrop hsub_nn (by positivity)
    rw [norm_mul]
    calc
      ‖(s - 1) * s * (s + 1)‖ * ‖emTerm2 (n + 1) s‖
        ≤ (R₀ ^ (3 : ℕ)) * ((1 / (8 * (r + 1))) * (((n + 1 : ℕ) : ℝ) ^ (-r - 1))) :=
          mul_le_mul hpoly h_term_le (norm_nonneg _) (by positivity)
      _ = u n := by dsimp [u, C₀]; ring
  have hunif := tendstoUniformlyOn_tsum_nat (f := fun n s => emClosedTerm (n + 1) s) hu_sum hbound_B
  have hdiff_B : DifferentiableOn ℂ (fun s => ∑' n : ℕ, emClosedTerm (n + 1) s) B :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun N z _ =>
        DifferentiableWithinAt.fun_sum fun n _ =>
          (differentiable_emClosedTerm (Nat.le_add_left 1 n) z).differentiableWithinAt)
      Metric.isOpen_ball
  exact (hdiff_B.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).differentiableWithinAt

/-- **Second-Order Euler–Maclaurin Identity for `riemannZeta₁`** on `{s : ℂ | 0 < s.re}`:
`riemannZeta₁ s = (s + 1) / 2 + (s - 1) * s * (s + 1) * ∑' n : ℕ, emTerm2 (n + 1) s`. -/
theorem riemannZeta₁_euler_maclaurin_two {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s =
      (s + 1) / 2 + (s - 1) * s * (s + 1) * ∑' n : ℕ, emTerm2 (n + 1) s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let G : ℂ → ℂ := fun z => (z + 1) / 2 + ∑' n : ℕ, emClosedTerm (n + 1) z
  have hopen_U : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hG_an : AnalyticOnNhd ℂ G U := by
    refine AnalyticOnNhd.add ?_ analyticOnNhd_tsum_emClosedTerm
    exact DifferentiableOn.analyticOnNhd (by fun_prop) hopen_U
  have hZ1_an : AnalyticOnNhd ℂ riemannZeta₁ U :=
    DifferentiableOn.analyticOnNhd differentiable_riemannZeta₁.differentiableOn hopen_U
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h2_mem : (2 : ℂ) ∈ U := by simp [U]
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → G z = riemannZeta₁ z := by
    intro z hz1
    have hz_ne1 : z ≠ 1 := fun h => by simp [h] at hz1
    have hhasSum_zeta : HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ z) (riemannZeta z) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz1]
      refine Summable.hasSum ?_
      rw [← summable_norm_iff]
      refine (Real.summable_one_div_nat_rpow.mpr hz1 |> (summable_nat_add_iff 1).mpr).congr fun n => ?_
      rw [norm_div, norm_one]
      have hcast : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have hpartial : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, emClosedTerm (n + 1) z =
          (((N + 1 : ℕ) : ℂ) ^ (1 - z) - 1) +
          ((z - 1) / 2) *
            (-1 + 2 * (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ z) +
              ((N + 1 : ℕ) : ℂ) ^ (-z)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        unfold emClosedTerm
        have hinv1 : ((N + 1 : ℕ) : ℂ) ^ (-z) = 1 / ((N : ℂ) + 1) ^ z := by
          rw [Complex.cpow_neg, one_div]; push_cast; rfl
        push_cast [hinv1] at *
        rw [Complex.cpow_neg (((N : ℂ) + 1)) z]
        ring
    have htend1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hexp : 0 < z.re - 1 := by linarith
      refine ((tendsto_rpow_neg_atTop hexp).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr fun N => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      have hcast : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp
    have htend2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ (-z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hexp : 0 < z.re := by linarith
      refine ((tendsto_rpow_neg_atTop hexp).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr fun N => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      have hcast : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp
    have hsum_closed : Summable (fun n : ℕ => emClosedTerm (n + 1) z) := by
      have hrew : (fun n : ℕ => emClosedTerm (n + 1) z) =
          (fun n : ℕ => (z - 1) * z * (z + 1) * emTerm2 (n + 1) z) := by
        ext n; exact (mul_emTerm2_eq_emClosedTerm (Nat.le_add_left 1 n) (by linarith)).symm
      rw [hrew]
      exact (summable_emTerm2 (by linarith)).1.mul_left _
    have htend_lhs := hsum_closed.hasSum.tendsto_sum_nat
    have htend_rhs : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, emClosedTerm (n + 1) z) atTop
        (𝓝 ((0 - 1) + ((z - 1) / 2) * (-1 + 2 * riemannZeta z + 0))) := by
      simp_rw [hpartial]
      exact (htend1.sub tendsto_const_nhds).add
        (tendsto_const_nhds.mul
          ((tendsto_const_nhds.add (tendsto_const_nhds.mul hhasSum_zeta.tendsto_sum_nat)).add htend2))
    have htsum_eq := tendsto_nhds_unique htend_lhs htend_rhs
    dsimp [G]
    rw [htsum_eq, riemannZeta_eq_inv_sub_mul hz_ne1]
    have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
    field_simp [hsub_ne]
    ring
  have heq_U : EqOn G riemannZeta₁ U :=
    hG_an.eqOn_of_preconnected_of_eventuallyEq hZ1_an hU_pre h2_mem
      (Filter.eventually_of_mem
        ((isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
          (by simp : (1 : ℝ) < (2 : ℂ).re))
        (fun z hz => heq_gt1 z hz))
  have hs_eq := (heq_U hs).symm
  rw [hs_eq]
  dsimp [G]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  exact (mul_emTerm2_eq_emClosedTerm (Nat.le_add_left 1 n) hs).symm

/-- **Second-Order Euler–Maclaurin Formula for `riemannZeta`** on `{s : ℂ | 0 < s.re ∧ s ≠ 1}`. -/
theorem riemannZeta_euler_maclaurin_two {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (s + 1) / (2 * (s - 1)) + s * (s + 1) * ∑' n : ℕ, emTerm2 (n + 1) s := by
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [riemannZeta_eq_inv_sub_mul hs1, riemannZeta₁_euler_maclaurin_two hs]
  field_simp [hsub_ne]

/-- **Quantitative Growth Bound on `riemannZeta₁` for `0 < s.re`** (reused in Stage 2 Jensen bounds!). -/
theorem norm_riemannZeta₁_le_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ‖riemannZeta₁ s‖ ≤
      ‖s + 1‖ / 2 + ‖s - 1‖ * ‖s‖ * ‖s + 1‖ / (8 * (s.re + 1)) := by
  rw [riemannZeta₁_euler_maclaurin_two hs]
  have hsum_le := (summable_emTerm2 hs).2
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_div, Complex.norm_ofNat, norm_mul, norm_mul, norm_mul]
  refine add_le_add le_rfl ?_
  calc
    ‖s - 1‖ * ‖s‖ * ‖s + 1‖ * ‖∑' n : ℕ, emTerm2 (n + 1) s‖
      ≤ ‖s - 1‖ * ‖s‖ * ‖s + 1‖ * (1 / (8 * (s.re + 1))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ‖s - 1‖ * ‖s‖ * ‖s + 1‖ / (8 * (s.re + 1)) := by ring

/-- **Unconditional Zero-Free Low-Ordinate Box**: `riemannZeta s ≠ 0` whenever
`0 < s.re < 1` and `|s.im| ≤ 3 / 2`. -/
theorem riemannZeta_ne_zero_of_re_mem_Ioo_of_abs_im_le {s : ℂ}
    (hre0 : 0 < s.re) (hre1 : s.re < 1) (him : |s.im| ≤ 3 / 2) :
    riemannZeta s ≠ 0 := by
  intro hzero
  have hs1 : s ≠ 1 := fun h => by simp [h] at hre1
  have h_em := riemannZeta_euler_maclaurin_two hre0 hs1
  rw [hzero] at h_em
  have h_eq : (s + 1) / (2 * (s - 1)) = -(s * (s + 1) * ∑' n : ℕ, emTerm2 (n + 1) s) := by
    linear_combination h_em.symm
  have hnorm_eq := congrArg norm h_eq
  rw [norm_neg, norm_div, norm_mul, Complex.norm_ofNat, norm_mul, norm_mul] at hnorm_eq
  have hsum_le := (summable_emTerm2 hre0).2
  have hsp1_pos : 0 < ‖s + 1‖ := norm_pos_iff.mpr fun h => by
    have : (s + 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hsm1_pos : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
  have him_sq : s.im ^ (2 : ℕ) ≤ 9 / 4 := by
    have h := abs_le.mp him
    nlinarith
  have hs_lt2 : ‖s‖ < 2 := by
    have hsq : ‖s‖ ^ (2 : ℕ) < 2 ^ (2 : ℕ) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    nlinarith [norm_nonneg s]
  have hsm1_lt2 : ‖s - 1‖ < 2 := by
    have hsq : ‖s - 1‖ ^ (2 : ℕ) < 2 ^ (2 : ℕ) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      nlinarith
    nlinarith [norm_nonneg (s - 1)]
  have hprod_lt4 : ‖s‖ * ‖s - 1‖ < 4 := by
    calc
      ‖s‖ * ‖s - 1‖ ≤ ‖s‖ * 2 := mul_le_mul_of_nonneg_left (le_of_lt hsm1_lt2) (norm_nonneg s)
      _ < 2 * 2 := by linarith
      _ = 4 := by norm_num
  have hlhs_le : ‖s + 1‖ / (2 * ‖s - 1‖) ≤ ‖s‖ * ‖s + 1‖ * (1 / (8 * (s.re + 1))) := by
    rw [hnorm_eq]
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hmul_clear : 4 * (s.re + 1) * ‖s + 1‖ ≤ (‖s‖ * ‖s - 1‖) * ‖s + 1‖ := by
    have hpos_den : 0 < (2 * ‖s - 1‖) * (8 * (s.re + 1)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hlhs_le (le_of_lt hpos_den)
    have heq1 : (‖s + 1‖ / (2 * ‖s - 1‖)) * ((2 * ‖s - 1‖) * (8 * (s.re + 1))) =
        8 * (s.re + 1) * ‖s + 1‖ := by
      field_simp [ne_of_gt hsm1_pos]
    have heq2 : (‖s‖ * ‖s + 1‖ * (1 / (8 * (s.re + 1)))) * ((2 * ‖s - 1‖) * (8 * (s.re + 1))) =
        2 * (‖s‖ * ‖s - 1‖) * ‖s + 1‖ := by
      have hden_ne : 8 * (s.re + 1) ≠ 0 := by positivity
      field_simp [hden_ne]
    rw [heq1, heq2] at h1
    linarith
  have hcancel := le_of_mul_le_mul_right hmul_clear hsp1_pos
  linarith

/-- **Unconditional Low-Ordinate Zero-Free Strip**: Every nontrivial zero `ρ` of `riemannZeta`
satisfies `(3 / 2 : ℝ) < |ρ.im|`. -/
theorem nontrivialZero_abs_im_gt_three_halves {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    (3 / 2 : ℝ) < |ρ.im| := by
  obtain ⟨hre0, hre1⟩ := nontrivialZero_re_mem_Ioo hρ
  by_contra hle
  exact riemannZeta_ne_zero_of_re_mem_Ioo_of_abs_im_le hre0 hre1 (le_of_not_gt hle) hρ.1

theorem nontrivialZero_im_gt_three_halves_of_pos {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ) (him : 0 < ρ.im) :
    (3 / 2 : ℝ) < ρ.im := by
  have h := nontrivialZero_abs_im_gt_three_halves hρ
  rwa [abs_of_pos him] at h

/-! ## Part 3: Multiplicity (`zetaZeroMult`), Finite Strip Zero Sets, & `zetaCountUpTo` -/

/-- Exact vanishing multiplicity of `riemannZeta` at `z : ℂ`. -/
def zetaZeroMult (z : ℂ) : ℕ :=
  analyticOrderNatAt riemannZeta z

theorem analyticOrderAt_riemannZeta_ne_top {z : ℂ} (_hz1 : z ≠ 1) :
    analyticOrderAt riemannZeta z ≠ ⊤ := by
  by_cases hz0 : riemannZeta z = 0
  · intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hz_mem : z ∈ riemannZetaZeros := hz0
    obtain ⟨U, hU_open, hU_inter⟩ :=
      isDiscrete_iff_forall_mem_exists_isOpen.mp isDiscrete_riemannZetaZeros z hz_mem
    have hz_U : z ∈ U := by
      have : z ∈ U ∩ riemannZetaZeros := hU_inter.symm ▸ Set.mem_singleton z
      exact this.1
    have hnhds : U ∩ {w : ℂ | riemannZeta w = 0} ∈ 𝓝 z :=
      Filter.inter_mem (hU_open.mem_nhds hz_U) htop
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let w : ℂ := z + ((ε / 2 : ℝ) : ℂ)
    have hw_ball : w ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, dist_eq_norm, show w - z = ((ε / 2 : ℝ) : ℂ) by dsimp [w]; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos)]
      exact half_lt_self hε_pos
    have hw_inter : w ∈ U ∩ riemannZetaZeros := hball hw_ball
    rw [hU_inter, Set.mem_singleton_iff] at hw_inter
    have hε0 : ε = 0 := by
      have := congrArg Complex.re hw_inter
      simpa [w] using this
    linarith
  · rw [analyticOrderAt_eq_zero.mpr (Or.inr hz0)]
    exact ENat.zero_ne_top

theorem zetaZeroMult_eq_zero_iff {z : ℂ} (hz1 : z ≠ 1) :
    zetaZeroMult z = 0 ↔ riemannZeta z ≠ 0 := by
  unfold zetaZeroMult
  have han : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z hz1
  have hnt := analyticOrderAt_riemannZeta_ne_top hz1
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_analyticOrderNatAt hnt, ENat.natCast_zero,
    han.analyticOrderAt_eq_zero]

theorem zetaZeroMult_pos_iff {z : ℂ} (hz1 : z ≠ 1) :
    0 < zetaZeroMult z ↔ riemannZeta z = 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, zetaZeroMult_eq_zero_iff hz1, not_not]

theorem zetaZeroMult_eq_one_of_deriv_ne_zero {z : ℂ} (hz1 : z ≠ 1)
    (hz0 : riemannZeta z = 0) (hd : deriv riemannZeta z ≠ 0) :
    zetaZeroMult z = 1 := by
  unfold zetaZeroMult analyticOrderNatAt
  have han : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z hz1
  rw [han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz0 hd]
  rfl

lemma finite_zeros_in_box (T : ℝ) :
    ((Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (1 : ℝ) (max T 1)) ∩ riemannZetaZeros).Finite :=
  (isCompact_Icc.reProdIm isCompact_Icc).inter_riemannZetaZeros_finite

/-- Finite set of distinct nontrivial zeros of `riemannZeta` with `max a 0 < ρ.im ∧ ρ.im ≤ b`. -/
def zetaZeroSetIoc (a b : ℝ) : Finset ℂ :=
  (finite_zeros_in_box b).toFinset.filter (fun z => max a 0 < z.im ∧ z.im ≤ b)

/-- Finite set of distinct nontrivial zeros of `riemannZeta` in the upper half-plane `0 < ρ.im ≤ T`. -/
def zetaZeroSetUpTo (T : ℝ) : Finset ℂ :=
  zetaZeroSetIoc 0 T

@[simp]
theorem mem_zetaZeroSetIoc {a b : ℝ} (ha : 0 ≤ a) {z : ℂ} :
    z ∈ zetaZeroSetIoc a b ↔ IsNontrivialZetaZero z ∧ a < z.im ∧ z.im ≤ b := by
  simp only [zetaZeroSetIoc, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
    Complex.mem_reProdIm, Set.mem_Icc, mem_riemannZetaZeros, max_eq_left ha]
  constructor
  · rintro ⟨⟨⟨_, _⟩, hz0⟩, hgt, hle⟩
    have him_pos : 0 < z.im := lt_of_le_of_lt ha hgt
    exact ⟨(isNontrivialZetaZero_iff_of_im_ne_zero (ne_of_gt him_pos)).mpr hz0, hgt, hle⟩
  · rintro ⟨hnt, hgt, hle⟩
    have him_pos : 0 < z.im := lt_of_le_of_lt ha hgt
    obtain ⟨hre0, hre1⟩ := nontrivialZero_re_mem_Ioo hnt
    have him32 := nontrivialZero_im_gt_three_halves_of_pos hnt him_pos
    refine ⟨⟨⟨⟨le_of_lt hre0, le_of_lt hre1⟩, ⟨by linarith, le_trans hle (le_max_left b 1)⟩⟩, hnt.1⟩,
      hgt, hle⟩

@[simp]
theorem mem_zetaZeroSetUpTo {T : ℝ} {z : ℂ} :
    z ∈ zetaZeroSetUpTo T ↔ IsNontrivialZetaZero z ∧ 0 < z.im ∧ z.im ≤ T :=
  mem_zetaZeroSetIoc le_rfl

/-- Multiplicity-counted number `N(T)` of nontrivial zeros with `0 < Im(ρ) ≤ T`. -/
def zetaCountUpTo (T : ℝ) : ℕ :=
  ∑ ρ ∈ zetaZeroSetUpTo T, zetaZeroMult ρ

theorem zetaZeroSetUpTo_eq_empty_of_le {T : ℝ} (hT : T ≤ 3 / 2) :
    zetaZeroSetUpTo T = ∅ := by
  ext z
  simp only [mem_zetaZeroSetUpTo, Finset.notMem_empty, iff_false, not_and]
  intro hnt him0 himT
  linarith [nontrivialZero_im_gt_three_halves_of_pos hnt him0]

theorem zetaCountUpTo_eq_zero_of_le {T : ℝ} (hT : T ≤ 3 / 2) :
    zetaCountUpTo T = 0 := by
  simp [zetaCountUpTo, zetaZeroSetUpTo_eq_empty_of_le hT]

theorem zetaZeroSetUpTo_union_Ioc {T₁ T₂ : ℝ} (h₀ : 0 ≤ T₁) (h₁₂ : T₁ ≤ T₂) :
    zetaZeroSetUpTo T₂ = zetaZeroSetUpTo T₁ ∪ zetaZeroSetIoc T₁ T₂ ∧
      Disjoint (zetaZeroSetUpTo T₁) (zetaZeroSetIoc T₁ T₂) := by
  constructor
  · ext z
    simp only [Finset.mem_union, mem_zetaZeroSetUpTo, mem_zetaZeroSetIoc h₀]
    constructor
    · rintro ⟨hnt, him0, him2⟩
      by_cases h1 : z.im ≤ T₁
      · exact Or.inl ⟨hnt, him0, h1⟩
      · exact Or.inr ⟨hnt, lt_of_not_ge h1, him2⟩
    · rintro (⟨hnt, him0, him1⟩ | ⟨hnt, him1, him2⟩)
      · exact ⟨hnt, him0, le_trans him1 h₁₂⟩
      · exact ⟨hnt, lt_of_le_of_lt h₀ him1, him2⟩
  · rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [mem_zetaZeroSetUpTo] at hz1
    rw [mem_zetaZeroSetIoc h₀] at hz2
    linarith

theorem zetaCountUpTo_mono {T₁ T₂ : ℝ} (h₁₂ : T₁ ≤ T₂) :
    zetaCountUpTo T₁ ≤ zetaCountUpTo T₂ := by
  by_cases h1 : T₁ ≤ 0
  · rw [zetaCountUpTo_eq_zero_of_le (by linarith)]; exact Nat.zero_le _
  · obtain ⟨hu, hdisj⟩ := zetaZeroSetUpTo_union_Ioc (le_of_lt (lt_of_not_ge h1)) h₁₂
    unfold zetaCountUpTo
    rw [hu, Finset.sum_union hdisj]
    exact Nat.le_add_right _ _

theorem zetaCountUpTo_sub_eq_sum_Ioc {T₁ T₂ : ℝ} (h₀ : 0 ≤ T₁) (h₁₂ : T₁ ≤ T₂) :
    zetaCountUpTo T₂ - zetaCountUpTo T₁ = ∑ ρ ∈ zetaZeroSetIoc T₁ T₂, zetaZeroMult ρ := by
  obtain ⟨hu, hdisj⟩ := zetaZeroSetUpTo_union_Ioc h₀ h₁₂
  unfold zetaCountUpTo
  rw [hu, Finset.sum_union hdisj, Nat.add_sub_cancel_left]

/-! ## Part 4: Lexicographic Ordinate-Sorted Multiplicity Enumeration (`zetaZeroAtOfUnbdd`) -/

/-- Total lexicographic order on `ℂ` sorting first by imaginary part (`im`), breaking ties by `re`. -/
def imReLe (z₁ z₂ : ℂ) : Prop :=
  z₁.im < z₂.im ∨ (z₁.im = z₂.im ∧ z₁.re ≤ z₂.re)

instance : DecidableRel imReLe := fun z₁ z₂ => by
  unfold imReLe; infer_instance

instance : IsTrans ℂ imReLe where
  trans a b c hab hbc := by
    unfold imReLe at hab hbc ⊢
    rcases hab with h1 | ⟨h1e, h1r⟩ <;> rcases hbc with h2 | ⟨h2e, h2r⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h2e ▸ h1)
    · exact Or.inl (h1e.symm ▸ h2)
    · exact Or.inr ⟨h1e.trans h2e, le_trans h1r h2r⟩

instance : Std.Antisymm imReLe where
  antisymm a b hab hba := by
    unfold imReLe at hab hba
    rcases hab with h1 | ⟨h1e, h1r⟩ <;> rcases hba with h2 | ⟨h2e, h2r⟩
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exact Complex.ext (le_antisymm h1r h2r) h1e

instance : Std.Total imReLe where
  total a b := by
    unfold imReLe
    rcases lt_trichotomy a.im b.im with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a.re b.re with hre | hre
      · exact Or.inl (Or.inr ⟨heq, hre⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hre⟩)
    · exact Or.inr (Or.inl hgt)

lemma im_le_of_imReLe {z₁ z₂ : ℂ} (h : imReLe z₁ z₂) : z₁.im ≤ z₂.im := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Multiplicity-expanded sorted list of nontrivial zeros in the unit strip `(k, k + 1]`. -/
def zerosInUnitStrip (k : ℕ) : List ℂ :=
  ((zetaZeroSetIoc (k : ℝ) ((k : ℝ) + 1)).sort imReLe).flatMap
    (fun ρ => List.replicate (zetaZeroMult ρ) ρ)

/-- Multiplicity-expanded sorted list of nontrivial zeros in `(0, K]`. -/
def zerosUpToList (K : ℕ) : List ℂ :=
  (List.range K).flatMap zerosInUnitStrip

lemma mem_zerosInUnitStrip_iff {k : ℕ} {z : ℂ} :
    z ∈ zerosInUnitStrip k ↔ z ∈ zetaZeroSetIoc (k : ℝ) ((k : ℝ) + 1) := by
  unfold zerosInUnitStrip
  simp only [List.mem_flatMap, Finset.mem_sort, List.mem_replicate]
  constructor
  · rintro ⟨ρ, hρ, ⟨_, rfl⟩⟩; exact hρ
  · intro hz
    have hnt := (mem_zetaZeroSetIoc (Nat.cast_nonneg k)).mp hz |>.1
    exact ⟨z, hz, ⟨ne_of_gt ((zetaZeroMult_pos_iff hnt.2.2).mpr hnt.1), rfl⟩⟩

lemma list_sum_map_toList {M : Type*} [AddCommMonoid M] (S : Finset ℂ) (g : ℂ → M) :
    (S.toList.map g).sum = ∑ ρ ∈ S, g ρ := by
  calc
    (S.toList.map g).sum = ((S.toList.map g : Multiset M)).sum := (Multiset.sum_coe _).symm
    _ = (S.1.map g).sum := by rw [← Multiset.map_coe, Finset.coe_toList]
    _ = ∑ ρ ∈ S, g ρ := rfl

lemma length_zerosInUnitStrip (k : ℕ) :
    (zerosInUnitStrip k).length = ∑ ρ ∈ zetaZeroSetIoc (k : ℝ) ((k : ℝ) + 1), zetaZeroMult ρ := by
  unfold zerosInUnitStrip
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  have hperm := Finset.sort_perm_toList (zetaZeroSetIoc (k : ℝ) ((k : ℝ) + 1)) imReLe
  rw [(hperm.map zetaZeroMult).sum_eq, list_sum_map_toList]

lemma length_zerosUpToList (K : ℕ) :
    (zerosUpToList K).length = zetaCountUpTo (K : ℝ) := by
  induction K with
  | zero =>
    rw [Nat.cast_zero, zetaCountUpTo_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    simp [zerosUpToList]
  | succ K ih =>
    rw [zerosUpToList, List.range_succ, List.flatMap_append, List.length_append,
      List.flatMap_singleton]
    change (zerosUpToList K).length + (zerosInUnitStrip K).length = zetaCountUpTo ((K + 1 : ℕ) : ℝ)
    rw [ih, length_zerosInUnitStrip]
    have hsub := zetaCountUpTo_sub_eq_sum_Ioc (Nat.cast_nonneg K)
      (by linarith : (K : ℝ) ≤ (K : ℝ) + 1)
    have hmono := zetaCountUpTo_mono (by linarith : (K : ℝ) ≤ (K : ℝ) + 1)
    push_cast
    omega

lemma zerosUpToList_prefix {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    zerosUpToList K₁ <+: zerosUpToList K₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold zerosUpToList
  rw [List.range_add, List.flatMap_append]
  exact List.prefix_append _ _

lemma pairwise_im_le_flatMap_replicate {L : List ℂ} (hL : L.Pairwise imReLe) :
    (L.flatMap (fun ρ => List.replicate (zetaZeroMult ρ) ρ)).Pairwise
      (fun z₁ z₂ => z₁.im ≤ z₂.im) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.pairwise_cons] at hL
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ih hL.2, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro z₁ hz₁ z₂ hz₂
      rw [List.mem_replicate] at hz₁
      rw [List.mem_flatMap] at hz₂
      rcases hz₂ with ⟨b, hb, hz₂_rep⟩
      rw [List.mem_replicate] at hz₂_rep
      rw [hz₁.2, hz₂_rep.2]
      exact im_le_of_imReLe (hL.1 b hb)

lemma pairwise_im_le_zerosUpToList (K : ℕ) :
    (zerosUpToList K).Pairwise (fun z₁ z₂ => z₁.im ≤ z₂.im) := by
  induction K with
  | zero => simp [zerosUpToList]
  | succ K ih =>
    unfold zerosUpToList
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.pairwise_append]
    refine ⟨ih, pairwise_im_le_flatMap_replicate (Finset.pairwise_sort _ imReLe), ?_⟩
    intro z₁ hz₁ z₂ hz₂
    change z₁ ∈ zerosUpToList K at hz₁
    unfold zerosUpToList at hz₁
    rw [List.mem_flatMap] at hz₁
    rcases hz₁ with ⟨k, hk_mem, hz₁_k⟩
    have hk_lt : k < K := List.mem_range.mp hk_mem
    have hz₁_im := (mem_zetaZeroSetIoc (Nat.cast_nonneg k)).mp (mem_zerosInUnitStrip_iff.mp hz₁_k)
    have hz₂_im := (mem_zetaZeroSetIoc (Nat.cast_nonneg K)).mp (mem_zerosInUnitStrip_iff.mp hz₂)
    have hk_le : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hk_lt
    linarith [hz₁_im.2.2, hz₂_im.2.1]

lemma pairwise_getElem_lt_length_filter {L : List ℂ}
    (hL : L.Pairwise (fun z₁ z₂ => z₁.im ≤ z₂.im)) (T : ℝ)
    (i : ℕ) (hi : i < L.length) :
    i < (L.filter (fun z => decide (z.im ≤ T))).length ↔ (L[i]'hi).im ≤ T := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    rw [List.pairwise_cons] at hL
    by_cases ha : a.im ≤ T
    · have hcons : (a :: tl).filter (fun z : ℂ => decide (z.im ≤ T)) =
          a :: tl.filter (fun z : ℂ => decide (z.im ≤ T)) := by
        simp [ha]
      rw [hcons, List.length_cons]
      cases i with
      | zero => simp [ha]
      | succ j =>
        have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
        rw [Nat.succ_lt_succ_iff, ih hL.2 j hj]
        rfl
    · have hall_false : ∀ b ∈ tl, decide (b.im ≤ T) = false := by
        intro b hb
        rw [decide_eq_false_iff_not]
        intro hbT
        exact ha (le_trans (hL.1 b hb) hbT)
      have hfilt_nil : (a :: tl).filter (fun z => decide (z.im ≤ T)) = [] := by
        have hcons : (a :: tl).filter (fun z : ℂ => decide (z.im ≤ T)) =
            tl.filter (fun z : ℂ => decide (z.im ≤ T)) := by
          simp [ha]
        rw [hcons]
        exact List.filter_eq_nil_iff.mpr fun b hb => by simp [hall_false b hb]
      rw [hfilt_nil, List.length_nil]
      simp only [Nat.not_lt_zero, false_iff]
      cases i with
      | zero => exact ha
      | succ j =>
        have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
        have hmem : tl[j]'hj ∈ tl := List.getElem_mem hj
        intro hle
        exact ha (le_trans (hL.1 _ hmem) hle)

lemma filter_zerosInUnitStrip_im_le (k : ℕ) (T : ℝ) :
    ((zerosInUnitStrip k).filter (fun z => decide (z.im ≤ T))).length =
      ∑ ρ ∈ (zetaZeroSetIoc (k : ℝ) ((k : ℝ) + 1)).filter (fun ρ => ρ.im ≤ T), zetaZeroMult ρ := by
  unfold zerosInUnitStrip
  let S := zetaZeroSetIoc (k : ℝ) ((k : ℝ) + 1)
  have haux : ∀ L : List ℂ,
      ((L.flatMap (fun ρ => List.replicate (zetaZeroMult ρ) ρ)).filter
        (fun z => decide (z.im ≤ T))).length =
      ((L.filter (fun ρ => decide (ρ.im ≤ T))).map zetaZeroMult).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append, ih]
      by_cases ha : a.im ≤ T
      · have hc : (a :: tl).filter (fun ρ : ℂ => decide (ρ.im ≤ T)) =
            a :: tl.filter (fun ρ : ℂ => decide (ρ.im ≤ T)) := by simp [ha]
        have hrep : (List.replicate (zetaZeroMult a) a).filter (fun z : ℂ => decide (z.im ≤ T)) =
            List.replicate (zetaZeroMult a) a := by simp [ha]
        rw [hc, hrep, List.map_cons, List.sum_cons, List.length_replicate]
      · have hc : (a :: tl).filter (fun ρ : ℂ => decide (ρ.im ≤ T)) =
            tl.filter (fun ρ : ℂ => decide (ρ.im ≤ T)) := by simp [ha]
        have hrep : (List.replicate (zetaZeroMult a) a).filter (fun z : ℂ => decide (z.im ≤ T)) =
            [] := by simp [ha]
        rw [hc, hrep, List.length_nil, zero_add]
  rw [haux]
  have hperm := (Finset.sort_perm_toList S imReLe).filter (fun ρ => decide (ρ.im ≤ T))
  rw [(hperm.map zetaZeroMult).sum_eq]
  have htoList_filt : List.Perm (S.toList.filter (fun ρ => decide (ρ.im ≤ T)))
      (S.filter (fun ρ => ρ.im ≤ T)).toList :=
    (List.perm_ext_iff_of_nodup ((Finset.nodup_toList S).filter _)
      (Finset.nodup_toList _)).mpr fun x => by simp
  rw [(htoList_filt.map zetaZeroMult).sum_eq, list_sum_map_toList]

lemma filter_zerosUpToList_length_eq_zetaCountUpTo {T : ℝ} (_hT : 0 ≤ T)
    {K : ℕ} (hTK : T ≤ (K : ℝ)) :
    ((zerosUpToList K).filter (fun z => decide (z.im ≤ T))).length = zetaCountUpTo T := by
  have h_sum_strips : ∀ M : ℕ,
      ((zerosUpToList M).filter (fun z => decide (z.im ≤ T))).length =
        ∑ k ∈ Finset.range M,
          ∑ ρ ∈ (zetaZeroSetIoc (k : ℝ) ((k : ℝ) + 1)).filter (fun ρ => ρ.im ≤ T),
            zetaZeroMult ρ := by
    intro M
    induction M with
    | zero => simp [zerosUpToList]
    | succ M ih =>
      rw [zerosUpToList, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.filter_append, List.length_append]
      change ((zerosUpToList M).filter (fun z => decide (z.im ≤ T))).length +
        ((zerosInUnitStrip M).filter (fun z => decide (z.im ≤ T))).length = _
      rw [ih, Finset.sum_range_succ, filter_zerosInUnitStrip_im_le]
  rw [h_sum_strips K, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_zetaZeroSetUpTo]
    constructor
    · rintro ⟨k, _, hz_k, hzT⟩
      obtain ⟨hnt, hgt, _⟩ := (mem_zetaZeroSetIoc (Nat.cast_nonneg k)).mp hz_k
      exact ⟨hnt, lt_of_le_of_lt (Nat.cast_nonneg k) hgt, hzT⟩
    · rintro ⟨hnt, him0, hzT⟩
      let k : ℕ := ⌊z.im - 1⌋₊
      have him32 := nontrivialZero_im_gt_three_halves_of_pos hnt him0
      -- Simpler strip index: `k = if z.im = ⌊z.im⌋₊ then ⌊z.im⌋₊ - 1 else ⌊z.im⌋₊`!
      let j : ℕ := if z.im = (⌊z.im⌋₊ : ℝ) then ⌊z.im⌋₊ - 1 else ⌊z.im⌋₊
      have hfl_ge1 : 1 ≤ ⌊z.im⌋₊ := (Nat.one_le_floor_iff z.im).mpr (by linarith)
      have hj_bounds : (j : ℝ) < z.im ∧ z.im ≤ (j : ℝ) + 1 := by
        dsimp [j]
        split_ifs with heq
        · rw [Nat.cast_sub hfl_ge1, Nat.cast_one]
          exact ⟨by linarith, by linarith⟩
        · have hle : (⌊z.im⌋₊ : ℝ) ≤ z.im := Nat.floor_le (le_of_lt him0)
          exact ⟨lt_of_le_of_ne hle (Ne.symm heq), le_of_lt (Nat.lt_floor_add_one z.im)⟩
      have hj_lt_K : j < K := by
        by_contra hge
        have : (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_of_not_gt hge
        linarith [hj_bounds.1]
      exact ⟨j, hj_lt_K,
        (mem_zetaZeroSetIoc (Nat.cast_nonneg j)).mpr ⟨hnt, hj_bounds.1, hj_bounds.2⟩, hzT⟩
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_filter] at hz₁ hz₂
    have h1 := (mem_zetaZeroSetIoc (Nat.cast_nonneg k₁)).mp hz₁.1
    have h2 := (mem_zetaZeroSetIoc (Nat.cast_nonneg k₂)).mp hz₂.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      linarith [h1.2.2, h2.2.1]
    · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      linarith [h2.2.2, h1.2.1]

/-- Given `∀ M, ∃ K, M < zetaCountUpTo K` (proved unconditionally in `ZeroCountingRvM`),
constructs the complete ordinate-ordered multiplicity-counted sequence `ℕ → ℂ` of upper-half-plane
nontrivial zeros. -/
def zetaZeroAtOfUnbdd (h_unbdd : ∀ M : ℕ, ∃ K : ℕ, M < zetaCountUpTo (K : ℝ)) (idx : ℕ) : ℂ :=
  let K := Nat.find (h_unbdd idx)
  have hlen : idx < (zerosUpToList K).length := by
    rw [length_zerosUpToList]; exact Nat.find_spec (h_unbdd idx)
  (zerosUpToList K)[idx]'hlen

lemma zetaZeroAtOfUnbdd_eq_getElem (h_unbdd : ∀ M : ℕ, ∃ K : ℕ, M < zetaCountUpTo (K : ℝ))
    (idx K : ℕ) (hlen : idx < (zerosUpToList K).length) :
    zetaZeroAtOfUnbdd h_unbdd idx = (zerosUpToList K)[idx]'hlen := by
  unfold zetaZeroAtOfUnbdd
  dsimp only
  set K₀ := Nat.find (h_unbdd idx)
  have hlen₀ : idx < (zerosUpToList K₀).length := by
    rw [length_zerosUpToList]; exact Nat.find_spec (h_unbdd idx)
  rcases le_total K₀ K with hle | hle
  · exact (zerosUpToList_prefix hle).getElem hlen₀
  · exact ((zerosUpToList_prefix hle).getElem hlen).symm

theorem zetaZeroAtOfUnbdd_spec (h_unbdd : ∀ M : ℕ, ∃ K : ℕ, M < zetaCountUpTo (K : ℝ))
    (idx : ℕ) :
    IsNontrivialZetaZero (zetaZeroAtOfUnbdd h_unbdd idx) ∧
      (1 : ℝ) < (zetaZeroAtOfUnbdd h_unbdd idx).im := by
  obtain ⟨K, hK⟩ := h_unbdd idx
  have hlen : idx < (zerosUpToList K).length := by rwa [length_zerosUpToList]
  rw [zetaZeroAtOfUnbdd_eq_getElem h_unbdd idx K hlen]
  have hmem : (zerosUpToList K)[idx]'hlen ∈ zerosUpToList K := List.getElem_mem hlen
  unfold zerosUpToList at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨k, _, hmem_k⟩
  obtain ⟨hnt, hgt, _⟩ := (mem_zetaZeroSetIoc (Nat.cast_nonneg k)).mp
    (mem_zerosInUnitStrip_iff.mp hmem_k)
  have him0 : 0 < ((zerosUpToList K)[idx]'hlen).im := lt_of_le_of_lt (Nat.cast_nonneg k) hgt
  have him32 : (3 / 2 : ℝ) < ((zerosUpToList K)[idx]'hlen).im :=
    nontrivialZero_im_gt_three_halves_of_pos hnt him0
  exact ⟨hnt, by linarith⟩

theorem zetaCountUpTo_iff_of_unbdd (h_unbdd : ∀ M : ℕ, ∃ K : ℕ, M < zetaCountUpTo (K : ℝ))
    (T : ℝ) (hT : 0 < T) (idx : ℕ) :
    idx < zetaCountUpTo T ↔ (zetaZeroAtOfUnbdd h_unbdd idx).im ≤ T := by
  obtain ⟨K₁, hK₁⟩ := h_unbdd idx
  let K : ℕ := max K₁ (⌊T⌋₊ + 1)
  have hTK : T ≤ (K : ℝ) := by
    have h1 : T ≤ (⌊T⌋₊ : ℝ) + 1 := le_of_lt (Nat.lt_floor_add_one T)
    have h2 : ((⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right K₁ (⌊T⌋₊ + 1)
    push_cast at h2
    linarith
  have hlen : idx < (zerosUpToList K).length := by
    rw [length_zerosUpToList]
    exact lt_of_lt_of_le hK₁ (zetaCountUpTo_mono (by exact_mod_cast le_max_left K₁ (⌊T⌋₊ + 1)))
  rw [zetaZeroAtOfUnbdd_eq_getElem h_unbdd idx K hlen,
    ← filter_zerosUpToList_length_eq_zetaCountUpTo (le_of_lt hT) hTK]
  exact pairwise_getElem_lt_length_filter (pairwise_im_le_zerosUpToList K) T idx hlen

theorem sum_range_zetaZeroAtOfUnbdd_eq {M : Type*} [AddCommMonoid M]
    (h_unbdd : ∀ N : ℕ, ∃ K : ℕ, N < zetaCountUpTo (K : ℝ))
    {T : ℝ} (hT : 0 < T) (f : ℂ → M) :
    ∑ idx ∈ Finset.range (zetaCountUpTo T), f (zetaZeroAtOfUnbdd h_unbdd idx) =
      ∑ ρ ∈ zetaZeroSetUpTo T, (zetaZeroMult ρ) • f ρ := by
  obtain ⟨K₁, hK₁⟩ := h_unbdd (zetaCountUpTo T)
  let K : ℕ := max K₁ (⌊T⌋₊ + 1)
  have hTK : T ≤ (K : ℝ) := by
    have h1 : T ≤ (⌊T⌋₊ : ℝ) + 1 := le_of_lt (Nat.lt_floor_add_one T)
    have h2 : ((⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right K₁ (⌊T⌋₊ + 1)
    push_cast at h2; linarith
  have hNT_lt_len : zetaCountUpTo T < (zerosUpToList K).length := by
    rw [length_zerosUpToList]
    exact lt_of_lt_of_le hK₁ (zetaCountUpTo_mono (by exact_mod_cast le_max_left K₁ (⌊T⌋₊ + 1)))
  let L := zerosUpToList K
  have hpair := pairwise_im_le_zerosUpToList K
  have hfilt_len := filter_zerosUpToList_length_eq_zetaCountUpTo (le_of_lt hT) hTK
  -- Notice `L.filter (decide (z.im ≤ T)) = L.take (zetaCountUpTo T)` because all `i < N(T)` satisfy `L[i].im ≤ T` and all `i ≥ N(T)` satisfy `¬(L[i].im ≤ T)`!
  have hfilt_eq_take : L.filter (fun z => decide (z.im ≤ T)) = L.take (zetaCountUpTo T) := by
    have h_iff : ∀ (i : ℕ) (hi : i < L.length),
        i < zetaCountUpTo T ↔ decide ((L[i]'hi).im ≤ T) = true := by
      intro i hi
      rw [← hfilt_len, decide_eq_true_eq]
      exact pairwise_getElem_lt_length_filter hpair T i hi
    -- Prove for any list `xs` and `n ≤ xs.length` with `(∀ i < xs.length, i < n ↔ p xs[i] = true)` that `xs.filter p = xs.take n`:
    have hgen : ∀ (xs : List ℂ) (n : ℕ), n ≤ xs.length →
        (∀ (i : ℕ) (hi : i < xs.length), i < n ↔ decide ((xs[i]'hi).im ≤ T) = true) →
        xs.filter (fun z => decide (z.im ≤ T)) = xs.take n := by
      intro xs
      induction xs with
      | nil => intro n hn _; simp [Nat.le_zero.mp hn]
      | cons a tl ih =>
        intro n hn hcond
        cases n with
        | zero =>
          simp only [List.take_zero]
          refine List.filter_eq_nil_iff.mpr fun b hb => ?_
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hf := (hcond i hi).not.mp (by omega)
          simpa using hf
        | succ m =>
          have ha_true : decide (a.im ≤ T) = true := (hcond 0 (by simp)).mp (Nat.zero_lt_succ m)
          have ha_le : a.im ≤ T := of_decide_eq_true ha_true
          have hc : (a :: tl).filter (fun z : ℂ => decide (z.im ≤ T)) =
              a :: tl.filter (fun z : ℂ => decide (z.im ≤ T)) := by simp [ha_le]
          rw [hc, List.take_succ_cons]
          congr 1
          refine ih m (Nat.le_of_succ_le_succ hn) fun i hi => ?_
          simpa [Nat.succ_lt_succ_iff] using hcond (i + 1) (Nat.succ_lt_succ hi)
    exact hgen L (zetaCountUpTo T) (le_of_lt hNT_lt_len) h_iff
  have hsum_take : ∑ idx ∈ Finset.range (zetaCountUpTo T), f (zetaZeroAtOfUnbdd h_unbdd idx) =
      ((L.take (zetaCountUpTo T)).map f).sum := by
    have htake_sum : ∀ n : ℕ, n ≤ L.length →
        ∑ idx ∈ Finset.range n,
          (if h : idx < L.length then f (L[idx]'h) else 0) = ((L.take n).map f).sum := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ihn =>
        have hn_lt : n < L.length := hn
        rw [Finset.sum_range_succ, ihn (le_of_lt hn_lt)]
        simp only [hn_lt, ↓reduceDIte, List.take_succ_eq_append_getElem hn_lt,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [← htake_sum (zetaCountUpTo T) (le_of_lt hNT_lt_len)]
    refine Finset.sum_congr rfl fun idx hidx => ?_
    have hidx_lt : idx < L.length := lt_trans (Finset.mem_range.mp hidx) hNT_lt_len
    simp only [hidx_lt, ↓reduceDIte]
    rw [zetaZeroAtOfUnbdd_eq_getElem h_unbdd idx K hidx_lt]
  rw [hsum_take, ← hfilt_eq_take]
  -- Now evaluate `((L.filter (decide (z.im ≤ T))).map f).sum`:
  have h_sum_strips : ∀ m : ℕ,
      (((zerosUpToList m).filter (fun z => decide (z.im ≤ T))).map f).sum =
        ∑ k ∈ Finset.range m,
          ∑ ρ ∈ (zetaZeroSetIoc (k : ℝ) ((k : ℝ) + 1)).filter (fun ρ => ρ.im ≤ T),
            (zetaZeroMult ρ) • f ρ := by
    intro m
    induction m with
    | zero => simp [zerosUpToList]
    | succ m ih =>
      rw [zerosUpToList, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.filter_append, List.map_append, List.sum_append]
      change (((zerosUpToList m).filter (fun z => decide (z.im ≤ T))).map f).sum +
        (((zerosInUnitStrip m).filter (fun z => decide (z.im ≤ T))).map f).sum = _
      rw [ih, Finset.sum_range_succ]
      congr 1
      unfold zerosInUnitStrip
      let S := zetaZeroSetIoc (m : ℝ) ((m : ℝ) + 1)
      have haux : ∀ xs : List ℂ,
          (((xs.flatMap (fun ρ => List.replicate (zetaZeroMult ρ) ρ)).filter
            (fun z => decide (z.im ≤ T))).map f).sum =
          ((xs.filter (fun ρ => decide (ρ.im ≤ T))).map (fun ρ => (zetaZeroMult ρ) • f ρ)).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons a tl ihtl =>
          rw [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, ihtl]
          by_cases ha : a.im ≤ T
          · have hc : (a :: tl).filter (fun ρ : ℂ => decide (ρ.im ≤ T)) =
                a :: tl.filter (fun ρ : ℂ => decide (ρ.im ≤ T)) := by simp [ha]
            have hrep : (List.replicate (zetaZeroMult a) a).filter
                (fun z : ℂ => decide (z.im ≤ T)) =
                List.replicate (zetaZeroMult a) a := by simp [ha]
            rw [hc, hrep, List.map_cons, List.sum_cons, List.map_replicate,
              List.sum_replicate]
          · have hc : (a :: tl).filter (fun ρ : ℂ => decide (ρ.im ≤ T)) =
                tl.filter (fun ρ : ℂ => decide (ρ.im ≤ T)) := by simp [ha]
            have hrep : (List.replicate (zetaZeroMult a) a).filter
                (fun z : ℂ => decide (z.im ≤ T)) = [] := by simp [ha]
            rw [hc, hrep, List.map_nil, List.sum_nil, zero_add]
      rw [haux]
      have hperm := (Finset.sort_perm_toList S imReLe).filter (fun ρ => decide (ρ.im ≤ T))
      rw [(hperm.map (fun ρ => (zetaZeroMult ρ) • f ρ)).sum_eq]
      have htoList_filt : List.Perm (S.toList.filter (fun ρ => decide (ρ.im ≤ T)))
          (S.filter (fun ρ => ρ.im ≤ T)).toList :=
        (List.perm_ext_iff_of_nodup ((Finset.nodup_toList S).filter _)
          (Finset.nodup_toList _)).mpr fun x => by simp
      rw [(htoList_filt.map (fun ρ => (zetaZeroMult ρ) • f ρ)).sum_eq, list_sum_map_toList]
  dsimp [L]
  rw [h_sum_strips K, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_zetaZeroSetUpTo]
    constructor
    · rintro ⟨k, _, hz_k, hzT⟩
      obtain ⟨hnt, hgt, _⟩ := (mem_zetaZeroSetIoc (Nat.cast_nonneg k)).mp hz_k
      exact ⟨hnt, lt_of_le_of_lt (Nat.cast_nonneg k) hgt, hzT⟩
    · rintro ⟨hnt, him0, hzT⟩
      let j : ℕ := if z.im = (⌊z.im⌋₊ : ℝ) then ⌊z.im⌋₊ - 1 else ⌊z.im⌋₊
      have him32 := nontrivialZero_im_gt_three_halves_of_pos hnt him0
      have hfl_ge1 : 1 ≤ ⌊z.im⌋₊ := (Nat.one_le_floor_iff z.im).mpr (by linarith)
      have hj_bounds : (j : ℝ) < z.im ∧ z.im ≤ (j : ℝ) + 1 := by
        dsimp [j]
        split_ifs with heq
        · rw [Nat.cast_sub hfl_ge1, Nat.cast_one]; exact ⟨by linarith, by linarith⟩
        · have hle : (⌊z.im⌋₊ : ℝ) ≤ z.im := Nat.floor_le (le_of_lt him0)
          exact ⟨lt_of_le_of_ne hle (Ne.symm heq), le_of_lt (Nat.lt_floor_add_one z.im)⟩
      have hj_lt_K : j < K := by
        by_contra hge
        have : (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_of_not_gt hge
        linarith [hj_bounds.1]
      exact ⟨j, hj_lt_K,
        (mem_zetaZeroSetIoc (Nat.cast_nonneg j)).mpr ⟨hnt, hj_bounds.1, hj_bounds.2⟩, hzT⟩
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_filter] at hz₁ hz₂
    have h1 := (mem_zetaZeroSetIoc (Nat.cast_nonneg k₁)).mp hz₁.1
    have h2 := (mem_zetaZeroSetIoc (Nat.cast_nonneg k₂)).mp hz₂.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      linarith [h1.2.2, h2.2.1]
    · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      linarith [h2.2.2, h1.2.1]

/-- **Multiplicity Bridge Identity on `(T₁, T₂]`**:
`∑_{N(T₁) ≤ idx < N(T₂)} f(zeroAt idx) = ∑_{ρ ∈ zetaZeroSetIoc T₁ T₂} mult(ρ) • f(ρ)`. -/
theorem sum_Ico_zetaZeroAtOfUnbdd_eq {G : Type*} [AddCommGroup G]
    (h_unbdd : ∀ N : ℕ, ∃ K : ℕ, N < zetaCountUpTo (K : ℝ))
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (h₁₂ : T₁ ≤ T₂) (f : ℂ → G) :
    ∑ idx ∈ Finset.Ico (zetaCountUpTo T₁) (zetaCountUpTo T₂),
        f (zetaZeroAtOfUnbdd h_unbdd idx) =
      ∑ ρ ∈ zetaZeroSetIoc T₁ T₂, (zetaZeroMult ρ) • f ρ := by
  have hmono := zetaCountUpTo_mono h₁₂
  have hsplit_idx : ∑ idx ∈ Finset.range (zetaCountUpTo T₂), f (zetaZeroAtOfUnbdd h_unbdd idx) =
      (∑ idx ∈ Finset.range (zetaCountUpTo T₁), f (zetaZeroAtOfUnbdd h_unbdd idx)) +
      ∑ idx ∈ Finset.Ico (zetaCountUpTo T₁) (zetaCountUpTo T₂),
        f (zetaZeroAtOfUnbdd h_unbdd idx) :=
    (Finset.sum_range_add_sum_Ico _ hmono).symm
  obtain ⟨hu, hdisj⟩ := zetaZeroSetUpTo_union_Ioc (le_of_lt hT₁) h₁₂
  have hr1 := sum_range_zetaZeroAtOfUnbdd_eq h_unbdd hT₁ f
  have hr2 := sum_range_zetaZeroAtOfUnbdd_eq h_unbdd (lt_of_lt_of_le hT₁ h₁₂) f
  rw [hr2, hr1, hu, Finset.sum_union hdisj] at hsplit_idx
  exact add_left_cancel hsplit_idx.symm

end Kirila2020DiscreteMoments
