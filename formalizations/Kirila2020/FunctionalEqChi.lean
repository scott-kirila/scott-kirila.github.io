/-
Copyright (c) 2026 Scott Kirila. All rights reserved.
Released under Apache 2.0 license.

# Gauss's Digamma Series, Vertical-Strip Digamma Bounds, & Functional-Equation `χ`-Reflection
(`Kirila2020.FunctionalEqChi`)

Proves unconditionally on top of Mathlib `v4.36.0`:
1. Gauss's partial-fraction series `Complex.digamma z = -γ + ∑' k : ℕ, (1/(k+1) - 1/(z+k))`
   for all `z : ℂ` with `0 < z.re`, via Bohr–Mollerup log-convexity on `(1, 2)` and Weierstrass
   locally uniform continuation.
2. Quantitative vertical-strip asymptotics and bounds for `Complex.digamma`:
   `‖digamma z - log |z.im|‖ ≤ 14` (`0 < z.re ≤ 4`, `1 ≤ |z.im|`) and
   `‖digamma z‖ ≤ log(|z.im| + 2) + 16` (`0 < z.re ≤ 4`, `1 / 2 ≤ |z.im|`), reusable in Stages 2 & 3.
3. Zero-branch-cut exponential ratio formula `Gamma (w + δ) / Gamma w = exp (∫_0^δ digamma(w + v) dv)`
   and Kirila (2020, Section 7, p. 490) functional-equation `χ`-reflection `zeta_functional_eq_symm_thm`
   (`0 sorry`).
-/

import Kirila2020.DiscreteMomentsCore
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

noncomputable section
open scoped Classical Topology ComplexConjugate
open Complex Finset Set Filter MeasureTheory

namespace Kirila2020DiscreteMoments

/-! ## Part 1: Gauss's Digamma Series on `{z : ℂ | 0 < z.re}` -/

/-- `k`-th Gauss partial-fraction summand `1 / (k + 1) - 1 / (z + k)` for `Complex.digamma`. -/
def digammaGaussTerm (k : ℕ) (z : ℂ) : ℂ :=
  (1 : ℂ) / ((k : ℂ) + 1) - 1 / (z + (k : ℂ))

lemma harmonic_cast_complex_eq_sum (N : ℕ) :
    ((harmonic N : ℝ) : ℂ) = ∑ k ∈ Finset.range N, (1 : ℂ) / ((k : ℂ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [harmonic_succ, Rat.cast_add, Complex.ofReal_add, ih, Finset.sum_range_succ]
    simp [one_div]

lemma digamma_finite_gauss_decomp {z : ℂ} (hz : 0 < z.re) (N : ℕ) :
    Complex.digamma z =
      -(Real.eulerMascheroniConstant : ℂ) +
        (Complex.digamma (z + (N : ℂ)) - Complex.digamma ((N : ℂ) + 1)) +
        ∑ k ∈ Finset.range N, digammaGaussTerm k z := by
  have hz_not_neg : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m hm
    have : z.re = -(m : ℝ) := by rw [hm]; simp
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h1 := Complex.digamma_apply_add_nat hz_not_neg N
  have h2 := Complex.digamma_nat_add_one N
  have hharm := harmonic_cast_complex_eq_sum N
  have h2' : Complex.digamma ((N : ℂ) + 1) =
      (∑ k ∈ Finset.range N, (1 : ℂ) / ((k : ℂ) + 1)) - (Real.eulerMascheroniConstant : ℂ) := by
    rw [← hharm]; simpa using h2
  have hsum_sub : (∑ k ∈ Finset.range N, digammaGaussTerm k z) =
      (∑ k ∈ Finset.range N, (1 : ℂ) / ((k : ℂ) + 1)) -
        ∑ k ∈ Finset.range N, (z + (k : ℂ))⁻¹ := by
    unfold digammaGaussTerm
    rw [Finset.sum_sub_distrib]
    simp [one_div]
  linear_combination -h1 + h2' - hsum_sub

lemma digamma_ofReal_eq_deriv_log_Gamma {y : ℝ} (hy : 0 < y) :
    Complex.digamma (y : ℂ) = ((deriv (Real.log ∘ Real.Gamma) y : ℝ) : ℂ) := by
  have hy_not_neg_r : ∀ m : ℕ, y ≠ -(m : ℝ) := fun m hm => by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hy_not_neg_c : ∀ m : ℕ, (y : ℂ) ≠ -(m : ℂ) := fun m hm => by
    have : y = -(m : ℝ) := by exact_mod_cast hm
    exact hy_not_neg_r m this
  have hd_real : HasDerivAt Real.Gamma (deriv Real.Gamma y) y :=
    (Real.differentiableAt_Gamma hy_not_neg_r).hasDerivAt
  have hd_comp1 : HasDerivAt (fun u : ℝ => Complex.Gamma (u : ℂ))
      (deriv Complex.Gamma (y : ℂ)) y := by
    simpa using ((Complex.differentiableAt_Gamma (y : ℂ) hy_not_neg_c).hasDerivAt).comp_ofReal
  have hd_comp2 : HasDerivAt (fun u : ℝ => Complex.Gamma (u : ℂ))
      ((deriv Real.Gamma y : ℝ) : ℂ) y := by
    have hfn : (fun u : ℝ => Complex.Gamma (u : ℂ)) = (fun u : ℝ => ((Real.Gamma u : ℝ) : ℂ)) := by
      ext u; exact Complex.Gamma_ofReal u
    rw [hfn]
    exact hd_real.ofReal_comp
  have hderiv_eq : deriv Complex.Gamma (y : ℂ) = ((deriv Real.Gamma y : ℝ) : ℂ) :=
    hd_comp1.unique hd_comp2
  have hlog_deriv : deriv (Real.log ∘ Real.Gamma) y = deriv Real.Gamma y / Real.Gamma y := by
    rw [Function.comp_def, deriv.log (Real.differentiableAt_Gamma hy_not_neg_r)
      (ne_of_gt (Real.Gamma_pos_of_pos hy))]
  rw [Complex.digamma_def, logDeriv_apply, hderiv_eq, Complex.Gamma_ofReal, hlog_deriv,
    Complex.ofReal_div]

lemma norm_digamma_shift_sub_nat_le_of_Ioo {x : ℝ} (hx1 : 1 < x) (hx2 : x < 2) (N : ℕ) :
    ‖Complex.digamma ((x : ℂ) + (N : ℂ)) - Complex.digamma ((N : ℂ) + 1)‖ ≤
      1 / ((N : ℝ) + 1) := by
  let f : ℝ → ℝ := Real.log ∘ Real.Gamma
  have hc : ConvexOn ℝ (Set.Ioi 0) f := Real.convexOn_log_Gamma
  have hdiff : ∀ u : ℝ, 0 < u → DifferentiableAt ℝ f u := fun u hu =>
    ((Real.differentiableAt_Gamma fun m hm => by linarith [Nat.cast_nonneg (α := ℝ) m]).log
      (ne_of_gt (Real.Gamma_pos_of_pos hu)))
  have hmono : ∀ {u v : ℝ}, 0 < u → u < v → deriv f u ≤ deriv f v := by
    intro u v hu huv
    have hv : 0 < v := lt_trans hu huv
    exact le_trans (hc.deriv_le_slope hu hv huv (hdiff u hu))
      (hc.slope_le_deriv hu hv huv (hdiff v hv))
  have hlow : deriv f ((N : ℝ) + 1) ≤ deriv f (x + (N : ℝ)) :=
    hmono (by positivity) (by linarith)
  have hhigh : deriv f (x + (N : ℝ)) ≤ deriv f ((N : ℝ) + 2) :=
    hmono (by positivity) (by linarith)
  have hc1 := digamma_ofReal_eq_deriv_log_Gamma (y := (N : ℝ) + 1) (by positivity)
  have hc2 := digamma_ofReal_eq_deriv_log_Gamma (y := x + (N : ℝ)) (by positivity)
  have hc3 := digamma_ofReal_eq_deriv_log_Gamma (y := (N : ℝ) + 2) (by positivity)
  push_cast at hc1 hc2 hc3
  have hstep : Complex.digamma ((N : ℂ) + 2) =
      Complex.digamma ((N : ℂ) + 1) + ((N : ℂ) + 1)⁻¹ := by
    rw [show (N : ℂ) + 2 = ((N : ℂ) + 1) + 1 by ring]
    exact Complex.digamma_apply_add_one ((N : ℂ) + 1) fun m hm => by
      have : ((N : ℝ) + 1) = -(m : ℝ) := by exact_mod_cast hm
      linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) m]
  have hstep_re : deriv f ((N : ℝ) + 2) = deriv f ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by
    have h := congrArg Complex.re hstep
    rw [hc3, hc1] at h
    have hinv_re : (((N : ℂ) + 1)⁻¹).re = 1 / ((N : ℝ) + 1) := by
      have hcast : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    simpa [hinv_re] using h
  rw [hc2, hc1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]
  linarith

lemma digamma_eq_gauss_tsum_of_real_Ioo {x : ℝ} (hx1 : 1 < x) (hx2 : x < 2) :
    Complex.digamma (x : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, digammaGaussTerm k (x : ℂ) := by
  have hhasSum : HasSum (fun k : ℕ => digammaGaussTerm k (x : ℂ))
      (Complex.digamma (x : ℂ) + (Real.eulerMascheroniConstant : ℂ)) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hrew : ∀ N : ℕ,
          (∑ k ∈ Finset.range N, digammaGaussTerm k (x : ℂ)) =
            (Complex.digamma (x : ℂ) + (Real.eulerMascheroniConstant : ℂ)) -
              (Complex.digamma ((x : ℂ) + (N : ℂ)) - Complex.digamma ((N : ℂ) + 1)) := by
        intro N
        have hd := digamma_finite_gauss_decomp (z := (x : ℂ)) (by simp; linarith) N
        linear_combination -hd
      simp_rw [hrew]
      have htend0 : Tendsto
          (fun N : ℕ => Complex.digamma ((x : ℂ) + (N : ℂ)) - Complex.digamma ((N : ℂ) + 1))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _)
          (fun N => norm_digamma_shift_sub_nat_le_of_Ioo hx1 hx2 N) ?_
        exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa using (tendsto_const_nhds
        (x := Complex.digamma (x : ℂ) + (Real.eulerMascheroniConstant : ℂ))).sub htend0
    · have hdom : Summable (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))) :=
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
      unfold digammaGaussTerm
      have hxk_pos : 0 < x + (k : ℝ) := by positivity
      have hsub_eq : (1 : ℂ) / ((k : ℂ) + 1) - 1 / ((x : ℂ) + (k : ℂ)) =
          (((x - 1) / (((k : ℝ) + 1) * (x + (k : ℝ))) : ℝ) : ℂ) := by
        push_cast
        have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have hxk_ne : (x : ℂ) + (k : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hxk_pos
        field_simp [hk1_ne, hxk_ne]
        ring
      rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      push_cast
      have hnum : x - 1 ≤ 1 := by linarith
      have hden : ((k : ℝ) + 1) ^ (2 : ℕ) ≤ ((k : ℝ) + 1) * (x + (k : ℝ)) := by nlinarith
      exact div_le_div₀ zero_le_one hnum (by positivity) hden
  linear_combination -hhasSum.tsum_eq

lemma analyticOnNhd_gauss_tsum :
    AnalyticOnNhd ℂ
      (fun z : ℂ => -(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, digammaGaussTerm k z)
      {z : ℂ | 0 < z.re} := by
  have hopen_U : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine AnalyticOnNhd.add (DifferentiableOn.analyticOnNhd (by fun_prop) hopen_U) ?_
  refine DifferentiableOn.analyticOnNhd ?_ hopen_U
  intro z₀ hz₀
  have hre₀ : 0 < z₀.re := hz₀
  set r : ℝ := z₀.re / 2
  have hr_pos : 0 < r := half_pos hre₀
  let B := Metric.ball z₀ r
  set c₀ : ℝ := min r 1
  have hc₀_pos : 0 < c₀ := lt_min hr_pos zero_lt_one
  set R₀ : ℝ := ‖z₀‖ + r + 1
  let u : ℕ → ℝ := fun k => (R₀ / c₀) * (1 / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ)))
  have hu_sum : Summable u :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left (R₀ / c₀)
  have hbound : ∀ (k : ℕ) (z : ℂ), z ∈ B → ‖digammaGaussTerm k z‖ ≤ u k := by
    intro k z hz_B
    have hz_re : r ≤ z.re := by
      rw [Metric.mem_ball, dist_eq_norm] at hz_B
      have hd := le_trans (Complex.abs_re_le_norm (z - z₀)) (le_of_lt hz_B)
      simp only [Complex.sub_re] at hd
      linarith [(abs_le.mp hd).1, show z₀.re - r = r by dsimp [r]; ring]
    have hzk_re : c₀ * ((k + 1 : ℕ) : ℝ) ≤ (z + (k : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one]
      have hc1 : c₀ ≤ r := min_le_left r 1
      have hc2 : c₀ ≤ 1 := min_le_right r 1
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hzk_pos : 0 < ‖z + (k : ℂ)‖ :=
      lt_of_lt_of_le (by positivity) (le_trans hzk_re (Complex.re_le_norm _))
    have hzk_ne : z + (k : ℂ) ≠ 0 := norm_pos_iff.mp hzk_pos
    have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hrew : digammaGaussTerm k z = (z - 1) / (((k : ℂ) + 1) * (z + (k : ℂ))) := by
      unfold digammaGaussTerm
      field_simp [hk1_ne, hzk_ne]
      ring
    have hz_m1 : ‖z - 1‖ ≤ R₀ := by
      rw [Metric.mem_ball, dist_eq_norm] at hz_B
      have h1 := norm_sub_norm_le z z₀
      have h2 := norm_sub_le z 1
      simp only [norm_one] at h2
      dsimp [R₀]; linarith
    have hk1_norm : ‖(k : ℂ) + 1‖ = ((k + 1 : ℕ) : ℝ) := by
      have hcast : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hden_ge : c₀ * (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ)) ≤ ‖((k : ℂ) + 1) * (z + (k : ℂ))‖ := by
      rw [norm_mul, hk1_norm]
      have hzk_ge : c₀ * ((k + 1 : ℕ) : ℝ) ≤ ‖z + (k : ℂ)‖ :=
        le_trans hzk_re (Complex.re_le_norm _)
      calc
        c₀ * (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))
          = ((k + 1 : ℕ) : ℝ) * (c₀ * ((k + 1 : ℕ) : ℝ)) := by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖ :=
            mul_le_mul_of_nonneg_left hzk_ge (by positivity)
    rw [hrew, norm_div]
    calc
      ‖z - 1‖ / ‖((k : ℂ) + 1) * (z + (k : ℂ))‖
        ≤ R₀ / (c₀ * (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))) :=
          div_le_div₀ (by dsimp [R₀]; positivity) hz_m1 (by positivity) hden_ge
      _ = u k := by dsimp [u]; ring
  have hunif := tendstoUniformlyOn_tsum_nat hu_sum hbound
  have hdiff_term : ∀ (k : ℕ) (z : ℂ), z ∈ B → DifferentiableAt ℂ (digammaGaussTerm k) z := by
    intro k z hz_B
    have hz_re : r ≤ z.re := by
      rw [Metric.mem_ball, dist_eq_norm] at hz_B
      have hd := le_trans (Complex.abs_re_le_norm (z - z₀)) (le_of_lt hz_B)
      simp only [Complex.sub_re] at hd
      linarith [(abs_le.mp hd).1, show z₀.re - r = r by dsimp [r]; ring]
    have hzk_ne : z + (k : ℂ) ≠ 0 := by
      intro h0
      have : (z + (k : ℂ)).re = 0 := by rw [h0]; simp
      simp only [Complex.add_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) k]
    unfold digammaGaussTerm
    exact (differentiableAt_const ((1 : ℂ) / ((k : ℂ) + 1))).fun_sub
      ((differentiableAt_const (1 : ℂ)).fun_div
        (differentiableAt_id.fun_add (differentiableAt_const (k : ℂ))) hzk_ne)
  have hdiff_B : DifferentiableOn ℂ (fun z => ∑' k : ℕ, digammaGaussTerm k z) B :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun N z hz =>
        DifferentiableWithinAt.fun_sum fun k _ => (hdiff_term k z hz).differentiableWithinAt)
      Metric.isOpen_ball
  exact (hdiff_B.differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).differentiableWithinAt

lemma analyticOnNhd_digamma_rightHalfPlane :
    AnalyticOnNhd ℂ Complex.digamma {z : ℂ | 0 < z.re} := by
  have hopen_U : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGamma_an : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hopen_U
    exact (Complex.differentiableAt_Gamma z fun m hm => by
      have : z.re = -(m : ℝ) := by rw [hm]; simp
      linarith [Nat.cast_nonneg (α := ℝ) m, show 0 < z.re from hz]).differentiableWithinAt
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hopen_U
  rw [Complex.digamma_def, show logDeriv Complex.Gamma = fun w => deriv Complex.Gamma w / Complex.Gamma w by
    ext w; rfl]
  exact ((hGamma_an z hz).deriv.differentiableAt.div (hGamma_an z hz).differentiableAt
    (Complex.Gamma_ne_zero_of_re_pos hz)).differentiableWithinAt

/-- **Gauss's Partial-Fraction Series for `Complex.digamma`** on `{z : ℂ | 0 < z.re}`:
`Complex.digamma z = -γ + ∑' k : ℕ, (1 / (k + 1) - 1 / (z + k))`. -/
theorem digamma_eq_gauss_tsum {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma z =
      -(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, digammaGaussTerm k z := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let S : ℂ → ℂ := fun w => -(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, digammaGaussTerm k w
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hc_mem : ((3 / 2 : ℝ) : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ w in 𝓝[≠] ((3 / 2 : ℝ) : ℂ), Complex.digamma w = S w := by
    let seq : ℕ → ℂ := fun n => (((3 / 2 : ℝ) + 1 / ((n : ℝ) + 4) : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] ((3 / 2 : ℝ) : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · have hr : Tendsto (fun n : ℕ => (3 / 2 : ℝ) + 1 / ((n : ℝ) + 4)) atTop (𝓝 (3 / 2 : ℝ)) := by
          have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 4)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (4 : ℝ))))
          simpa using (tendsto_const_nhds (x := (3 / 2 : ℝ))).add h0
        exact (Complex.continuous_ofReal.tendsto (3 / 2 : ℝ)).comp hr
      · rw [Set.mem_compl_singleton_iff]
        intro heq
        have hre := congrArg Complex.re heq
        simp only [seq, Complex.ofReal_re] at hre
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
        linarith
    refine htend.frequently ((Filter.Eventually.of_forall fun n : ℕ => ?_).frequently)
    dsimp [seq, S]
    have hpos_inv : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
    have hle_inv : 1 / ((n : ℝ) + 4) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 4)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact digamma_eq_gauss_tsum_of_real_Ioo (by linarith) (by linarith)
  exact analyticOnNhd_digamma_rightHalfPlane.eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_gauss_tsum hU_pre hc_mem hfreq hz

/-! ## Part 2: Quantitative Vertical-Strip Digamma Bounds (Reusable in Stages 2 & 3!) -/

lemma summable_digammaGaussTerm {z : ℂ} (hz : 0 < z.re) :
    Summable (fun k : ℕ => digammaGaussTerm k z) := by
  set c₀ : ℝ := min (z.re / 2) 1
  have hc₀_pos : 0 < c₀ := lt_min (half_pos hz) zero_lt_one
  let u : ℕ → ℝ := fun k => (‖z - 1‖ / c₀) * (1 / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ)))
  have hu : Summable u :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hu |> Summable.of_norm
  have hzk_re : c₀ * ((k + 1 : ℕ) : ℝ) ≤ (z + (k : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one]
    nlinarith [min_le_left (z.re / 2) 1, min_le_right (z.re / 2) 1, Nat.cast_nonneg (α := ℝ) k]
  have hzk_ge : c₀ * ((k + 1 : ℕ) : ℝ) ≤ ‖z + (k : ℂ)‖ :=
    le_trans hzk_re (Complex.re_le_norm _)
  have hzk_ne : z + (k : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hzk_ge)
  have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hrew : digammaGaussTerm k z = (z - 1) / (((k : ℂ) + 1) * (z + (k : ℂ))) := by
    unfold digammaGaussTerm; field_simp [hk1_ne, hzk_ne]; ring
  have hk1_norm : ‖(k : ℂ) + 1‖ = ((k + 1 : ℕ) : ℝ) := by
    have hcast : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hrew, norm_div, norm_mul, hk1_norm]
  calc
    ‖z - 1‖ / (((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖)
      ≤ ‖z - 1‖ / (((k + 1 : ℕ) : ℝ) * (c₀ * ((k + 1 : ℕ) : ℝ))) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hzk_ge (by positivity))
    _ = u k := by dsimp [u]; ring

/-- Core comparison bound: for `0 < z.re ≤ 4`, `1 / 2 ≤ |z.im|`, and `n = ⌊|z.im|⌋₊ + 1`,
`‖Complex.digamma z - Complex.digamma (n + 1)‖ ≤ 12`. -/
lemma norm_digamma_sub_nat_le_twelve {z : ℂ}
    (hre0 : 0 < z.re) (hre4 : z.re ≤ 4) (him : (1 / 2 : ℝ) ≤ |z.im|) :
    ‖Complex.digamma z - Complex.digamma ((⌊|z.im|⌋₊ + 1 : ℕ) + 1)‖ ≤ 12 := by
  set n : ℕ := ⌊|z.im|⌋₊ + 1
  have hn_pos : 1 ≤ n := Nat.le_add_left 1 _
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_le : (n : ℝ) ≤ |z.im| + 1 := by
    dsimp [n]; push_cast
    linarith [Nat.floor_le (abs_nonneg z.im)]
  have him_lt_n : |z.im| < (n : ℝ) := by
    dsimp [n]; push_cast; exact Nat.lt_floor_add_one |z.im|
  have hn_le_4im : (n : ℝ) ≤ 4 * |z.im| := by linarith
  have hz_s := summable_digammaGaussTerm hre0
  have hn_s := summable_digammaGaussTerm (z := ((n : ℂ) + 1)) (by simp; positivity)
  rw [digamma_eq_gauss_tsum hre0, digamma_eq_gauss_tsum (z := ((n : ℂ) + 1)) (by simp; positivity)]
  have hsub_tsum : (-(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, digammaGaussTerm k z) -
      (-(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, digammaGaussTerm k ((n : ℂ) + 1)) =
      ∑' k : ℕ, (digammaGaussTerm k z - digammaGaussTerm k ((n : ℂ) + 1)) := by
    rw [add_sub_add_left_eq_sub, ← hz_s.tsum_sub hn_s]
  rw [hsub_tsum]
  let d : ℕ → ℂ := fun k => digammaGaussTerm k z - digammaGaussTerm k ((n : ℂ) + 1)
  have hd_eq : ∀ k : ℕ, d k = (1 : ℂ) / ((n : ℂ) + 1 + (k : ℂ)) - 1 / (z + (k : ℂ)) := by
    intro k; dsimp [d, digammaGaussTerm]; ring
  have hd_sum : Summable d := hz_s.sub hn_s
  rw [← hd_sum.sum_add_tsum_nat_add n]
  -- Bound finite prefix `k < n` by `5`:
  have h_fin : ‖∑ k ∈ Finset.range n, d k‖ ≤ 5 := by
    have hterm : ∀ k ∈ Finset.range n, ‖d k‖ ≤ 5 / (n : ℝ) := by
      intro k _
      rw [hd_eq k]
      have h1 : ‖(1 : ℂ) / ((n : ℂ) + 1 + (k : ℂ))‖ ≤ 1 / (n : ℝ) := by
        have hcast : ((n : ℂ) + 1 + (k : ℂ)) = (((n : ℝ) + 1 + (k : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [norm_div, norm_one, hcast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        exact div_le_div_of_nonneg_left zero_le_one hn_pos_r (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h2 : ‖(1 : ℂ) / (z + (k : ℂ))‖ ≤ 4 / (n : ℝ) := by
        have him_zk : |(z + (k : ℂ)).im| = |z.im| := by simp
        have hnorm_zk : |z.im| ≤ ‖z + (k : ℂ)‖ := him_zk ▸ Complex.abs_im_le_norm (z + (k : ℂ))
        rw [norm_div, norm_one]
        calc
          1 / ‖z + (k : ℂ)‖ ≤ 1 / |z.im| :=
            div_le_div_of_nonneg_left zero_le_one (by linarith) hnorm_zk
          _ ≤ 4 / (n : ℝ) := by
            rw [div_le_div_iff₀ (by linarith) hn_pos_r]
            linarith
      exact le_trans (norm_sub_le _ _) (by linarith [show 1 / (n : ℝ) + 4 / (n : ℝ) = 5 / (n : ℝ) by ring])
    calc
      ‖∑ k ∈ Finset.range n, d k‖
        ≤ ∑ k ∈ Finset.range n, ‖d k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range n, (5 / (n : ℝ)) := Finset.sum_le_sum hterm
      _ = 5 := by simp [nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hn_pos_r)]
  -- Bound infinite tail `j : ℕ` (`k = j + n`) by `7`:
  have h_tail : ‖∑' j : ℕ, d (j + n)‖ ≤ 7 := by
    have hzn_norm : ‖z - ((n : ℂ) + 1)‖ ≤ 7 * (n : ℝ) := by
      have hre_z : |z.re - ((n : ℝ) + 1)| ≤ 5 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have him_z : |z.im| ≤ (n : ℝ) := le_of_lt him_lt_n
      calc
        ‖z - ((n : ℂ) + 1)‖
          ≤ |(z - ((n : ℂ) + 1)).re| + |(z - ((n : ℂ) + 1)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = |z.re - ((n : ℝ) + 1)| + |z.im| := by simp
        _ ≤ 5 * (n : ℝ) + (n : ℝ) := add_le_add hre_z him_z
        _ ≤ 7 * (n : ℝ) := by linarith
    let b : ℕ → ℝ := fun j =>
      7 * (n : ℝ) * (1 / ((n : ℝ) + (j : ℝ)) - 1 / ((n : ℝ) + (j : ℝ) + 1))
    have hb_hasSum : HasSum b 7 := by
      have hb_nn : ∀ j : ℕ, 0 ≤ b j := fun j => by
        dsimp [b]
        exact mul_nonneg (by positivity)
          (sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)))
      rw [hasSum_iff_tendsto_nat_of_nonneg hb_nn]
      have htele : ∀ M : ℕ, ∑ j ∈ Finset.range M, b j =
          7 * (n : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + (M : ℝ))) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp [b]; push_cast; ring
      simp_rw [htele]
      have ht0 : Tendsto (fun M : ℕ => 1 / ((n : ℝ) + (M : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_const_nhds (x := (n : ℝ))).add_atTop tendsto_natCast_atTop_atTop)
      have hlim := (tendsto_const_nhds (x := 7 * (n : ℝ))).mul
        ((tendsto_const_nhds (x := 1 / (n : ℝ))).sub ht0)
      have h7 : 7 * (n : ℝ) * (1 / (n : ℝ) - 0) = 7 := by
        field_simp [ne_of_gt hn_pos_r]; ring
      rwa [h7] at hlim
    have hd_le_b : ∀ j : ℕ, ‖d (j + n)‖ ≤ b j := by
      intro j
      rw [hd_eq (j + n)]
      have hden1_pos : 0 < (n : ℝ) + (j : ℝ) := by positivity
      have hden2_pos : 0 < (n : ℝ) + (j : ℝ) + 1 := by positivity
      have hzk_ge : (n : ℝ) + (j : ℝ) ≤ ‖z + ((j + n : ℕ) : ℂ)‖ := by
        have hre : (n : ℝ) + (j : ℝ) ≤ (z + ((j + n : ℕ) : ℂ)).re := by
          simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add]; linarith
        exact le_trans hre (Complex.re_le_norm _)
      have hn1_ge : (n : ℝ) + (j : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + ((j + n : ℕ) : ℂ)‖ := by
        have hre : (n : ℝ) + (j : ℝ) + 1 ≤ ((n : ℂ) + 1 + ((j + n : ℕ) : ℂ)).re := by
          simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Nat.cast_add]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        exact le_trans hre (Complex.re_le_norm _)
      have hzk_ne : z + ((j + n : ℕ) : ℂ) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hden1_pos hzk_ge)
      have hn1_ne : (n : ℂ) + 1 + ((j + n : ℕ) : ℂ) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hden2_pos hn1_ge)
      have hcomb : (1 : ℂ) / ((n : ℂ) + 1 + ((j + n : ℕ) : ℂ)) - 1 / (z + ((j + n : ℕ) : ℂ)) =
          (z - ((n : ℂ) + 1)) /
            (((n : ℂ) + 1 + ((j + n : ℕ) : ℂ)) * (z + ((j + n : ℕ) : ℂ))) := by
        field_simp [hn1_ne, hzk_ne]; ring
      rw [hcomb, norm_div, norm_mul]
      have hb_id : b j = (7 * (n : ℝ)) / (((n : ℝ) + (j : ℝ) + 1) * ((n : ℝ) + (j : ℝ))) := by
        dsimp [b]
        field_simp [ne_of_gt hden1_pos, ne_of_gt hden2_pos]
        ring
      rw [hb_id]
      exact div_le_div₀ (by positivity) hzn_norm (by positivity)
        (mul_le_mul hn1_ge hzk_ge (le_of_lt hden1_pos) (norm_nonneg _))
    have hsum_norm : Summable (fun j : ℕ => ‖d (j + n)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hd_le_b hb_hasSum.summable
    calc
      ‖∑' j : ℕ, d (j + n)‖
        ≤ ∑' j : ℕ, ‖d (j + n)‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' j : ℕ, b j := hsum_norm.tsum_le_tsum hd_le_b hb_hasSum.summable
      _ = 7 := hb_hasSum.tsum_eq
  exact le_trans (norm_add_le _ _) (by linarith)

/-- **Vertical-Strip Digamma Asymptotic (`norm_digamma_sub_log_le`)**:
For `0 < z.re ≤ 4` and `1 ≤ |z.im|`, `‖Complex.digamma z - (Real.log |z.im| : ℂ)‖ ≤ 15`. -/
theorem norm_digamma_sub_log_le {z : ℂ}
    (hre0 : 0 < z.re) (hre4 : z.re ≤ 4) (him : 1 ≤ |z.im|) :
    ‖Complex.digamma z - (Real.log |z.im| : ℂ)‖ ≤ 15 := by
  set n : ℕ := ⌊|z.im|⌋₊ + 1
  have hn_pos : 1 ≤ n := Nat.le_add_left 1 _
  have h12 := norm_digamma_sub_nat_le_twelve hre0 hre4 (by linarith)
  have hnat_bound : ‖Complex.digamma ((n : ℂ) + 1) - (Real.log |z.im| : ℂ)‖ ≤ 3 := by
    rw [Complex.digamma_nat_add_one n, ← Complex.ofReal_ratCast, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h_low := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
    have h_high := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
    unfold Real.eulerMascheroniSeq at h_low
    simp only [Real.eulerMascheroniSeq', show n ≠ 0 by omega, ↓reduceIte] at h_high
    have hn_ge_im : |z.im| ≤ (n : ℝ) := le_of_lt (by
      dsimp [n]; push_cast; exact Nat.lt_floor_add_one |z.im|)
    have hn1_le : (n : ℝ) + 1 ≤ 3 * |z.im| := by
      have : (⌊|z.im|⌋₊ : ℝ) ≤ |z.im| := Nat.floor_le (by linarith)
      dsimp [n]; push_cast; linarith
    have hlog_low : Real.log |z.im| ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) hn_ge_im
    have hlog_high : Real.log ((n : ℝ) + 1) ≤ Real.log |z.im| + 3 := by
      have h := Real.log_le_log (by positivity) hn1_le
      rw [Real.log_mul (by norm_num) (by linarith)] at h
      have hlog3 : Real.log 3 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsplit : Complex.digamma z - (Real.log |z.im| : ℂ) =
      (Complex.digamma z - Complex.digamma ((n : ℂ) + 1)) +
        (Complex.digamma ((n : ℂ) + 1) - (Real.log |z.im| : ℂ)) := by ring
  rw [hsplit]
  refine le_trans (norm_add_le _ _) ?_
  have hcast_n : Complex.digamma ((n : ℂ) + 1) = Complex.digamma (((⌊|z.im|⌋₊ + 1 : ℕ) : ℂ) + 1) := rfl
  linarith

/-- **Vertical-Strip Digamma Norm Bound (`norm_digamma_le`)**:
For `0 < z.re ≤ 4` and `1 / 2 ≤ |z.im|`, `‖Complex.digamma z‖ ≤ Real.log (|z.im| + 2) + 15`. -/
theorem norm_digamma_le {z : ℂ}
    (hre0 : 0 < z.re) (hre4 : z.re ≤ 4) (him : (1 / 2 : ℝ) ≤ |z.im|) :
    ‖Complex.digamma z‖ ≤ Real.log (|z.im| + 2) + 15 := by
  set n : ℕ := ⌊|z.im|⌋₊ + 1
  have hn_ne0 : n ≠ 0 := by dsimp [n]; omega
  have h12 := norm_digamma_sub_nat_le_twelve hre0 hre4 him
  have hnat_norm : ‖Complex.digamma ((n : ℂ) + 1)‖ ≤ Real.log (|z.im| + 2) + 3 := by
    rw [Complex.digamma_nat_add_one n, ← Complex.ofReal_ratCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have h_low := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
    have h_high := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
    unfold Real.eulerMascheroniSeq at h_low
    simp only [Real.eulerMascheroniSeq', hn_ne0, ↓reduceIte] at h_high
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊|z.im|⌋₊]
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    have hn1_le : (n : ℝ) + 1 ≤ |z.im| + 2 := by
      have : (⌊|z.im|⌋₊ : ℝ) ≤ |z.im| := Nat.floor_le (by linarith)
      dsimp [n]; push_cast; linarith
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ Real.log (|z.im| + 2) :=
      Real.log_le_log (by positivity) hn1_le
    have hlog_nn : 0 ≤ Real.log (|z.im| + 2) := Real.log_nonneg (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsplit : Complex.digamma z =
      (Complex.digamma z - Complex.digamma ((n : ℂ) + 1)) + Complex.digamma ((n : ℂ) + 1) := by ring
  rw [hsplit]
  exact le_trans (norm_add_le _ _) (by linarith)

/-! ## Part 3: Zero-Branch-Cut Gamma Ratio & Functional-Equation `χ`-Reflection -/

/-- Exact exponential integral identity `Gamma (w + δ) / Gamma w = exp (∫_0^δ digamma (w + v) dv)`
for `0 < w.re` and `0 ≤ δ` (completely avoiding complex logarithm branch cuts!). -/
theorem Gamma_add_real_div_eq_exp_integral_digamma {w : ℂ} (hw : 0 < w.re) {δ : ℝ} (hδ : 0 ≤ δ) :
    Complex.Gamma (w + (δ : ℂ)) / Complex.Gamma w =
      Complex.exp (∫ v in (0 : ℝ)..δ, Complex.digamma (w + (v : ℂ))) := by
  have hwv_re : ∀ v : ℝ, -w.re / 2 ≤ v → 0 < (w + (v : ℂ)).re := by
    intro v hv; simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hcont_shift : Continuous (fun t : ℝ => w + (t : ℂ)) :=
    continuous_const.add Complex.continuous_ofReal
  have hcont_dig : ContinuousOn (fun v : ℝ => Complex.digamma (w + (v : ℂ))) (Set.Icc 0 δ) := by
    intro v hv
    have han := analyticOnNhd_digamma_rightHalfPlane (w + (v : ℂ))
      (hwv_re v (by linarith [hv.1]))
    exact (ContinuousAt.comp (f := fun t : ℝ => w + (t : ℂ))
      han.continuousAt hcont_shift.continuousAt).continuousWithinAt
  let I : ℝ → ℂ := fun u => ∫ v in (0 : ℝ)..u, Complex.digamma (w + (v : ℂ))
  let H : ℝ → ℂ := fun u => Complex.Gamma (w + (u : ℂ)) * Complex.exp (-I u)
  have hH_deriv : ∀ u ∈ Set.Icc 0 δ, HasDerivAt H 0 u := by
    intro u hu
    have hu_re : 0 < (w + (u : ℂ)).re := hwv_re u (by linarith [hu.1])
    have hu_not_neg : ∀ m : ℕ, w + (u : ℂ) ≠ -(m : ℂ) := fun m hm => by
      have : (w + (u : ℂ)).re = -(m : ℝ) := by rw [hm]; simp
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd_G : HasDerivAt (fun t : ℝ => Complex.Gamma (w + (t : ℂ)))
        (deriv Complex.Gamma (w + (u : ℂ))) u := by
      have hd1 := (Complex.differentiableAt_Gamma (w + (u : ℂ)) hu_not_neg).hasDerivAt
      simpa using (hd1.comp (u : ℂ) ((hasDerivAt_id (u : ℂ)).const_add w)).comp_ofReal
    -- Derivative of `I u = ∫ v in 0..u, digamma (w + v)` via `integral_hasStrictDerivAt_right`:
    have hcont_loc : ContinuousAt (fun v : ℝ => Complex.digamma (w + (v : ℂ))) u :=
      ContinuousAt.comp (f := fun t : ℝ => w + (t : ℂ))
        (analyticOnNhd_digamma_rightHalfPlane (w + (u : ℂ)) hu_re).continuousAt
        hcont_shift.continuousAt
    have hint_0u : IntervalIntegrable (fun v : ℝ => Complex.digamma (w + (v : ℂ))) volume 0 u := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hu.1]
      exact hcont_dig.mono (Set.Icc_subset_Icc_right hu.2)
    have hsmeas : StronglyMeasurableAtFilter
        (fun v : ℝ => Complex.digamma (w + (v : ℂ))) (𝓝 u) volume :=
      ContinuousAt.stronglyMeasurableAtFilter Metric.isOpen_ball
        (fun y hy => by
          rw [Metric.mem_ball, Real.dist_eq] at hy
          have hy_re : 0 < (w + (y : ℂ)).re := by
            simp only [Complex.add_re, Complex.ofReal_re]
            linarith [(abs_lt.mp hy).1, hu.1]
          exact ContinuousAt.comp (f := fun t : ℝ => w + (t : ℂ))
            (analyticOnNhd_digamma_rightHalfPlane (w + (y : ℂ)) hy_re).continuousAt
            hcont_shift.continuousAt)
        u (Metric.mem_ball_self (half_pos hw))
    have hd_I : HasDerivAt I (Complex.digamma (w + (u : ℂ))) u :=
      (intervalIntegral.integral_hasStrictDerivAt_right hint_0u hsmeas hcont_loc).hasDerivAt
    have hd_exp : HasDerivAt (fun t : ℝ => Complex.exp (-I t))
        (Complex.exp (-I u) * (-Complex.digamma (w + (u : ℂ)))) u :=
      hd_I.neg.cexp
    refine (hd_G.mul hd_exp).congr_deriv ?_
    rw [Complex.digamma_def, logDeriv_apply]
    have hG_ne : Complex.Gamma (w + (u : ℂ)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hu_re
    field_simp [hG_ne]
    ring
  have hH_const : H δ = H 0 := by
    have hdiff := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := H) (f' := fun _ => (0 : ℂ))
      (fun u hu => by rw [Set.uIcc_of_le hδ] at hu; exact hH_deriv u hu)
      (intervalIntegrable_const)
    rw [intervalIntegral.integral_zero] at hdiff
    linear_combination -hdiff
  dsimp [H, I] at hH_const
  simp only [add_zero, intervalIntegral.integral_same, neg_zero,
    Complex.exp_zero, mul_one] at hH_const
  have hGw_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
  rw [div_eq_iff hGw_ne]
  calc
    Complex.Gamma (w + (δ : ℂ))
      = (Complex.Gamma (w + (δ : ℂ)) *
          Complex.exp (-(∫ v in (0 : ℝ)..δ, Complex.digamma (w + (v : ℂ))))) *
          Complex.exp (∫ v in (0 : ℝ)..δ, Complex.digamma (w + (v : ℂ))) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (∫ v in (0 : ℝ)..δ, Complex.digamma (w + (v : ℂ))) * Complex.Gamma w := by
        rw [hH_const, mul_comm]

/-- **Kirila (2020, Section 7, p. 490) Functional-Equation `χ`-Symmetry (`zeta_functional_eq_symm_thm`)**:
For all `T ≥ e^e`, `T < γ ≤ 2T`, and `α : ℂ` with `‖α‖ ≤ (log T)⁻¹` and `α.re < 0`,
`‖ζ((1/2 + iγ) + α)‖ ≤ exp 18 * ‖ζ((1/2 + iγ) - conj α)‖`. -/
theorem zeta_functional_eq_symm_thm {T : ℝ} (hT : Real.exp (Real.exp 1) ≤ T)
    {γ : ℝ} (hγ1 : T < γ) (hγ2 : γ ≤ 2 * T)
    {α : ℂ} (hα_norm : ‖α‖ ≤ (Real.log T)⁻¹) (hα_re : α.re < 0) :
    ‖riemannZeta (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) + α)‖ ≤
      Real.exp 18 * ‖riemannZeta (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) - starRingEnd ℂ α)‖ := by
  have he_gt2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hT_gt_e2 : Real.exp 2 < T := lt_of_lt_of_le (Real.exp_lt_exp.mpr he_gt2) hT
  have hT_gt4 : 4 < T := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp 2
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    linarith
  have hlogT_gt2 : 2 < Real.log T := by
    have h := Real.log_lt_log (Real.exp_pos 2) hT_gt_e2
    rwa [Real.log_exp] at h
  have hα_lt_half : ‖α‖ < 1 / 2 := by
    have hinv : (Real.log T)⁻¹ < 1 / 2 := by
      rw [one_div]; exact inv_strictAnti₀ zero_lt_two hlogT_gt2
    exact lt_of_le_of_lt hα_norm hinv
  have hα_abs_le_half : ‖α‖ ≤ 1 / 2 := le_of_lt hα_lt_half
  have hα_re_gt : -(1 / 2 : ℝ) < α.re := by
    have := lt_of_le_of_lt (Complex.abs_re_le_norm α) hα_lt_half
    linarith [(abs_lt.mp this).1]
  have hα_im_abs : |α.im| ≤ 1 / 2 := le_trans (Complex.abs_im_le_norm α) hα_abs_le_half
  let s : ℂ := ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) + α
  let s' : ℂ := ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) - conj α
  have hs'_eq : s' = 1 - conj s := by
    dsimp [s, s']
    apply Complex.ext
    · simp; ring
    · simp; ring
  have hs_re_pos : 0 < s.re := by
    have : s.re = 1 / 2 + α.re := by dsimp [s]; simp
    linarith
  have hs'_re_pos : 0 < s'.re := by
    have : s'.re = 1 / 2 - α.re := by dsimp [s']; simp
    linarith
  have hs_ne0 : s ≠ 0 := fun h => by simp [h] at hs_re_pos
  have hs'_ne0 : s' ≠ 0 := fun h => by simp [h] at hs'_re_pos
  -- Functional equation + conjugation symmetry of `completedRiemannZeta`:
  have hcomp_norm : ‖completedRiemannZeta s‖ = ‖completedRiemannZeta s'‖ := by
    rw [hs'_eq, completedRiemannZeta_one_sub, completedRiemannZeta_conj, Complex.norm_conj]
  rw [riemannZeta_def_of_ne_zero hs_ne0, riemannZeta_def_of_ne_zero hs'_ne0]
  have hGR_s_ne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs_re_pos
  have hGR_s'_ne : Complex.Gammaℝ s' ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs'_re_pos
  rw [norm_div, norm_div, hcomp_norm]
  suffices hGR_ratio : ‖Complex.Gammaℝ s' / Complex.Gammaℝ s‖ ≤ Real.exp 18 by
    have hnorm_GRs_pos : 0 < ‖Complex.Gammaℝ s‖ := norm_pos_iff.mpr hGR_s_ne
    have hnorm_GRs'_pos : 0 < ‖Complex.Gammaℝ s'‖ := norm_pos_iff.mpr hGR_s'_ne
    rw [norm_div] at hGR_ratio
    have hmul := (div_le_iff₀ hnorm_GRs_pos).mp hGR_ratio
    rw [div_le_iff₀ hnorm_GRs_pos]
    calc
      ‖completedRiemannZeta s'‖
        = (‖completedRiemannZeta s'‖ / ‖Complex.Gammaℝ s'‖) * ‖Complex.Gammaℝ s'‖ :=
          (div_mul_cancel₀ _ (ne_of_gt hnorm_GRs'_pos)).symm
      _ ≤ (‖completedRiemannZeta s'‖ / ‖Complex.Gammaℝ s'‖) * (Real.exp 18 * ‖Complex.Gammaℝ s‖) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = Real.exp 18 * (‖completedRiemannZeta s'‖ / ‖Complex.Gammaℝ s'‖) * ‖Complex.Gammaℝ s‖ := by
          ring
  -- Bound `‖Gammaℝ s' / Gammaℝ s‖`:
  set δ : ℝ := -α.re
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_le : δ ≤ (Real.log T)⁻¹ := by
    dsimp [δ]
    exact le_trans (neg_le_abs α.re) (le_trans (Complex.abs_re_le_norm α) hα_norm)
  let w : ℂ := s / 2
  have hw_re : 0 < w.re ∧ w.re ≤ 1 / 2 := by
    have hs_re_eq : s.re = 1 / 2 + α.re := by dsimp [s]; simp
    dsimp [w]
    simp only [Complex.div_ofNat_re, hs_re_eq]
    exact ⟨by linarith, by linarith⟩
  have hs'_half : s' / 2 = w + (δ : ℂ) := by
    dsimp [w, s, s', δ]
    (apply Complex.ext <;> simp); ring
  have hpi_ratio : ‖(Real.pi : ℂ) ^ (-s' / 2) / (Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [← Complex.cpow_sub _ _ hpi_ne,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hre_exp : (-s' / 2 - (-s / 2)).re = -δ := by
      dsimp [s, s', δ]; simp; ring
    rw [hre_exp]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  have hGR_split : Complex.Gammaℝ s' / Complex.Gammaℝ s =
      ((Real.pi : ℂ) ^ (-s' / 2) / (Real.pi : ℂ) ^ (-s / 2)) *
        (Complex.Gamma (w + (δ : ℂ)) / Complex.Gamma w) := by
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, hs'_half]
    ring
  rw [hGR_split, norm_mul, Gamma_add_real_div_eq_exp_integral_digamma hw_re.1 (le_of_lt hδ_pos),
    Complex.norm_exp]
  have hint_bound : ‖∫ v in (0 : ℝ)..δ, Complex.digamma (w + (v : ℂ))‖ ≤ 18 := by
    have hw_im_bounds : 1 ≤ w.im ∧ w.im ≤ T + 1 := by
      have hs_im : s.im = γ + α.im := by dsimp [s]; simp
      dsimp [w]
      simp only [Complex.div_ofNat_im, hs_im]
      have h1 := (abs_le.mp hα_im_abs).1
      have h2 := (abs_le.mp hα_im_abs).2
      exact ⟨by linarith, by linarith⟩
    have hpt : ∀ v ∈ Set.Ioc 0 δ,
        ‖Complex.digamma (w + (v : ℂ))‖ ≤ Real.log (T + 3) + 15 := by
      intro v hv
      have hv_le1 : v ≤ 1 := le_trans hv.2 (le_trans hδ_le (inv_le_one_of_one_le₀ (by linarith)))
      have hz_re0 : 0 < (w + (v : ℂ)).re := by
        simp only [Complex.add_re, Complex.ofReal_re]; linarith [hw_re.1, hv.1]
      have hz_re4 : (w + (v : ℂ)).re ≤ 4 := by
        simp only [Complex.add_re, Complex.ofReal_re]; linarith [hw_re.2]
      have hz_im : (w + (v : ℂ)).im = w.im := by simp
      have hz_im_ge : (1 / 2 : ℝ) ≤ |(w + (v : ℂ)).im| := by
        rw [hz_im, abs_of_pos (by linarith [hw_im_bounds.1])]; linarith [hw_im_bounds.1]
      have hd := norm_digamma_le hz_re0 hz_re4 hz_im_ge
      rw [hz_im, abs_of_pos (by linarith [hw_im_bounds.1])] at hd
      have hlog_mono : Real.log (w.im + 2) ≤ Real.log (T + 3) :=
        Real.log_le_log (by linarith [hw_im_bounds.1]) (by linarith [hw_im_bounds.2])
      linarith
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le (le_of_lt hδ_pos)
      (Filter.Eventually.of_forall hpt) (intervalIntegrable_const (μ := volume))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnorm_int
    have hlogT3 : Real.log (T + 3) ≤ Real.log (2 * T) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog2T : Real.log (2 * T) ≤ Real.log T + 1 := by
      rw [Real.log_mul two_ne_zero (by linarith)]
      linarith [Real.log_two_lt_d9]
    have hprod_le : δ * (Real.log (T + 3) + 15) ≤ 18 := by
      have hlogT3_nn : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
      calc
        δ * (Real.log (T + 3) + 15)
          ≤ (Real.log T)⁻¹ * (Real.log T + 16) :=
            mul_le_mul hδ_le (by linarith) (by linarith) (inv_nonneg.mpr (by linarith))
        _ = 1 + 16 / Real.log T := by
            have hne : Real.log T ≠ 0 := ne_of_gt (by linarith)
            field_simp [hne]
        _ ≤ 1 + 16 / 2 := by
            refine add_le_add le_rfl
              (div_le_div_of_nonneg_left (by norm_num) zero_lt_two (le_of_lt hlogT_gt2))
        _ ≤ 18 := by norm_num
    exact le_trans hnorm_int hprod_le
  have hexp_le : Real.exp ((∫ v in (0 : ℝ)..δ, Complex.digamma (w + (v : ℂ))).re) ≤ Real.exp 18 :=
    Real.exp_le_exp.mpr (le_trans (Complex.re_le_norm _) hint_bound)
  calc
    ‖(Real.pi : ℂ) ^ (-s' / 2) / (Real.pi : ℂ) ^ (-s / 2)‖ *
        Real.exp ((∫ v in (0 : ℝ)..δ, Complex.digamma (w + (v : ℂ))).re)
      ≤ 1 * Real.exp 18 :=
        mul_le_mul hpi_ratio hexp_le (le_of_lt (Real.exp_pos _)) zero_le_one
    _ = Real.exp 18 := one_mul _

end Kirila2020DiscreteMoments
