/-
Copyright (c) 2026 Scott Kirila. All rights reserved.
Released under Apache 2.0 license.

# Gonek–Landau Explicit-Formula Lemma (`Kirila2020.GonekLandau`)

This self-contained Lean 4 (`v4.36.0` + Mathlib) module proves Lemma 5.1 of Kirila (2020,
*Mathematika* 66:2, p. 484; after Landau 1911 and Gonek 1993) directly from Mathlib's
`riemannZeta`, Terence Tao's `logDeriv_riemannZeta_one_sub`, and our weighted rectangle argument
principle (`rect_weighted_argument_principle` in `Kirila2020.ZeroCountingRvM`):

For all `T ≥ exp 2000` and integers `0 < b < a`, under `RiemannZetaZerosOnLine`, there exists
`Λ_ab ≥ 0` (`Λ(a / b)` if `b ∣ a`, else `0`) such that for every phase shift `θ_shift` with
`0 ≤ cos θ_shift`,
`∑_{N(T) ≤ idx < N(2T)} cos(γ_idx * log(a / b) + θ_shift)
  ≤ -(T / (2π)) * (Λ_ab / √(a / b)) * cos θ_shift + C_landau * √(a * b) * (log T)^2`.
-/

import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import Kirila2020.ZeroCountingRvM

noncomputable section
open scoped Classical ComplexConjugate Topology
open MeasureTheory

namespace Kirila2020DiscreteMoments

/-! ## Part 1: Elementary Harmonic, Log-Ratio, & Oscillatory Integral Helpers -/

private lemma continuous_sum_finset_gl {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y : ℝ => ∑ i ∈ s, f i y) := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  | @insert a s ha ih =>
    have hstep : (fun y : ℝ => ∑ i ∈ insert a s, f i y) =
        (fun y : ℝ => f a y + ∑ i ∈ s, f i y) := by
      ext y; exact Finset.sum_insert ha
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset_gl {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ y : ℝ in a..b, ∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y : ℝ in a..b, f i y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s ha ih =>
    have hstep : (fun y : ℝ => ∑ i ∈ insert i₀ s, f i y) =
        (fun y : ℝ => f i₀ y + ∑ i ∈ s, f i y) := by
      ext y; exact Finset.sum_insert ha
    have hc_s : Continuous (fun y : ℝ => ∑ i ∈ s, f i y) :=
      continuous_sum_finset_gl s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hstep, intervalIntegral.integral_add
      ((hf i₀ (Finset.mem_insert_self i₀ s)).intervalIntegrable a b)
      (hc_s.intervalIntegrable a b),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Elementary harmonic bound `∑ k ∈ Icc 1 M, 1 / k ≤ 1 + log M` (`1 ≤ M`). -/
private lemma sum_Icc_one_div_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  induction m with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 2 ∉ Finset.Icc 1 (n + 1) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((n + 2 : ℕ) : ℝ) ≤
        Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) := by
      have h := div_one_add_le_log_one_add (u := 1 / ((n + 1 : ℕ) : ℝ)) (by positivity)
      have hlhs : (1 / ((n + 1 : ℕ) : ℝ)) / (1 + 1 / ((n + 1 : ℕ) : ℝ)) =
          1 / ((n + 2 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hn1_pos]; push_cast; ring
      have hrhs : 1 + 1 / ((n + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hn1_pos]; push_cast; ring
      rw [hlhs, hrhs, Real.log_div (by positivity) (ne_of_gt hn1_pos)] at h
      exact h
    linarith [ih (by omega)]

/-- Key lower bound `1 / a ≤ log(a / b)` and `(√(a / b))⁻¹ / log(a / b) ≤ √(a * b)` for `0 < b < a`. -/
private lemma inv_sqrt_mul_log_le_sqrt_mul {a b : ℕ} (hb : 0 < b) (hba : b < a) :
    let x : ℝ := (a : ℝ) / (b : ℝ)
    1 < x ∧
    1 / (a : ℝ) ≤ Real.log x ∧
    Real.sqrt x ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) ∧
    1 / (Real.sqrt x * Real.log x) ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := by
  intro x
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (lt_trans hb hba)
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hba_real : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hba
  have hx_gt1 : 1 < x := (one_lt_div hb_pos).mpr (by linarith)
  have hlog_ge : 1 / (a : ℝ) ≤ Real.log x := by
    have hinv : Real.log ((b : ℝ) / (a : ℝ)) ≤ (b : ℝ) / (a : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    have hneg : Real.log ((b : ℝ) / (a : ℝ)) = -Real.log x := by
      dsimp [x]; rw [← Real.log_inv, inv_div]
    have hdiff : (b : ℝ) / (a : ℝ) - 1 ≤ -(1 / (a : ℝ)) := by
      rw [div_sub_one (ne_of_gt ha_pos), neg_div']
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt ha_pos)
    linarith
  have hsqrt_le : Real.sqrt x ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    dsimp [x]
    calc
      (a : ℝ) / (b : ℝ) ≤ (a : ℝ) / 1 := div_le_div_of_nonneg_left (le_of_lt ha_pos) zero_lt_one hb_ge1
      _ = (a : ℝ) * 1 := by ring
      _ ≤ (a : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_left hb_ge1 (le_of_lt ha_pos)
  have hinv_prod : 1 / (Real.sqrt x * Real.log x) ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (lt_trans zero_lt_one hx_gt1)
    have hprod_ge : Real.sqrt x / (a : ℝ) ≤ Real.sqrt x * Real.log x := by
      simpa [div_eq_mul_inv, one_div] using mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hsqx_pos)
    calc
      1 / (Real.sqrt x * Real.log x)
        ≤ 1 / (Real.sqrt x / (a : ℝ)) :=
          one_div_le_one_div_of_le (div_pos hsqx_pos ha_pos) hprod_ge
      _ = (a : ℝ) / Real.sqrt x := by rw [one_div_div]
      _ = Real.sqrt ((a : ℝ) * (b : ℝ)) := by
          dsimp [x]
          rw [Real.sqrt_div (le_of_lt ha_pos), div_div_eq_mul_div, Real.sqrt_mul (le_of_lt ha_pos)]
          have hsa_ne : Real.sqrt (a : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha_pos)
          have hsqa : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) :=
            Real.mul_self_sqrt (le_of_lt ha_pos)
          rw [div_eq_iff hsa_ne]
          linear_combination Real.sqrt (b : ℝ) * hsqa.symm
  exact ⟨hx_gt1, hlog_ge, hsqrt_le, hinv_prod⟩

/-- Oscillatory integral bound `‖∫_{T₁}^{T₂} exp(I * (ω * y)) dy‖ ≤ 2 / |ω|` for `ω ≠ 0`. -/
private lemma norm_integral_exp_I_mul_le {T₁ T₂ ω : ℝ} (hω : ω ≠ 0) :
    ‖∫ y : ℝ in T₁..T₂, Complex.exp (Complex.I * (((ω * y : ℝ) : ℂ)))‖ ≤ 2 / |ω| := by
  have hω_c : (Complex.I * (ω : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  let F : ℝ → ℂ := fun y => Complex.exp (Complex.I * (((ω * y : ℝ) : ℂ))) / (Complex.I * (ω : ℂ))
  have hderiv : ∀ y : ℝ, HasDerivAt F (Complex.exp (Complex.I * (((ω * y : ℝ) : ℂ)))) y := by
    intro y
    have hlin : HasDerivAt (fun u : ℝ => Complex.I * (((ω * u : ℝ) : ℂ))) (Complex.I * (ω : ℂ)) y := by
      have hr : HasDerivAt (fun u : ℝ => ω * u) ω y := by
        simpa using (hasDerivAt_id y).const_mul ω
      exact hr.ofReal_comp.const_mul Complex.I
    refine (hlin.cexp.div_const (Complex.I * (ω : ℂ))).congr_deriv ?_
    exact mul_div_cancel_right₀ _ hω_c
  have hcont : Continuous (fun y : ℝ => Complex.exp (Complex.I * (((ω * y : ℝ) : ℂ)))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
    (hcont.intervalIntegrable T₁ T₂)]
  dsimp [F]
  rw [ ← sub_div, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
  have hn1 : ‖Complex.exp (Complex.I * (((ω * T₂ : ℝ) : ℂ)))‖ = 1 := by
    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I (ω * T₂)
  have hn2 : ‖Complex.exp (Complex.I * (((ω * T₁ : ℝ) : ℂ)))‖ = 1 := by
    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I (ω * T₁)
  exact le_trans (norm_sub_le _ _) (by linarith [hn1, hn2])

/-- Lower bound `|log(x / y)| ≥ |x - y| / (2 * x)` whenever `0 < x`, `x / 2 < y`, `y < 2 * x`. -/
private lemma abs_log_div_ge {x y : ℝ} (hx : 0 < x) (hlo : x / 2 < y) (hhi : y < 2 * x) :
    |x - y| / (2 * x) ≤ |Real.log (x / y)| := by
  have hy : 0 < y := by linarith
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hxy_gt1 : 1 < x / y := (one_lt_div hy).mpr hlt
    rw [abs_of_pos (sub_pos.mpr hlt), abs_of_pos (Real.log_pos hxy_gt1)]
    have h := div_one_add_le_log_one_add (u := (x - y) / y) (div_nonneg (by linarith) (le_of_lt hy))
    have hrw1 : ((x - y) / y) / (1 + (x - y) / y) = (x - y) / x := by
      field_simp [ne_of_gt hy, ne_of_gt hx]; ring
    have hrw2 : 1 + (x - y) / y = x / y := by field_simp [ne_of_gt hy]; ring
    rw [hrw1, hrw2] at h
    exact le_trans (div_le_div_of_nonneg_left (by linarith) hx (by linarith)) h
  · simp
  · have hyx_gt1 : 1 < y / x := (one_lt_div hx).mpr hgt
    have hlog_neg : Real.log (x / y) = -Real.log (y / x) := by
      rw [← Real.log_inv, inv_div]
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt), hlog_neg, abs_neg,
      abs_of_pos (Real.log_pos hyx_gt1)]
    have h := div_one_add_le_log_one_add (u := (y - x) / x) (div_nonneg (by linarith) (le_of_lt hx))
    have hrw1 : ((y - x) / x) / (1 + (y - x) / x) = (y - x) / y := by
      field_simp [ne_of_gt hx, ne_of_gt hy]; ring
    have hrw2 : 1 + (y - x) / x = y / x := by field_simp [ne_of_gt hx]; ring
    rw [hrw1, hrw2] at h
    exact le_trans (div_le_div_of_nonneg_left (by linarith) hy (le_of_lt hhi)) h

/-! ## Part 2: Compactness & Special-Function Auxiliary Bounds -/

/-- Uniform bound on `‖logDeriv riemannZeta₁ (u : ℂ)‖` across `u ∈ [1, 2]`, plus `L(Λ, 3/2)` norm. -/
private def maxLogDerivZeta₁OnOneTwo : ℝ :=
  if h : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Icc (1 : ℝ) 2, ‖logDeriv riemannZeta₁ (u : ℂ)‖ ≤ M
  then Classical.choose h else 0

private lemma maxLogDerivZeta₁OnOneTwo_spec :
    0 ≤ maxLogDerivZeta₁OnOneTwo ∧
      ∀ u ∈ Set.Icc (1 : ℝ) 2, ‖logDeriv riemannZeta₁ (u : ℂ)‖ ≤ maxLogDerivZeta₁OnOneTwo := by
  have hex : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Icc (1 : ℝ) 2, ‖logDeriv riemannZeta₁ (u : ℂ)‖ ≤ M := by
    have hnz : ∀ u ∈ Set.Icc (1 : ℝ) 2, riemannZeta₁ (u : ℂ) ≠ 0 := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hgt
      · simp
      · intro h0
        have hu1 : (u : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr (ne_of_gt hgt)
        have hz := riemannZeta_eq_inv_sub_mul hu1
        rw [h0, mul_zero] at hz
        exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith) hz
    have hcont : ContinuousOn (fun u : ℝ => ‖logDeriv riemannZeta₁ (u : ℂ)‖) (Set.Icc 1 2) := by
      intro u hu
      have hc_at : ContinuousAt (fun v : ℝ => logDeriv riemannZeta₁ (v : ℂ)) u := by
        have hd1 := (differentiable_riemannZeta₁.deriv.continuous.comp Complex.continuous_ofReal).continuousAt (x := u)
        have hd2 := ((differentiable_riemannZeta₁.continuous.comp Complex.continuous_ofReal).continuousAt (x := u)).inv₀ (hnz u hu)
        simpa only [logDeriv_apply, div_eq_mul_inv, Pi.mul_def, Pi.inv_def, Function.comp_def] using hd1.mul hd2
      exact hc_at.norm.continuousWithinAt
    obtain ⟨u₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr one_le_two) hcont
    exact ⟨‖logDeriv riemannZeta₁ (u₀ : ℂ)‖, norm_nonneg _, fun u hu => hmax hu⟩
  unfold maxLogDerivZeta₁OnOneTwo
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Explicit bound `∑' n, ‖LSeries.term Λ σ n‖ ≤ log T + maxLogDerivZeta₁OnOneTwo` for `σ = 1 + (log T)⁻¹` (`T ≥ exp 1`). -/
private lemma tsum_vonMangoldt_sigma_one_le {T : ℝ} (hT : Real.exp 1 ≤ T) :
    let σ₁ : ℝ := 1 + (Real.log T)⁻¹
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) ∧
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) ≤
        (maxLogDerivZeta₁OnOneTwo + 1) * Real.log T := by
  intro σ₁
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have hl := Real.log_le_log (Real.exp_pos 1) hT
    rwa [Real.log_exp] at hl
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hlogT_ge1
  have hσ_gt1 : 1 < σ₁ := by dsimp [σ₁]; linarith [inv_pos.mpr hlogT_pos]
  have hσ_le2 : σ₁ ≤ 2 := by
    dsimp [σ₁]
    have : (Real.log T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlogT_ge1
    linarith
  have hL_sum := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ₁ : ℂ)) (by simp [hσ_gt1])
  have hterm_eq : ∀ n : ℕ,
      ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (σ₁ : ℂ) n‖ =
        (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp [LSeries.term]
    · simp only [LSeries.term, hn0, ↓reduceIte]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re]
  have hsum_real : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) :=
    hL_sum.norm.congr hterm_eq
  refine ⟨hsum_real, ?_⟩
  have hL_eq := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (σ₁ : ℂ)) (by simp [hσ_gt1])
  have hcast_tsum : ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁) : ℝ) : ℂ) =
      LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (σ₁ : ℂ) := by
    unfold LSeries
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [LSeries.term]
    · simp only [LSeries.term, hn0, ↓reduceIte, Complex.ofReal_div]
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hnorm_tsum : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) =
      ‖logDeriv riemannZeta (σ₁ : ℂ)‖ := by
    have hnn : 0 ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁) :=
      tsum_nonneg fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    have hld : LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (σ₁ : ℂ) =
        -logDeriv riemannZeta (σ₁ : ℂ) := by rw [logDeriv_apply, hL_eq]; ring
    have hn := congrArg norm hcast_tsum
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, hld, norm_neg] at hn
    exact hn
  -- Relate `logDeriv riemannZeta σ₁ = -(σ₁ - 1)⁻¹ + logDeriv riemannZeta₁ σ₁`!
  have hσ_ne1 : (σ₁ : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr (ne_of_gt hσ_gt1)
  have hopen : IsOpen {z : ℂ | z ≠ (1 : ℂ)} := isOpen_ne
  have heq_nhds : riemannZeta =ᶠ[nhds (σ₁ : ℂ)] ((fun z : ℂ => (z - 1)⁻¹) * riemannZeta₁) := by
    filter_upwards [hopen.mem_nhds hσ_ne1] with z hz
    exact riemannZeta_eq_inv_sub_mul hz
  have hz1_ne : riemannZeta₁ (σ₁ : ℂ) ≠ 0 := by
    intro h0
    have hz := riemannZeta_eq_inv_sub_mul hσ_ne1
    rw [h0, mul_zero] at hz
    exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith) hz
  have hld_split : logDeriv riemannZeta (σ₁ : ℂ) =
      -((σ₁ : ℂ) - 1)⁻¹ + logDeriv riemannZeta₁ (σ₁ : ℂ) := by
    rw [(logDeriv_congr_nhds heq_nhds).eq_of_nhds,
      logDeriv_mul (f := fun z : ℂ => (z - 1)⁻¹) (g := riemannZeta₁) (σ₁ : ℂ)
        (inv_ne_zero (sub_ne_zero.mpr hσ_ne1)) hz1_ne
        (((differentiableAt_id (x := (σ₁ : ℂ))).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hσ_ne1))
        (differentiable_riemannZeta₁ (σ₁ : ℂ))]
    congr 1
    have hd_inv : HasDerivAt (fun z : ℂ => (z - 1)⁻¹) (-(((σ₁ : ℂ) - 1) ^ (2 : ℕ))⁻¹) (σ₁ : ℂ) := by
      simpa only [id_eq, Pi.inv_def, neg_div, one_div] using
        ((hasDerivAt_id (σ₁ : ℂ)).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hσ_ne1)
    rw [logDeriv_apply, hd_inv.deriv]
    field_simp [sub_ne_zero.mpr hσ_ne1]
  rw [hnorm_tsum, hld_split]
  have hinv_norm : ‖-((σ₁ : ℂ) - 1)⁻¹‖ = Real.log T := by
    have hsub : (σ₁ : ℂ) - 1 = (((Real.log T)⁻¹ : ℝ) : ℂ) := by dsimp [σ₁]; push_cast; ring
    rw [norm_neg, hsub, ← Complex.ofReal_inv, inv_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlogT_pos]
  have hz1_le := maxLogDerivZeta₁OnOneTwo_spec.2 σ₁ ⟨le_of_lt hσ_gt1, hσ_le2⟩
  have hM_nn := maxLogDerivZeta₁OnOneTwo_spec.1
  calc
    ‖-((σ₁ : ℂ) - 1)⁻¹ + logDeriv riemannZeta₁ (σ₁ : ℂ)‖
      ≤ ‖-((σ₁ : ℂ) - 1)⁻¹‖ + ‖logDeriv riemannZeta₁ (σ₁ : ℂ)‖ := norm_add_le _ _
    _ ≤ Real.log T + maxLogDerivZeta₁OnOneTwo := by linarith [hinv_norm, hz1_le]
    _ ≤ (maxLogDerivZeta₁OnOneTwo + 1) * Real.log T := by nlinarith [hlogT_ge1, hM_nn]

/-- Exponential decay `‖Complex.tan (π * (-1/2 + y * I) / 2) - I‖ ≤ 4 * exp (-π * y)` for `y ≥ 2`. -/
private lemma norm_tan_left_edge_sub_I_le {y : ℝ} (hy : 2 ≤ y) :
    ‖Complex.tan ((Real.pi : ℂ) * ((-1 / 2 : ℂ) + (y : ℂ) * Complex.I) / 2) - Complex.I‖ ≤
      4 * Real.exp (-Real.pi * y) := by
  set w : ℂ := (Real.pi : ℂ) * ((-1 / 2 : ℂ) + (y : ℂ) * Complex.I) / 2
  have hw_im : w.im = Real.pi * y / 2 := by
    dsimp [w]
    have hrew : (Real.pi : ℂ) * ((-1 / 2 : ℂ) + (y : ℂ) * Complex.I) / 2 =
        ((-Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * y / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew]; simp
  set u : ℂ := Complex.exp (w * Complex.I) with hu_def
  have hu_norm : ‖u‖ = Real.exp (-(Real.pi * y / 2)) := by
    rw [hu_def, Complex.norm_exp]
    have hre : (w * Complex.I).re = -w.im := by simp
    rw [hre, hw_im]
  have hu2_norm : ‖u ^ (2 : ℕ)‖ = Real.exp (-Real.pi * y) := by
    rw [norm_pow, hu_norm, ← Real.exp_nat_mul]
    exact congrArg Real.exp (by ring)
  have h_small : Real.exp (-Real.pi * y) ≤ 1 / 2 := by
    have hpy : 1 ≤ Real.pi * y := by nlinarith [Real.two_le_pi]
    have he1 : Real.exp (-Real.pi * y) ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ zero_lt_two (le_of_lt Real.exp_one_gt_two)
    exact le_trans he1 he2
  have h1u2_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + u ^ (2 : ℕ)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-u ^ (2 : ℕ))
    rw [sub_neg_eq_add, norm_one, norm_neg, hu2_norm] at h
    linarith
  have h1u2_ne : (1 : ℂ) + u ^ (2 : ℕ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h1u2_ge)
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hinv_u : Complex.exp (-w * Complex.I) = u⁻¹ := by
    rw [hu_def, neg_mul, Complex.exp_neg]
  have htan_eq : Complex.tan w - Complex.I = -(2 * Complex.I * u ^ (2 : ℕ)) / ((1 : ℂ) + u ^ (2 : ℕ)) := by
    rw [Complex.tan_eq_sin_div_cos, Complex.sin, Complex.cos, ← hu_def, hinv_u]
    have hcos_eq : (u + u⁻¹) / 2 = ((1 : ℂ) + u ^ (2 : ℕ)) / (2 * u) := by
      field_simp [hu_ne]; ring
    rw [hcos_eq]
    field_simp [hu_ne, h1u2_ne]
    ring
  rw [htan_eq, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
    mul_one, hu2_norm]
  calc
    (2 * Real.exp (-Real.pi * y)) / ‖(1 : ℂ) + u ^ (2 : ℕ)‖
      ≤ (2 * Real.exp (-Real.pi * y)) / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) h1u2_ge
    _ = 4 * Real.exp (-Real.pi * y) := by ring

/-- Oscillatory integral bound on `digamma (1/2 + y * I) * exp (I * (y * log x))` over `[T₁, T₂]`
(`20 ≤ T₁ ≤ T₂ ≤ 3 * T₁`, `1 < x`), proved via finite Gauss partial sums + integration by parts
+ uniform passage `N → ∞` (zero `deriv digamma` needed!). -/
private lemma norm_integral_digamma_half_osc_le {T₁ T₂ x : ℝ}
    (hT₁ : 20 ≤ T₁) (h₁₂ : T₁ ≤ T₂) (hT₂ : T₂ ≤ 3 * T₁) (hx : 1 < x) :
    ‖∫ y : ℝ in T₁..T₂,
        Complex.digamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (Complex.I * (((y * Real.log x : ℝ) : ℂ)))‖ ≤
      (4 * Real.log T₂ + 60) / Real.log x := by
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  have hlogx_ne : Real.log x ≠ 0 := ne_of_gt hlogx_pos
  let e_osc : ℝ → ℂ := fun y => Complex.exp (Complex.I * (((y * Real.log x : ℝ) : ℂ)))
  let E_osc : ℝ → ℂ := fun y => e_osc y / (Complex.I * (Real.log x : ℂ))
  have hI_logx_ne : Complex.I * (Real.log x : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlogx_ne)
  have hd_E : ∀ y : ℝ, HasDerivAt E_osc (e_osc y) y := by
    intro y
    have hlin : HasDerivAt (fun u : ℝ => Complex.I * (((u * Real.log x : ℝ) : ℂ)))
        (Complex.I * (Real.log x : ℂ)) y := by
      have hr : HasDerivAt (fun u : ℝ => u * Real.log x) (Real.log x) y := by
        simpa using (hasDerivAt_id y).mul_const (Real.log x)
      exact hr.ofReal_comp.const_mul Complex.I
    exact (hlin.cexp.div_const _).congr_deriv (mul_div_cancel_right₀ _ hI_logx_ne)
  have hE_norm : ∀ y : ℝ, ‖E_osc y‖ = 1 / Real.log x := by
    intro y
    dsimp [E_osc, e_osc]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlogx_pos, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  -- Finite Gauss partial sums `G_N y = -γ + ∑_{k < N} digammaGaussTerm k (1/2 + y * I)`
  let z_of : ℝ → ℂ := fun y => (1 / 2 : ℂ) + (y : ℂ) * Complex.I
  let G_N : ℕ → ℝ → ℂ := fun N y =>
    -(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range N, digammaGaussTerm k (z_of y)
  let G_N' : ℕ → ℝ → ℂ := fun N y =>
    ∑ k ∈ Finset.range N, Complex.I * ((z_of y + (k : ℂ)) ^ (2 : ℕ))⁻¹
  -- Derivative `HasDerivAt (G_N N) (G_N' N y) y` for every `N` and `y ∈ [T₁, T₂]`!
  have hd_GN : ∀ (N : ℕ) (y : ℝ), T₁ ≤ y → HasDerivAt (G_N N) (G_N' N y) y := by
    intro N y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
    have hterm_d : ∀ k ∈ Finset.range N,
        HasDerivAt (fun u : ℝ => digammaGaussTerm k (z_of u))
          (Complex.I * ((z_of y + (k : ℂ)) ^ (2 : ℕ))⁻¹) y := by
      intro k _
      unfold digammaGaussTerm
      have hne : z_of y + (k : ℂ) ≠ 0 := by
        intro h0
        have him : (z_of y + (k : ℂ)).im = 0 := by rw [h0]; simp
        simp [z_of] at him; linarith
      have hd_z : HasDerivAt (fun u : ℝ => z_of u + (k : ℂ)) Complex.I y := by
        dsimp [z_of]
        simpa using (((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (1 / 2 : ℂ)).add_const (k : ℂ)
      have hd_inv : HasDerivAt (fun u : ℝ => 1 / (z_of u + (k : ℂ)))
          (-Complex.I / ((z_of y + (k : ℂ)) ^ (2 : ℕ))) y := by
        simpa only [one_div, Pi.inv_def] using hd_z.inv hne
      simpa using (hd_inv.const_sub ((1 : ℂ) / ((k : ℂ) + 1))).congr_deriv (by ring)
    simpa [G_N, G_N'] using (HasDerivAt.sum hterm_d).const_add (-(Real.eulerMascheroniConstant : ℂ))
  -- Uniform bound `‖G_N' N y‖ ≤ 4 / y ≤ 4 / T₁` for all `N` and `y ≥ T₁`!
  have hGN'_le : ∀ (N : ℕ) (y : ℝ), T₁ ≤ y → ‖G_N' N y‖ ≤ 4 / T₁ := by
    intro N y hy
    have hy_ge20 : 20 ≤ y := le_trans hT₁ hy
    have hy_pos : 0 < y := by linarith
    let K₀ : ℕ := ⌊y⌋₊
    have hK₀_ge20 : 20 ≤ K₀ := Nat.le_floor hy_ge20
    have hterm_bound : ∀ k : ℕ,
        ‖Complex.I * ((z_of y + (k : ℂ)) ^ (2 : ℕ))⁻¹‖ ≤
          if k < K₀ then 1 / (y ^ (2 : ℕ))
          else 1 / (((k : ℝ) - 1 / 2) * ((k : ℝ) + 1 / 2)) := by
      intro k
      rw [norm_mul, Complex.norm_I, one_mul, norm_inv, norm_pow]
      split_ifs with hk
      · have him : y ≤ ‖z_of y + (k : ℂ)‖ := by
          simpa [z_of, abs_of_pos hy_pos] using Complex.abs_im_le_norm (z_of y + (k : ℂ))
        rw [one_div]
        exact inv_anti₀ (sq_pos_of_pos hy_pos) (pow_le_pow_left₀ (le_of_lt hy_pos) him 2)
      · have hk_ge : K₀ ≤ k := not_lt.mp hk
        have hk_ge20 : (20 : ℝ) ≤ (k : ℝ) := le_trans (by exact_mod_cast hK₀_ge20) (Nat.cast_le.mpr hk_ge)
        have hre : (k : ℝ) + 1 / 2 ≤ ‖z_of y + (k : ℂ)‖ :=
          le_trans (by simp [z_of]; linarith) (Complex.re_le_norm (z_of y + (k : ℂ)))
        rw [one_div]
        refine inv_anti₀ (by nlinarith) ?_
        calc
          ((k : ℝ) - 1 / 2) * ((k : ℝ) + 1 / 2)
            ≤ ((k : ℝ) + 1 / 2) ^ (2 : ℕ) := by nlinarith
          _ ≤ ‖z_of y + (k : ℂ)‖ ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) hre 2
    -- Split `range N` into `k < K₀` (`≤ K₀` terms of `1 / y^2`) and `k ≥ K₀` (telescoping `≤ 1 / (K₀ - 1/2) ≤ 2 / y`)!
    have hsum_split : ∑ k ∈ Finset.range N,
        (if k < K₀ then 1 / (y ^ (2 : ℕ)) else 1 / (((k : ℝ) - 1 / 2) * ((k : ℝ) + 1 / 2))) ≤
        4 / y := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k => k < K₀)]
      have h_lo : ∑ k ∈ (Finset.range N).filter (fun k => k < K₀),
          (if k < K₀ then 1 / (y ^ (2 : ℕ)) else 1 / (((k : ℝ) - 1 / 2) * ((k : ℝ) + 1 / 2))) ≤
          1 / y := by
        have hsub : (Finset.range N).filter (fun k => k < K₀) ⊆ Finset.range K₀ := by
          intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        have h1 : ∑ k ∈ (Finset.range N).filter (fun k => k < K₀),
            (if k < K₀ then 1 / (y ^ (2 : ℕ)) else 1 / (((k : ℝ) - 1 / 2) * ((k : ℝ) + 1 / 2))) =
            ∑ _k ∈ (Finset.range N).filter (fun k => k < K₀), (1 / (y ^ (2 : ℕ))) :=
          Finset.sum_congr rfl fun k hk => by simp only [(Finset.mem_filter.mp hk).2, ↓reduceIte]
        rw [h1, Finset.sum_const, nsmul_eq_mul]
        calc
          (((Finset.range N).filter (fun k => k < K₀)).card : ℝ) * (1 / (y ^ (2 : ℕ)))
            ≤ (K₀ : ℝ) * (1 / (y ^ (2 : ℕ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp [Finset.card_range])
          _ ≤ y * (1 / (y ^ (2 : ℕ))) :=
              mul_le_mul_of_nonneg_right (Nat.floor_le (le_of_lt hy_pos)) (by positivity)
          _ = 1 / y := by field_simp [ne_of_gt hy_pos]
      have h_hi : ∑ k ∈ (Finset.range N).filter (fun k => ¬k < K₀),
          (if k < K₀ then 1 / (y ^ (2 : ℕ)) else 1 / (((k : ℝ) - 1 / 2) * ((k : ℝ) + 1 / 2))) ≤
          3 / y := by
        by_cases hNK : N ≤ K₀
        · have hemp : (Finset.range N).filter (fun k => ¬k < K₀) = ∅ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
            omega
          rw [hemp, Finset.sum_empty]; positivity
        · have hKltN : K₀ < N := lt_of_not_ge hNK
          have hset : (Finset.range N).filter (fun k => ¬k < K₀) = Finset.Ico K₀ N := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hset]
          have h2 : ∑ k ∈ Finset.Ico K₀ N,
              (if k < K₀ then 1 / (y ^ (2 : ℕ)) else 1 / (((k : ℝ) - 1 / 2) * ((k : ℝ) + 1 / 2))) =
              ∑ j ∈ Finset.range (N - K₀),
                (1 / ((((K₀ + j : ℕ) : ℝ) - 1 / 2) * (((K₀ + j : ℕ) : ℝ) + 1 / 2))) := by
            have h1 : ∑ k ∈ Finset.Ico K₀ N,
                (if k < K₀ then 1 / (y ^ (2 : ℕ)) else 1 / (((k : ℝ) - 1 / 2) * ((k : ℝ) + 1 / 2))) =
                ∑ k ∈ Finset.Ico K₀ N, (1 / (((k : ℝ) - 1 / 2) * ((k : ℝ) + 1 / 2))) :=
              Finset.sum_congr rfl fun k hk => by
                simp only [not_lt.mpr (Finset.mem_Ico.mp hk).1, ↓reduceIte]
            rw [h1, Finset.sum_Ico_eq_sum_range]
          rw [h2]
          have htele : ∀ M : ℕ,
              ∑ j ∈ Finset.range M,
                (1 / ((((K₀ + j : ℕ) : ℝ) - 1 / 2) * (((K₀ + j : ℕ) : ℝ) + 1 / 2))) =
                1 / ((K₀ : ℝ) - 1 / 2) - 1 / (((K₀ + M : ℕ) : ℝ) - 1 / 2) := by
            intro M
            induction M with
            | zero => simp
            | succ m ihm =>
              rw [Finset.sum_range_succ, ihm]
              have hp1 : 0 < ((K₀ + m : ℕ) : ℝ) - 1 / 2 := by
                have : (20 : ℝ) ≤ ((K₀ + m : ℕ) : ℝ) := by
                  exact_mod_cast le_trans hK₀_ge20 (Nat.le_add_right K₀ m)
                linarith
              have hp2 : 0 < ((K₀ + m : ℕ) : ℝ) + 1 / 2 := by linarith
              have heq_m : ((K₀ + (m + 1) : ℕ) : ℝ) - 1 / 2 = ((K₀ + m : ℕ) : ℝ) + 1 / 2 := by
                push_cast; ring
              rw [heq_m]
              have hdiff : 1 / (((K₀ + m : ℕ) : ℝ) - 1 / 2) - 1 / (((K₀ + m : ℕ) : ℝ) + 1 / 2) =
                  1 / ((((K₀ + m : ℕ) : ℝ) - 1 / 2) * (((K₀ + m : ℕ) : ℝ) + 1 / 2)) := by
                rw [div_sub_div _ _ (ne_of_gt hp1) (ne_of_gt hp2)]
                congr 1; ring
              linarith [hdiff]
          rw [htele (N - K₀)]
          have hend_nn : 0 ≤ 1 / (((K₀ + (N - K₀) : ℕ) : ℝ) - 1 / 2) := by
            have : (20 : ℝ) ≤ ((K₀ + (N - K₀) : ℕ) : ℝ) := by
              exact_mod_cast le_trans hK₀_ge20 (Nat.le_add_right K₀ _)
            exact one_div_nonneg.mpr (by linarith)
          have hK₀_lo : y / 3 ≤ (K₀ : ℝ) - 1 / 2 := by
            have : y - 1 < (K₀ : ℝ) := by dsimp [K₀]; linarith [Nat.lt_floor_add_one y]
            linarith
          have hdiv_3 : 1 / ((K₀ : ℝ) - 1 / 2) ≤ 3 / y := by
            have := one_div_le_one_div_of_le (by positivity) hK₀_lo
            rwa [one_div_div] at this
          linarith
      have h13 : 1 / y + 3 / y = 4 / y := by ring
      linarith [h_lo, h_hi, h13]
    calc
      ‖G_N' N y‖
        ≤ ∑ k ∈ Finset.range N, ‖Complex.I * ((z_of y + (k : ℂ)) ^ (2 : ℕ))⁻¹‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N,
            (if k < K₀ then 1 / (y ^ (2 : ℕ)) else 1 / (((k : ℝ) - 1 / 2) * ((k : ℝ) + 1 / 2))) :=
          Finset.sum_le_sum fun k _ => hterm_bound k
      _ ≤ 4 / y := hsum_split
      _ ≤ 4 / T₁ := div_le_div_of_nonneg_left (by norm_num) (by linarith) hy
  -- Integrate `G_N N y * e_osc y` by parts for each `N`!
  have hIBP : ∀ N : ℕ,
      ‖∫ y : ℝ in T₁..T₂, G_N N y * e_osc y‖ ≤
        (‖G_N N T₂‖ + ‖G_N N T₁‖ + 12) / Real.log x := by
    intro N
    have hd_prod : ∀ y ∈ Set.uIcc T₁ T₂,
        HasDerivAt (fun u : ℝ => G_N N u * E_osc u) (G_N' N y * E_osc y + G_N N y * e_osc y) y := by
      intro y hy
      rw [Set.uIcc_of_le h₁₂] at hy
      exact (hd_GN N y hy.1).mul (hd_E y)
    have hc_GN : ContinuousOn (G_N N) (Set.Icc T₁ T₂) :=
      fun y hy => (hd_GN N y hy.1).continuousAt.continuousWithinAt
    have hc_GN' : ContinuousOn (G_N' N) (Set.Icc T₁ T₂) := by
      have hc_each : ∀ k : ℕ, ContinuousOn
          (fun y : ℝ => Complex.I * ((z_of y + (k : ℂ)) ^ (2 : ℕ))⁻¹) (Set.Icc T₁ T₂) := by
        intro k y hy
        have hne : z_of y + (k : ℂ) ≠ 0 := by
          intro h0
          have him : (z_of y + (k : ℂ)).im = 0 := by rw [h0]; simp
          simp [z_of] at him; linarith [hy.1]
        have hc_z : Continuous (fun u : ℝ => (z_of u + (k : ℂ)) ^ (2 : ℕ)) :=
          (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const)).pow 2
        have hc_inv : ContinuousAt (fun u : ℝ => ((z_of u + (k : ℂ)) ^ (2 : ℕ))⁻¹) y := by
          simpa only [Pi.inv_def] using hc_z.continuousAt.inv₀ (pow_ne_zero 2 hne)
        exact (continuousAt_const.mul hc_inv).continuousWithinAt
      clear hd_prod hc_GN
      dsimp [G_N']
      induction N with
      | zero =>
        have hc0 : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Set.Icc T₁ T₂) := continuousOn_const
        simpa using hc0
      | succ m ihm =>
        have hstep : (fun y : ℝ => ∑ k ∈ Finset.range (m + 1), Complex.I * ((z_of y + (k : ℂ)) ^ (2 : ℕ))⁻¹) =
            (fun y : ℝ => (∑ k ∈ Finset.range m, Complex.I * ((z_of y + (k : ℂ)) ^ (2 : ℕ))⁻¹) +
              Complex.I * ((z_of y + (m : ℂ)) ^ (2 : ℕ))⁻¹) := by
          ext y; exact Finset.sum_range_succ _ m
        rw [hstep]
        exact ihm.add (hc_each m)
    have hc_e : Continuous e_osc :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
    have hc_E : Continuous E_osc := hc_e.div_const _
    have hi1 : IntervalIntegrable (fun y : ℝ => G_N' N y * E_osc y) volume T₁ T₂ :=
      (hc_GN'.mul hc_E.continuousOn).intervalIntegrable_of_Icc h₁₂
    have hi2 : IntervalIntegrable (fun y : ℝ => G_N N y * e_osc y) volume T₁ T₂ :=
      (hc_GN.mul hc_e.continuousOn).intervalIntegrable_of_Icc h₁₂
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2] at hftc
    have heq : (∫ y : ℝ in T₁..T₂, G_N N y * e_osc y) =
        G_N N T₂ * E_osc T₂ - G_N N T₁ * E_osc T₁ - ∫ y : ℝ in T₁..T₂, G_N' N y * E_osc y := by
      rw [← hftc, add_sub_cancel_left]
    rw [heq]
    have hb_int : ‖∫ y : ℝ in T₁..T₂, G_N' N y * E_osc y‖ ≤ 12 / Real.log x := by
      have hpt : ∀ y ∈ Set.uIoc T₁ T₂, ‖G_N' N y * E_osc y‖ ≤ (4 / T₁) * (1 / Real.log x) := by
        intro y hy
        rw [Set.uIoc_of_le h₁₂] at hy
        rw [norm_mul, hE_norm y]
        exact mul_le_mul_of_nonneg_right (hGN'_le N y (le_of_lt hy.1)) (by positivity)
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [abs_of_nonneg (sub_nonneg.mpr h₁₂)] at hb
      have hlen : (4 / T₁) * (1 / Real.log x) * (T₂ - T₁) ≤ 12 / Real.log x := by
        have h1 : (4 / T₁) * (T₂ - T₁) ≤ 12 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          linarith
        calc
          (4 / T₁) * (1 / Real.log x) * (T₂ - T₁)
            = ((4 / T₁) * (T₂ - T₁)) * (1 / Real.log x) := by ring
          _ ≤ 12 * (1 / Real.log x) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 12 / Real.log x := by ring
      linarith
    have ht1 := norm_sub_le (G_N N T₂ * E_osc T₂ - G_N N T₁ * E_osc T₁)
      (∫ y : ℝ in T₁..T₂, G_N' N y * E_osc y)
    have ht2 := norm_sub_le (G_N N T₂ * E_osc T₂) (G_N N T₁ * E_osc T₁)
    rw [norm_mul, norm_mul, hE_norm T₂, hE_norm T₁] at ht2
    have hcomb : ‖G_N N T₂‖ * (1 / Real.log x) + ‖G_N N T₁‖ * (1 / Real.log x) + 12 / Real.log x =
        (‖G_N N T₂‖ + ‖G_N N T₁‖ + 12) / Real.log x := by ring
    linarith
  -- Pass `N → ∞` using uniform convergence `‖Complex.digamma (z_of y) - G_N N y‖` on `[T₁, T₂]`!
  let maj : ℕ → ℝ := fun k => (T₂ + 2) / (((k : ℝ) + 1 / 2) ^ (2 : ℕ))
  have hmaj_sum : Summable maj := by
    have h1 : Summable (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    have h2 : Summable (fun k : ℕ => 4 * ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ)))) := h1.mul_left 4
    refine Summable.of_nonneg_of_le (fun _ => by dsimp [maj]; exact div_nonneg (by linarith) (by positivity)) (fun k => ?_)
      (h2.mul_left (T₂ + 2))
    dsimp [maj]
    have hle : ((k + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 4 * (((k : ℝ) + 1 / 2) ^ (2 : ℕ)) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    rw [show (T₂ + 2) * (4 * (1 / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ)))) =
        (4 * (T₂ + 2)) / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hle, show 0 ≤ T₂ + 2 by linarith]
  have hterm_maj : ∀ (y : ℝ), y ∈ Set.Icc T₁ T₂ → ∀ k : ℕ,
      ‖digammaGaussTerm k (z_of y)‖ ≤ maj k := by
    intro y hy k
    unfold digammaGaussTerm
    have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hre : (k : ℝ) + 1 / 2 ≤ ‖z_of y + (k : ℂ)‖ :=
      le_trans (by simp [z_of]; linarith) (Complex.re_le_norm (z_of y + (k : ℂ)))
    have hzk_ne : z_of y + (k : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hre)
    have halg : (1 : ℂ) / ((k : ℂ) + 1) - 1 / (z_of y + (k : ℂ)) =
        (z_of y - 1) / (((k : ℂ) + 1) * (z_of y + (k : ℂ))) := by
      field_simp [hk1_ne, hzk_ne]; ring
    rw [halg, norm_div, norm_mul]
    have hnum : ‖z_of y - 1‖ ≤ T₂ + 2 := by
      have hw : z_of y - 1 = (-1 / 2 : ℂ) + (y : ℂ) * Complex.I := by dsimp [z_of]; ring
      rw [hw]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith [hy.1]), Complex.norm_I, mul_one]
      linarith [hy.2]
    have hk1_ge : (k : ℝ) + 1 / 2 ≤ ‖(k : ℂ) + 1‖ :=
      le_trans (by simp; linarith) (Complex.re_le_norm ((k : ℂ) + 1))
    dsimp [maj]
    exact div_le_div₀ (by linarith) hnum (by positivity)
      (by
        have hm := mul_le_mul hk1_ge hre (by positivity) (norm_nonneg _)
        rwa [← sq] at hm)
  have hrem_unif : ∀ (N : ℕ) (y : ℝ), y ∈ Set.Icc T₁ T₂ →
      ‖Complex.digamma (z_of y) - G_N N y‖ ≤ (∑' k : ℕ, maj k) - ∑ k ∈ Finset.range N, maj k := by
    intro N y hy
    have hz_re : 0 < (z_of y).re := by simp [z_of]
    have hs_z := summable_digammaGaussTerm hz_re
    have hdiff : Complex.digamma (z_of y) - G_N N y =
        ∑' j : ℕ, digammaGaussTerm (j + N) (z_of y) := by
      dsimp [G_N]
      rw [digamma_eq_gauss_tsum hz_re, ← hs_z.sum_add_tsum_nat_add N]
      ring
    have hmaj_tail : (∑' k : ℕ, maj k) - ∑ k ∈ Finset.range N, maj k = ∑' j : ℕ, maj (j + N) := by
      linarith [hmaj_sum.sum_add_tsum_nat_add N]
    rw [hdiff, hmaj_tail]
    have hs_shift : Summable (fun j : ℕ => ‖digammaGaussTerm (j + N) (z_of y)‖) :=
      (summable_nat_add_iff N).mpr hs_z.norm
    have hm_shift : Summable (fun j : ℕ => maj (j + N)) :=
      (summable_nat_add_iff N).mpr hmaj_sum
    exact le_trans (norm_tsum_le_tsum_norm hs_shift)
      (hs_shift.tsum_le_tsum (fun j => hterm_maj y hy (j + N)) hm_shift)
  have hc_dig : ContinuousOn (fun y : ℝ => Complex.digamma (z_of y) * e_osc y) (Set.Icc T₁ T₂) := by
    have hc_e : Continuous e_osc :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
    refine ContinuousOn.mul (fun y _ => ?_) hc_e.continuousOn
    have hG : DifferentiableAt ℂ Complex.Gamma (z_of y) :=
      Complex.differentiableAt_Gamma (z_of y) fun m hm => by
        have : (z_of y).re = -(m : ℝ) := by rw [hm]; simp
        simp [z_of] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hG_ne : Complex.Gamma (z_of y) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp [z_of])
    have hc_z : Continuous z_of := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have han : AnalyticAt ℂ Complex.Gamma (z_of y) := by
      have hopen : IsOpen {w : ℂ | (0 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hd_on : DifferentiableOn ℂ Complex.Gamma {w : ℂ | (0 : ℝ) < w.re} := fun w hw =>
        (Complex.differentiableAt_Gamma w fun m hm => by
          have : w.re = -(m : ℝ) := by rw [hm]; simp
          have hw_re : (0 : ℝ) < w.re := hw
          linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
      exact (hd_on.analyticOnNhd hopen) (z_of y) (by simp [z_of])
    have hc_at : ContinuousAt (fun u : ℝ => Complex.digamma (z_of u)) y := by
      have h1 := (han.deriv.continuousAt.comp hc_z.continuousAt)
      have h2 := (han.continuousAt.comp hc_z.continuousAt).inv₀ hG_ne
      simpa only [Complex.digamma_def, logDeriv_apply, div_eq_mul_inv, Pi.mul_def, Pi.inv_def, Function.comp_def]
        using h1.mul h2
    exact hc_at.continuousWithinAt
  have htend_maj0 : Filter.Tendsto (fun N : ℕ => (∑' k : ℕ, maj k) - ∑ k ∈ Finset.range N, maj k)
      Filter.atTop (nhds 0) := by
    have hc : Filter.Tendsto (fun _ : ℕ => ∑' k : ℕ, maj k) Filter.atTop (nhds (∑' k : ℕ, maj k)) :=
      tendsto_const_nhds
    simpa using hc.sub hmaj_sum.hasSum.tendsto_sum_nat
  have htend_int : Filter.Tendsto (fun N : ℕ => ‖∫ y : ℝ in T₁..T₂, G_N N y * e_osc y‖)
      Filter.atTop (nhds ‖∫ y : ℝ in T₁..T₂, Complex.digamma (z_of y) * e_osc y‖) := by
    refine Filter.Tendsto.norm ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht0 : Filter.Tendsto
        (fun N : ℕ => ((∑' k : ℕ, maj k) - ∑ k ∈ Finset.range N, maj k) * (T₂ - T₁))
        Filter.atTop (nhds 0) := by
      simpa using htend_maj0.mul_const (T₂ - T₁)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) ht0
    have hc_GN : ContinuousOn (fun y : ℝ => G_N N y * e_osc y) (Set.Icc T₁ T₂) := by
      have hc_e : Continuous e_osc :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
      exact (ContinuousOn.mul (fun y hy => (hd_GN N y hy.1).continuousAt.continuousWithinAt) hc_e.continuousOn)
    rw [← intervalIntegral.integral_sub (hc_GN.intervalIntegrable_of_Icc h₁₂)
      (hc_dig.intervalIntegrable_of_Icc h₁₂)]
    have hpt : ∀ y ∈ Set.uIoc T₁ T₂,
        ‖G_N N y * e_osc y - Complex.digamma (z_of y) * e_osc y‖ ≤
          (∑' k : ℕ, maj k) - ∑ k ∈ Finset.range N, maj k := by
      intro y hy
      rw [Set.uIoc_of_le h₁₂] at hy
      rw [← sub_mul, norm_mul]
      have he1 : ‖e_osc y‖ = 1 := by
        dsimp [e_osc]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
      rw [he1, mul_one, norm_sub_rev]
      exact hrem_unif N y ⟨le_of_lt hy.1, hy.2⟩
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (sub_nonneg.mpr h₁₂)] at hb
    exact hb
  have htend_rhs : Filter.Tendsto (fun N : ℕ => (‖G_N N T₂‖ + ‖G_N N T₁‖ + 12) / Real.log x)
      Filter.atTop (nhds ((‖Complex.digamma (z_of T₂)‖ + ‖Complex.digamma (z_of T₁)‖ + 12) / Real.log x)) := by
    have ht_pt : ∀ y ∈ Set.Icc T₁ T₂,
        Filter.Tendsto (fun N : ℕ => ‖G_N N y‖) Filter.atTop (nhds ‖Complex.digamma (z_of y)‖) := by
      intro y hy
      refine Filter.Tendsto.norm ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htend_maj0
      rw [norm_sub_rev]; exact hrem_unif N y hy
    exact (((ht_pt T₂ ⟨h₁₂, le_rfl⟩).add (ht_pt T₁ ⟨le_rfl, h₁₂⟩)).add tendsto_const_nhds).div_const _
  have hlim_le := le_of_tendsto_of_tendsto htend_int htend_rhs (Filter.Eventually.of_forall hIBP)
  -- Bound `‖Complex.digamma (z_of T_j)‖` via `norm_digamma_le` from `FunctionalEqChi`!
  have hd1 := norm_digamma_le (z := z_of T₁) (by simp [z_of]) (by simp [z_of]; norm_num)
    (by simp [z_of, abs_of_pos (by linarith : 0 < T₁)]; linarith)
  have hd2 := norm_digamma_le (z := z_of T₂) (by simp [z_of]) (by simp [z_of]; norm_num)
    (by simp [z_of, abs_of_pos (by linarith : 0 < T₂)]; linarith)
  simp only [z_of, Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div,
    Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero, zero_add,
    abs_of_pos (show 0 < T₁ by linarith), abs_of_pos (show 0 < T₂ by linarith)] at hd1 hd2
  have hlog1 : Real.log (T₁ + 2) ≤ Real.log T₂ + 1 := by
    have hl := Real.log_le_log (by linarith) (by linarith : T₁ + 2 ≤ 2 * T₂)
    rw [Real.log_mul (by norm_num) (by linarith)] at hl
    linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlog2 : Real.log (T₂ + 2) ≤ Real.log T₂ + 1 := by
    have hl := Real.log_le_log (by linarith) (by linarith : T₂ + 2 ≤ 2 * T₂)
    rw [Real.log_mul (by norm_num) (by linarith)] at hl
    linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  refine le_trans hlim_le (div_le_div_of_nonneg_right ?_ (le_of_lt hlogx_pos))
  have hlogT₂_nn : 0 ≤ Real.log T₂ := Real.log_nonneg (by linarith)
  dsimp only [z_of]
  linarith [hd1, hd2, hlog1, hlog2, hlogT₂_nn]

/-! ## Part 3: Multiplicity of `riemannZeta₁` & Main Gonek–Landau Theorem -/

/-- Exact multiplicity identity `analyticOrderNatAt riemannZeta₁ ρ = zetaZeroMult ρ` for `ρ ≠ 1`. -/
private lemma analyticOrderNatAt_riemannZeta₁_eq' {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta₁ ρ = zetaZeroMult ρ := by
  unfold zetaZeroMult
  have hopen : IsOpen {z : ℂ | z ≠ (1 : ℂ)} := isOpen_ne
  have heq : riemannZeta =ᶠ[nhds ρ] ((fun z : ℂ => (z - 1)⁻¹) * riemannZeta₁) := by
    filter_upwards [hopen.mem_nhds hρ1] with z hz
    exact riemannZeta_eq_inv_sub_mul hz
  have han_inv : AnalyticAt ℂ (fun z : ℂ => (z - 1)⁻¹) ρ :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hρ1)
  have han_z1 : AnalyticAt ℂ riemannZeta₁ ρ :=
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ) ρ trivial
  have ha0 : analyticOrderAt (fun z : ℂ => (z - 1)⁻¹) ρ = 0 :=
    han_inv.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hρ1))
  have hinv_ne_top : analyticOrderAt (fun z : ℂ => (z - 1)⁻¹) ρ ≠ ⊤ := by simp [ha0]
  have hinv_ord0 : analyticOrderNatAt (fun z : ℂ => (z - 1)⁻¹) ρ = 0 := by
    simp [analyticOrderNatAt, ha0]
  have hz1_ne_top : analyticOrderAt riemannZeta₁ ρ ≠ ⊤ := by
    intro htop
    have hzero := (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ trivial (analyticOrderAt_eq_top.mp htop)
    have h1 := hzero (Set.mem_univ (1 : ℂ))
    simp at h1
  have hord_congr := analyticOrderAt_congr heq
  have hmul := analyticOrderNatAt_mul han_inv han_z1 hinv_ne_top hz1_ne_top
  rw [hinv_ord0, zero_add] at hmul
  unfold analyticOrderNatAt at hmul ⊢
  rw [← hmul, ← hord_congr]

/-- Uniform partial-sum passage for the right vertical edge integral in `right_edge_bound`. -/
private lemma right_edge_tendsto_int
    {T₁ T₂ σ₁ x : ℝ} (h₁₂ : T₁ ≤ T₂) (hσ₁_gt1 : 1 < σ₁)
    (hsum_σ₁ : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)))
    (term_r : ℕ → ℝ → ℂ)
    (hterm_zero : term_r 0 = fun _ : ℝ => (0 : ℂ))
    (hterm_one : term_r 1 = fun _ : ℝ => (0 : ℂ))
    (hterm_explicit : ∀ n : ℕ, 2 ≤ n → ∀ y : ℝ,
      term_r n y = ((((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) * (x ^ σ₁) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.log (x / (n : ℝ)) * y : ℝ) : ℂ))))
    (hterm_norm : ∀ (n : ℕ) (y : ℝ),
      ‖term_r n y‖ = ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) * (x ^ σ₁))
    (hpt_tsum : ∀ y : ℝ,
      -(logDeriv riemannZeta ((σ₁ : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (((σ₁ : ℂ) + (y : ℂ) * Complex.I) * (Real.log x : ℂ))) =
      ∑' n : ℕ, term_r n y) :
    Filter.Tendsto
      (fun N : ℕ => ∫ y : ℝ in T₁..T₂, ∑ n ∈ Finset.range N, term_r n y)
      Filter.atTop
      (nhds (∫ y : ℝ in T₁..T₂,
        -(logDeriv riemannZeta ((σ₁ : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (((σ₁ : ℂ) + (y : ℂ) * Complex.I) * (Real.log x : ℂ))))) := by
  let g : ℂ → ℂ := fun s => Complex.exp (s * (Real.log x : ℂ))
  have hc_full : ContinuousOn (fun y : ℝ => -(logDeriv riemannZeta ((σ₁ : ℂ) + (y : ℂ) * Complex.I) *
      g ((σ₁ : ℂ) + (y : ℂ) * Complex.I))) (Set.Icc T₁ T₂) := by
    let seg : ℝ → ℂ := fun v => (σ₁ : ℂ) + (v : ℂ) * Complex.I
    intro y _
    have hs1 : seg y ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [seg] at this; linarith
    have hnz : riemannZeta (seg y) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (s := seg y) (by simp [seg]; linarith)
    have han := analyticOn_riemannZeta (seg y) hs1
    have hc_seg : Continuous seg :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hg_c : Continuous g := Complex.continuous_exp.comp (continuous_id.mul continuous_const)
    have h1 := han.deriv.continuousAt.comp hc_seg.continuousAt (x := y)
    have h2 := (han.continuousAt.comp hc_seg.continuousAt (x := y)).inv₀ hnz
    have h3 := (hg_c.comp hc_seg).continuousAt (x := y)
    have hc_at : ContinuousAt (fun v : ℝ => -(logDeriv riemannZeta (seg v) * g (seg v))) y := by
      simpa only [logDeriv_apply, div_eq_mul_inv, Pi.mul_def, Pi.inv_def, Pi.neg_def, Function.comp_def]
        using ((h1.mul h2).mul h3).neg
    exact hc_at.continuousWithinAt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let maj_r : ℕ → ℝ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) * (x ^ σ₁)
  have hmaj_r_sum : Summable maj_r := hsum_σ₁.mul_right (x ^ σ₁)
  have ht0_r : Filter.Tendsto
      (fun N : ℕ => ((∑' n : ℕ, maj_r n) - ∑ n ∈ Finset.range N, maj_r n) * (T₂ - T₁))
      Filter.atTop (nhds 0) := by
    have hc : Filter.Tendsto (fun _ : ℕ => ∑' n : ℕ, maj_r n) Filter.atTop (nhds (∑' n : ℕ, maj_r n)) :=
      tendsto_const_nhds
    simpa using (hc.sub hmaj_r_sum.hasSum.tendsto_sum_nat).mul_const (T₂ - T₁)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) ht0_r
  have hc_part : Continuous (fun y : ℝ => ∑ n ∈ Finset.range N, term_r n y) := by
    refine continuous_sum_finset_gl (Finset.range N) fun n _ => ?_
    by_cases hn2 : 2 ≤ n
    · rw [funext (hterm_explicit n hn2)]
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
    · have hlt2 : n < 2 := not_le.mp hn2
      interval_cases n
      · rw [hterm_zero]; exact continuous_const
      · rw [hterm_one]; exact continuous_const
  have hi_full : IntervalIntegrable
      (fun y : ℝ => -(logDeriv riemannZeta ((σ₁ : ℂ) + (y : ℂ) * Complex.I) *
        g ((σ₁ : ℂ) + (y : ℂ) * Complex.I))) volume T₁ T₂ :=
    hc_full.intervalIntegrable_of_Icc h₁₂
  rw [← intervalIntegral.integral_sub (hc_part.intervalIntegrable T₁ T₂) hi_full]
  have hpt : ∀ y ∈ Set.uIoc T₁ T₂,
      ‖(∑ n ∈ Finset.range N, term_r n y) -
        (-(logDeriv riemannZeta ((σ₁ : ℂ) + (y : ℂ) * Complex.I) *
          g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
        (∑' n : ℕ, maj_r n) - ∑ n ∈ Finset.range N, maj_r n := by
    intro y _
    rw [hpt_tsum y, norm_sub_rev]
    have hs_y : Summable (fun n : ℕ => term_r n y) :=
      Summable.of_norm (hmaj_r_sum.congr fun n => (hterm_norm n y).symm)
    have hdiff : (∑' n : ℕ, term_r n y) - ∑ n ∈ Finset.range N, term_r n y =
        ∑' j : ℕ, term_r (j + N) y := by
      linear_combination -(hs_y.sum_add_tsum_nat_add N)
    have hmaj_tail : (∑' n : ℕ, maj_r n) - ∑ n ∈ Finset.range N, maj_r n =
        ∑' j : ℕ, maj_r (j + N) := by
      linarith [hmaj_r_sum.sum_add_tsum_nat_add N]
    rw [hdiff, hmaj_tail]
    have hs_shift : Summable (fun j : ℕ => ‖term_r (j + N) y‖) :=
      (summable_nat_add_iff N).mpr hs_y.norm
    have hm_shift : Summable (fun j : ℕ => maj_r (j + N)) :=
      (summable_nat_add_iff N).mpr hmaj_r_sum
    exact le_trans (norm_tsum_le_tsum_norm hs_shift)
      (hs_shift.tsum_le_tsum (fun j => le_of_eq (hterm_norm (j + N) y)) hm_shift)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.mpr h₁₂)] at hb
  exact hb

/-- Right vertical edge (`σ₁ + y * I`, `σ₁ = 1 + (log T)⁻¹`) explicit-formula bound. -/
private lemma right_edge_bound
    {T T₁ T₂ x θ_shift : ℝ} {a b : ℕ}
    (hb : 0 < b) (hba : b < a) (hx_def : x = (a : ℝ) / (b : ℝ))
    (hT : Real.exp 2000 ≤ T) (h₁₂ : T₁ ≤ T₂) (hT_len : T ≤ T₂ - T₁)
    (hcos_nn : 0 ≤ Real.cos θ_shift)
    (hab_lt : (a : ℝ) * (b : ℝ) < T ^ (2 : ℕ)) :
    let σ₁ : ℝ := 1 + (Real.log T)⁻¹
    let g : ℂ → ℂ := fun s => Complex.exp (s * (Real.log x : ℂ))
    let e_shift : ℂ := Complex.exp (Complex.I * (θ_shift : ℂ))
    let scale : ℂ := e_shift / (2 * (Real.pi : ℂ) * Complex.I * (Real.sqrt x : ℂ))
    let Λ_ab : ℝ :=
      if hex : ∃ n₀ : ℕ, (n₀ : ℝ) = x then ArithmeticFunction.vonMangoldt (Classical.choose hex) else 0
    ((scale * (Complex.I * ∫ y : ℝ in T₁..T₂,
        logDeriv riemannZeta ((σ₁ : ℂ) + (y : ℂ) * Complex.I) *
          g ((σ₁ : ℂ) + (y : ℂ) * Complex.I))).re) ≤
      -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt x) * Real.cos θ_shift +
        (1000 + 20 * maxLogDerivZeta₁OnOneTwo) *
          Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
  intro σ₁ g e_shift scale Λ_ab
  have he2000 : (2000 : ℝ) < Real.exp 2000 := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hT_pos : 0 < T := by linarith
  have hlogT_ge : 2000 ≤ Real.log T := by
    have hl := Real.log_le_log (Real.exp_pos 2000) hT
    rwa [Real.log_exp] at hl
  have hlogT_pos : 0 < Real.log T := by linarith
  obtain ⟨hx_gt1_0, _, hsqrtx_le_0, _⟩ := inv_sqrt_mul_log_le_sqrt_mul hb hba
  have hx_gt1 : 1 < x := by simpa [hx_def] using hx_gt1_0
  have hsqrtx_le : Real.sqrt x ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := by simpa [hx_def] using hsqrtx_le_0
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
  have hsqrtx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (lt_trans hb hba)
  have hx_lt_T2 : x < T ^ (2 : ℕ) := by
    have hxa : x ≤ (a : ℝ) := by rw [hx_def]; exact div_le_self (le_of_lt ha_pos) hb_ge1
    have ha_ab : (a : ℝ) ≤ (a : ℝ) * (b : ℝ) := le_mul_of_one_le_right (le_of_lt ha_pos) hb_ge1
    linarith
  have hlogx_le_2logT : Real.log x ≤ 2 * Real.log T := by
    have hl := Real.log_le_log hx_pos (le_of_lt hx_lt_T2)
    rwa [Real.log_pow, Nat.cast_ofNat] at hl
  have hx_σ1_sub_half : x ^ (σ₁ - 1 / 2) ≤ 8 * Real.sqrt x := by
    have hsub : σ₁ - 1 / 2 = (1 / 2 : ℝ) + (Real.log T)⁻¹ := by dsimp [σ₁]; ring
    rw [hsub, Real.rpow_add hx_pos, ← Real.sqrt_eq_rpow]
    have hx_inv : x ^ ((Real.log T)⁻¹) ≤ 8 := by
      rw [Real.rpow_def_of_pos hx_pos]
      have hprod : Real.log x * (Real.log T)⁻¹ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hlogT_pos]; exact hlogx_le_2logT
      have he2 : Real.exp 2 ≤ 8 := by
        have h3 : (Real.exp 1) ^ (2 : ℕ) ≤ (2.8 : ℝ) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (by linarith [Real.exp_one_lt_d9]) 2
        have hrw : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        linarith
      exact le_trans (Real.exp_le_exp.mpr hprod) he2
    linarith [mul_le_mul_of_nonneg_left hx_inv (le_of_lt hsqrtx_pos)]
  have hσ₁_gt1 : 1 < σ₁ := by dsimp [σ₁]; linarith [inv_pos.mpr hlogT_pos]
  obtain ⟨hsum_σ₁, htsum_σ₁_le⟩ := tsum_vonMangoldt_sigma_one_le
    (le_trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2000)) hT)
  have hscale_I : ∀ w : ℂ, scale * (Complex.I * w) =
      -(e_shift / (2 * (Real.pi : ℂ) * (Real.sqrt x : ℂ))) * (-w) := by
    intro w
    dsimp [scale]
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    have hsx : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrtx_pos)
    field_simp [hp, hsx, Complex.I_ne_zero]
  rw [hscale_I, ← intervalIntegral.integral_neg]
  let term_r : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      ((σ₁ : ℂ) + (y : ℂ) * Complex.I) n * g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)
  have hpt_tsum : ∀ y : ℝ, -(logDeriv riemannZeta ((σ₁ : ℂ) + (y : ℂ) * Complex.I) *
      g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) = ∑' n : ℕ, term_r n y := by
    intro y
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (s := (σ₁ : ℂ) + (y : ℂ) * Complex.I) (by simp [hσ₁_gt1])
    have hld : -(logDeriv riemannZeta ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) =
        LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((σ₁ : ℂ) + (y : ℂ) * Complex.I) := by
      rw [logDeriv_apply, hL]; ring
    rw [neg_mul_eq_neg_mul, hld]
    unfold LSeries
    rw [← tsum_mul_right]
  have hterm_norm : ∀ (n : ℕ) (y : ℝ),
      ‖term_r n y‖ = ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) * (x ^ σ₁) := by
    intro n y
    dsimp [term_r, g]
    rw [norm_mul, Complex.norm_exp]
    have hre_g : (((σ₁ : ℂ) + (y : ℂ) * Complex.I) * (Real.log x : ℂ)).re = Real.log x * σ₁ := by
      simp; ring
    rw [hre_g, ← Real.rpow_def_of_pos hx_pos]
    congr 1
    by_cases hn0 : n = 0
    · subst hn0; simp [LSeries.term]
    · simp only [LSeries.term, hn0, ↓reduceIte]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
      simp
  have hterm_explicit : ∀ (n : ℕ), 2 ≤ n → ∀ y : ℝ,
      term_r n y = ((((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) * (x ^ σ₁) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.log (x / (n : ℝ)) * y : ℝ) : ℂ))) := by
    intro n hn2 y
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_c_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    dsimp [term_r, g]
    simp only [LSeries.term, hn0, ↓reduceIte]
    rw [Complex.cpow_def_of_ne_zero hn_c_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (le_of_lt hn_pos), div_eq_mul_inv, ← Complex.exp_neg,
      mul_assoc, ← Complex.exp_add]
    have hexp_split : -((Real.log (n : ℝ) : ℂ) * ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) +
        ((σ₁ : ℂ) + (y : ℂ) * Complex.I) * (Real.log x : ℂ) =
        (((σ₁ * Real.log x - σ₁ * Real.log (n : ℝ) : ℝ) : ℂ)) +
          Complex.I * ((((Real.log x - Real.log (n : ℝ)) * y : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hexp_split, Complex.exp_add, ← Real.log_div (ne_of_gt hx_pos) (ne_of_gt hn_pos)]
    have hreal_part : Complex.exp (((σ₁ * Real.log x - σ₁ * Real.log (n : ℝ) : ℝ) : ℂ)) =
        (((x ^ σ₁ / ((n : ℝ) ^ σ₁)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_sub,
        mul_comm σ₁ (Real.log x), ← Real.rpow_def_of_pos hx_pos,
        mul_comm σ₁ (Real.log (n : ℝ)), ← Real.rpow_def_of_pos hn_pos, Complex.ofReal_div]
    rw [hreal_part]
    push_cast; ring
  have hnonres_bound : ∀ N : ℕ,
      ‖(e_shift / (2 * (Real.pi : ℂ) * (Real.sqrt x : ℂ))) *
        ∑ n ∈ (Finset.range N).filter (fun n : ℕ => (n : ℝ) ≠ x),
          ∫ y : ℝ in T₁..T₂, term_r n y‖ ≤
      (1000 + 20 * maxLogDerivZeta₁OnOneTwo) *
        Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
    intro N
    have he_norm : ‖e_shift‖ = 1 := by
      dsimp [e_shift]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ_shift
    have hpre_norm : ‖e_shift / (2 * (Real.pi : ℂ) * (Real.sqrt x : ℂ))‖ ≤
        1 / (4 * Real.sqrt x) := by
      rw [norm_div, he_norm, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hsqrtx_pos]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi] : (4 : ℝ) ≤ 2 * Real.pi)
          (le_of_lt hsqrtx_pos))
    let S_all := (Finset.range N).filter (fun n : ℕ => 2 ≤ n ∧ (n : ℝ) ≠ x)
    have hdrop01 : ∑ n ∈ (Finset.range N).filter (fun n : ℕ => (n : ℝ) ≠ x),
        (∫ y : ℝ in T₁..T₂, term_r n y) =
        ∑ n ∈ S_all, (∫ y : ℝ in T₁..T₂, term_r n y) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        ((Finset.range N).filter (fun n : ℕ => (n : ℝ) ≠ x)) (fun n : ℕ => 2 ≤ n)]
      have h01 : ∑ n ∈ ((Finset.range N).filter (fun n : ℕ => (n : ℝ) ≠ x)).filter (fun n => ¬2 ≤ n),
          (∫ y : ℝ in T₁..T₂, term_r n y) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hlt2 : n < 2 := not_le.mp (Finset.mem_filter.mp hn).2
        interval_cases n <;> simp [term_r, LSeries.term]
      have hS_eq : ((Finset.range N).filter (fun n : ℕ => (n : ℝ) ≠ x)).filter (fun n => 2 ≤ n) = S_all := by
        ext n; simp only [S_all, Finset.mem_filter]; tauto
      rw [h01, add_zero, hS_eq]
    rw [hdrop01]
    have h_each_osc : ∀ n ∈ S_all,
        (1 / (4 * Real.sqrt x)) * ‖∫ y : ℝ in T₁..T₂, term_r n y‖ ≤
          ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) *
            (x ^ (σ₁ - 1 / 2)) * (1 / |Real.log (x / (n : ℝ))|) := by
      intro n hn
      obtain ⟨_, hn2, hnx⟩ := Finset.mem_filter.mp hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hω_ne : Real.log (x / (n : ℝ)) ≠ 0 := by
        intro h0
        have h1 : x / (n : ℝ) = 1 := by
          have := congrArg Real.exp h0
          rwa [Real.exp_log (div_pos hx_pos hn_pos), Real.exp_zero] at this
        exact hnx ((div_eq_one_iff_eq (ne_of_gt hn_pos)).mp h1).symm
      have hrew_int : (∫ y : ℝ in T₁..T₂, term_r n y) =
          ((((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) * (x ^ σ₁) : ℝ) : ℂ) *
            ∫ y : ℝ in T₁..T₂, Complex.exp (Complex.I * (((Real.log (x / (n : ℝ)) * y : ℝ) : ℂ))) := by
        simp_rw [hterm_explicit n hn2, intervalIntegral.integral_const_mul]
      rw [hrew_int, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) (by positivity))]
      have hosc := norm_integral_exp_I_mul_le (T₁ := T₁) (T₂ := T₂) hω_ne
      have hx_div : x ^ σ₁ / Real.sqrt x = x ^ (σ₁ - 1 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos]
      calc
        (1 / (4 * Real.sqrt x)) *
            ((((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) * (x ^ σ₁)) *
              ‖∫ y : ℝ in T₁..T₂, Complex.exp (Complex.I * (((Real.log (x / (n : ℝ)) * y : ℝ) : ℂ)))‖)
          ≤ (1 / (4 * Real.sqrt x)) *
              ((((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) * (x ^ σ₁)) *
                (2 / |Real.log (x / (n : ℝ))|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hosc (by positivity)) (by positivity)
        _ = (1 / 2) * (((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) *
              (x ^ σ₁ / Real.sqrt x) * (1 / |Real.log (x / (n : ℝ))|)) := by ring
        _ ≤ 1 * (((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) *
              (x ^ (σ₁ - 1 / 2)) * (1 / |Real.log (x / (n : ℝ))|)) := by
            rw [hx_div]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := one_mul _
    let isNear : ℕ → Prop := fun n => x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x
    let S_near := S_all.filter isNear
    let S_far := S_all.filter (fun n => ¬isNear n)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := div_one_add_le_log_one_add (u := 1) zero_le_one
      norm_num at h; exact h
    have h_far_sum : ∑ n ∈ S_far,
        ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) *
          (x ^ (σ₁ - 1 / 2)) * (1 / |Real.log (x / (n : ℝ))|) ≤
        (16 + 16 * maxLogDerivZeta₁OnOneTwo) *
          Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
      have h_far_pt : ∀ n ∈ S_far, 1 / |Real.log (x / (n : ℝ))| ≤ 2 := by
        intro n hn
        obtain ⟨hS, hnot⟩ := Finset.mem_filter.mp hn
        have hn2 := (Finset.mem_filter.mp hS).2.1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hfar : (n : ℝ) ≤ x / 2 ∨ 2 * x ≤ (n : ℝ) := by
          by_cases h1 : (n : ℝ) ≤ x / 2
          · exact Or.inl h1
          · exact Or.inr (le_of_not_gt fun h2 => hnot ⟨lt_of_not_ge h1, h2⟩)
        have habs_ge : (1 / 2 : ℝ) ≤ |Real.log (x / (n : ℝ))| := by
          rcases hfar with hlo | hhi
          · have h2 : 2 ≤ x / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
            rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
            exact le_trans hlog2_ge (Real.log_le_log zero_lt_two h2)
          · have h2 : 2 ≤ (n : ℝ) / x := (le_div_iff₀ hx_pos).mpr hhi
            have hneg : Real.log (x / (n : ℝ)) = -Real.log ((n : ℝ) / x) := by
              rw [← Real.log_inv, inv_div]
            rw [hneg, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
            exact le_trans hlog2_ge (Real.log_le_log zero_lt_two h2)
        have hd := one_div_le_one_div_of_le (by norm_num) habs_ge
        norm_num at hd
        simpa only [one_div] using hd
      have hpart_le_tsum : ∑ n ∈ S_far, ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) ≤
          ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) :=
        hsum_σ₁.sum_le_tsum S_far (fun n _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      have hM_nn := maxLogDerivZeta₁OnOneTwo_spec.1
      calc
        ∑ n ∈ S_far,
            ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) *
              (x ^ (σ₁ - 1 / 2)) * (1 / |Real.log (x / (n : ℝ))|)
          ≤ ∑ n ∈ S_far, ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) *
              (x ^ (σ₁ - 1 / 2)) * 2 :=
            Finset.sum_le_sum fun n hn =>
              mul_le_mul_of_nonneg_left (h_far_pt n hn) (by positivity)
        _ = (2 * x ^ (σ₁ - 1 / 2)) *
              ∑ n ∈ S_far, ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (2 * (8 * Real.sqrt ((a : ℝ) * (b : ℝ)))) * ((maxLogDerivZeta₁OnOneTwo + 1) * Real.log T) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (le_trans hx_σ1_sub_half
              (mul_le_mul_of_nonneg_left hsqrtx_le (by norm_num))) zero_le_two)
              (le_trans hpart_le_tsum htsum_σ₁_le)
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ ≤ (16 + 16 * maxLogDerivZeta₁OnOneTwo) * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
            have hL2 : Real.log T ≤ (Real.log T) ^ (2 : ℕ) := by nlinarith
            have h1 : (2 * (8 * Real.sqrt ((a : ℝ) * (b : ℝ)))) * ((maxLogDerivZeta₁OnOneTwo + 1) * Real.log T) =
                ((16 + 16 * maxLogDerivZeta₁OnOneTwo) * Real.sqrt ((a : ℝ) * (b : ℝ))) * Real.log T := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_left hL2 (by positivity)
    have h_near_sum : ∑ n ∈ S_near,
        ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) *
          (x ^ (σ₁ - 1 / 2)) * (1 / |Real.log (x / (n : ℝ))|) ≤
        960 * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
      have h_near_pt : ∀ n ∈ S_near,
          ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) *
            (x ^ (σ₁ - 1 / 2)) * (1 / |Real.log (x / (n : ℝ))|) ≤
          (96 * Real.sqrt x * Real.log T) * (1 / |x - (n : ℝ)|) := by
        intro n hn
        obtain ⟨hS, hnear⟩ := Finset.mem_filter.mp hn
        obtain ⟨_, hn2, hnx⟩ := Finset.mem_filter.mp hS
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hΛ_le : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 3 * Real.log T := by
          have hv := ArithmeticFunction.vonMangoldt_le_log (n := n)
          have hln : Real.log (n : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hn_pos (le_of_lt hnear.2)
          rw [Real.log_mul (by norm_num) (ne_of_gt hx_pos)] at hln
          have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
          linarith
        have hpow_le : 1 / ((n : ℝ) ^ σ₁) ≤ 2 / x := by
          have h1 : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ σ₁ :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (le_of_lt hσ₁_gt1)
          rw [Real.rpow_one] at h1
          have h2 : x / 2 ≤ (n : ℝ) := le_of_lt hnear.1
          have hd := one_div_le_one_div_of_le (by positivity) (le_trans h2 h1)
          rwa [one_div_div] at hd
        have hlog_inv : 1 / |Real.log (x / (n : ℝ))| ≤ (2 * x) * (1 / |x - (n : ℝ)|) := by
          have hne_sub : |x - (n : ℝ)| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hnx.symm)
          have hpos_sub : 0 < |x - (n : ℝ)| := lt_of_le_of_ne (abs_nonneg _) hne_sub.symm
          have hge := abs_log_div_ge hx_pos hnear.1 hnear.2
          have hd := one_div_le_one_div_of_le (div_pos hpos_sub (by positivity)) hge
          rw [one_div_div] at hd
          exact le_of_le_of_eq hd (div_eq_mul_one_div (2 * x) |x - (n : ℝ)|)
        calc
          ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) *
              (x ^ (σ₁ - 1 / 2)) * (1 / |Real.log (x / (n : ℝ))|)
            = (ArithmeticFunction.vonMangoldt n : ℝ) * (1 / ((n : ℝ) ^ σ₁)) *
                (x ^ (σ₁ - 1 / 2)) * (1 / |Real.log (x / (n : ℝ))|) := by ring
          _ ≤ (3 * Real.log T) * (2 / x) * (8 * Real.sqrt x) * ((2 * x) * (1 / |x - (n : ℝ)|)) := by
              have m1 := mul_le_mul hΛ_le hpow_le (by positivity) (by positivity)
              have m2 := mul_le_mul m1 hx_σ1_sub_half (by positivity) (by positivity)
              exact mul_le_mul m2 hlog_inv (by positivity) (by positivity)
          _ = (96 * Real.sqrt x * Real.log T) * (1 / |x - (n : ℝ)|) := by
              field_simp [ne_of_gt hx_pos]; ring
      let Kx : ℕ := ⌊x⌋₊
      let Mx : ℕ := ⌈2 * x⌉₊
      have hMx_ge2 : 2 ≤ Mx := by
        have : (2 : ℝ) < 2 * x := by linarith
        exact_mod_cast le_of_lt (lt_of_lt_of_le this (Nat.le_ceil _))
      have hMx_le_2T2 : (Mx : ℝ) ≤ 2 * (T ^ (2 : ℕ)) + 1 := by
        have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * x)
        linarith
      have hlogMx : Real.log (Mx : ℝ) ≤ 3 * Real.log T := by
        have h3T2 : 2 * (T ^ (2 : ℕ)) + 1 ≤ T ^ (3 : ℕ) := by nlinarith [show (2000 : ℝ) ≤ T by linarith]
        have hl := Real.log_le_log (by positivity) (le_trans hMx_le_2T2 h3T2)
        rwa [Real.log_pow, Nat.cast_ofNat] at hl
      let S_mid := S_near.filter (fun n => n = Kx ∨ n = Kx + 1)
      let S_lt := (S_near.filter (fun n => ¬(n = Kx ∨ n = Kx + 1))).filter (fun n => n < Kx)
      let S_gt := (S_near.filter (fun n => ¬(n = Kx ∨ n = Kx + 1))).filter (fun n => ¬n < Kx)
      have h_mid : ∑ n ∈ S_mid, (1 / |x - (n : ℝ)|) ≤ 2 * (b : ℝ) := by
        have hpt_b : ∀ n ∈ S_mid, 1 / |x - (n : ℝ)| ≤ (b : ℝ) := by
          intro n hn
          have hnx : (n : ℝ) ≠ x := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2.2
          have hne_nat : a ≠ b * n := fun heq => hnx (by rw [hx_def, heq]; push_cast; field_simp [ne_of_gt hb_pos])
          have habs_int : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ) * (n : ℝ)| := by
            rcases lt_trichotomy a (b * n) with hlt | heq | hgt
            · have : (a : ℝ) + 1 ≤ (b : ℝ) * (n : ℝ) := by exact_mod_cast hlt
              rw [abs_of_neg (by linarith)]; linarith
            · exact absurd heq hne_nat
            · have : (b : ℝ) * (n : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
              rw [abs_of_pos (by linarith)]; linarith
          have hdiff_ge : 1 / (b : ℝ) ≤ |x - (n : ℝ)| := by
            have hrw : x - (n : ℝ) = ((a : ℝ) - (b : ℝ) * (n : ℝ)) / (b : ℝ) := by
              rw [hx_def]; field_simp [ne_of_gt hb_pos]
            rw [hrw, abs_div, abs_of_pos hb_pos]
            exact div_le_div_of_nonneg_right habs_int (le_of_lt hb_pos)
          have hd := one_div_le_one_div_of_le (by positivity) hdiff_ge
          rwa [one_div_div, div_one] at hd
        have hsub_pair : S_mid ⊆ ({Kx, Kx + 1} : Finset ℕ) := by
          intro n hn
          rcases (Finset.mem_filter.mp hn).2 with rfl | rfl <;> simp
        calc
          ∑ n ∈ S_mid, (1 / |x - (n : ℝ)|)
            ≤ ∑ _n ∈ S_mid, (b : ℝ) := Finset.sum_le_sum hpt_b
          _ = (S_mid.card : ℝ) * (b : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (b : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hb_pos)
              have hc : S_mid.card ≤ ({Kx, Kx + 1} : Finset ℕ).card := Finset.card_le_card hsub_pair
              have hc2 : ({Kx, Kx + 1} : Finset ℕ).card ≤ 2 := Finset.card_insert_le _ _
              exact_mod_cast le_trans hc hc2
      have h_lt : ∑ n ∈ S_lt, (1 / |x - (n : ℝ)|) ≤ 4 * Real.log T := by
        have h_inj : ∀ n₁ ∈ S_lt, ∀ n₂ ∈ S_lt, Kx - n₁ = Kx - n₂ → n₁ = n₂ := by
          intro n₁ hn₁ n₂ hn₂ _
          have h1 := (Finset.mem_filter.mp hn₁).2
          have h2 := (Finset.mem_filter.mp hn₂).2
          omega
        have h_img_sub : S_lt.image (fun n => Kx - n) ⊆ Finset.Icc 1 Mx := by
          intro k hk
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
          have hlt_K : n < Kx := (Finset.mem_filter.mp hn).2
          have hKx_le : Kx ≤ Mx := by
            have h1 : (Kx : ℝ) ≤ x := Nat.floor_le (le_of_lt hx_pos)
            have h2 : 2 * x ≤ (Mx : ℝ) := Nat.le_ceil _
            exact_mod_cast (show (Kx : ℝ) ≤ (Mx : ℝ) by linarith)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hpt_lt : ∀ n ∈ S_lt, 1 / |x - (n : ℝ)| ≤ 1 / ((Kx - n : ℕ) : ℝ) := by
          intro n hn
          have hlt_K : n < Kx := (Finset.mem_filter.mp hn).2
          have hKx_le : (Kx : ℝ) ≤ x := Nat.floor_le (le_of_lt hx_pos)
          have hk_pos : (0 : ℝ) < ((Kx - n : ℕ) : ℝ) := by exact_mod_cast (show 0 < Kx - n by omega)
          have hge : ((Kx - n : ℕ) : ℝ) ≤ |x - (n : ℝ)| := by
            rw [Nat.cast_sub (le_of_lt hlt_K)]
            have : (n : ℝ) < (Kx : ℝ) := by exact_mod_cast hlt_K
            rw [abs_of_pos (by linarith)]
            linarith
          exact one_div_le_one_div_of_le hk_pos hge
        calc
          ∑ n ∈ S_lt, (1 / |x - (n : ℝ)|)
            ≤ ∑ n ∈ S_lt, (1 / ((Kx - n : ℕ) : ℝ)) := Finset.sum_le_sum hpt_lt
          _ = ∑ k ∈ S_lt.image (fun n => Kx - n), (1 / (k : ℝ)) :=
              (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) h_inj).symm
          _ ≤ ∑ k ∈ Finset.Icc 1 Mx, (1 / (k : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg h_img_sub fun _ _ _ => by positivity
          _ ≤ 1 + Real.log (Mx : ℝ) := sum_Icc_one_div_le_one_add_log (by omega)
          _ ≤ 4 * Real.log T := by linarith [hlogMx]
      have h_gt : ∑ n ∈ S_gt, (1 / |x - (n : ℝ)|) ≤ 4 * Real.log T := by
        have h_gt_K1 : ∀ n ∈ S_gt, Kx + 1 < n := by
          intro n hn
          obtain ⟨hnot_mid, hnot_lt⟩ := Finset.mem_filter.mp hn
          have hne := (Finset.mem_filter.mp hnot_mid).2
          omega
        have h_inj : ∀ n₁ ∈ S_gt, ∀ n₂ ∈ S_gt, n₁ - (Kx + 1) = n₂ - (Kx + 1) → n₁ = n₂ := by
          intro n₁ hn₁ n₂ hn₂ _
          have h1 := h_gt_K1 n₁ hn₁
          have h2 := h_gt_K1 n₂ hn₂
          omega
        have h_img_sub : S_gt.image (fun n => n - (Kx + 1)) ⊆ Finset.Icc 1 Mx := by
          intro k hk
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
          have hgt := h_gt_K1 n hn
          have hn_lt_2x : (n : ℝ) < 2 * x :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1 |> Finset.mem_filter.mp |>.2.2
          have hn_le_Mx : n ≤ Mx := by
            have : (n : ℝ) ≤ (Mx : ℝ) := le_trans (le_of_lt hn_lt_2x) (Nat.le_ceil _)
            exact_mod_cast this
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hpt_gt : ∀ n ∈ S_gt, 1 / |x - (n : ℝ)| ≤ 1 / ((n - (Kx + 1) : ℕ) : ℝ) := by
          intro n hn
          have hgt := h_gt_K1 n hn
          have hx_lt_K1 : x < ((Kx + 1 : ℕ) : ℝ) := by
            dsimp [Kx]; exact_mod_cast Nat.lt_floor_add_one x
          have hk_pos : (0 : ℝ) < ((n - (Kx + 1) : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < n - (Kx + 1) by omega)
          have hge : ((n - (Kx + 1) : ℕ) : ℝ) ≤ |x - (n : ℝ)| := by
            rw [Nat.cast_sub (le_of_lt hgt), abs_sub_comm]
            have : ((Kx + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]
            linarith
          exact one_div_le_one_div_of_le hk_pos hge
        calc
          ∑ n ∈ S_gt, (1 / |x - (n : ℝ)|)
            ≤ ∑ n ∈ S_gt, (1 / ((n - (Kx + 1) : ℕ) : ℝ)) := Finset.sum_le_sum hpt_gt
          _ = ∑ k ∈ S_gt.image (fun n => n - (Kx + 1)), (1 / (k : ℝ)) :=
              (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) h_inj).symm
          _ ≤ ∑ k ∈ Finset.Icc 1 Mx, (1 / (k : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg h_img_sub fun _ _ _ => by positivity
          _ ≤ 1 + Real.log (Mx : ℝ) := sum_Icc_one_div_le_one_add_log (by omega)
          _ ≤ 4 * Real.log T := by linarith [hlogMx]
      have h_inv_tot : ∑ n ∈ S_near, (1 / |x - (n : ℝ)|) ≤ 2 * (b : ℝ) + 8 * Real.log T := by
        rw [← Finset.sum_filter_add_sum_filter_not S_near (fun n => n = Kx ∨ n = Kx + 1),
          ← Finset.sum_filter_add_sum_filter_not (S_near.filter (fun n => ¬(n = Kx ∨ n = Kx + 1)))
            (fun n => n < Kx)]
        linarith [h_mid, h_lt, h_gt]
      have hb_sqrtx : (b : ℝ) * Real.sqrt x = Real.sqrt ((a : ℝ) * (b : ℝ)) := by
        rw [hx_def, Real.sqrt_div (le_of_lt ha_pos), mul_div_assoc', Real.sqrt_mul (le_of_lt ha_pos)]
        have hsb_ne : Real.sqrt (b : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb_pos)
        have hb_sq : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hb_pos)
        rw [div_eq_iff hsb_ne]
        linear_combination -Real.sqrt (a : ℝ) * hb_sq
      calc
        ∑ n ∈ S_near,
            ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) *
              (x ^ (σ₁ - 1 / 2)) * (1 / |Real.log (x / (n : ℝ))|)
          ≤ ∑ n ∈ S_near, (96 * Real.sqrt x * Real.log T) * (1 / |x - (n : ℝ)|) :=
            Finset.sum_le_sum h_near_pt
        _ = (96 * Real.sqrt x * Real.log T) * ∑ n ∈ S_near, (1 / |x - (n : ℝ)|) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (96 * Real.sqrt x * Real.log T) * (2 * (b : ℝ) + 8 * Real.log T) :=
            mul_le_mul_of_nonneg_left h_inv_tot (by positivity)
        _ = 192 * ((b : ℝ) * Real.sqrt x) * Real.log T +
              768 * Real.sqrt x * (Real.log T) ^ (2 : ℕ) := by ring
        _ ≤ 192 * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) +
              768 * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
            rw [hb_sqrtx]
            have hL2 : Real.log T ≤ (Real.log T) ^ (2 : ℕ) := by clear * - hlogT_ge; nlinarith
            refine add_le_add
              (mul_le_mul_of_nonneg_left hL2 (by positivity))
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsqrtx_le (by norm_num)) (by positivity))
        _ = 960 * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by ring
    rw [norm_mul]
    calc
      ‖e_shift / (2 * (Real.pi : ℂ) * (Real.sqrt x : ℂ))‖ *
          ‖∑ n ∈ S_all, ∫ y : ℝ in T₁..T₂, term_r n y‖
        ≤ (1 / (4 * Real.sqrt x)) * ∑ n ∈ S_all, ‖∫ y : ℝ in T₁..T₂, term_r n y‖ :=
          mul_le_mul hpre_norm (norm_sum_le _ _) (norm_nonneg _) (by positivity)
      _ = ∑ n ∈ S_all, (1 / (4 * Real.sqrt x)) * ‖∫ y : ℝ in T₁..T₂, term_r n y‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ n ∈ S_all, ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) *
            (x ^ (σ₁ - 1 / 2)) * (1 / |Real.log (x / (n : ℝ))|) := Finset.sum_le_sum h_each_osc
      _ = (∑ n ∈ S_near, ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) *
            (x ^ (σ₁ - 1 / 2)) * (1 / |Real.log (x / (n : ℝ))|)) +
          (∑ n ∈ S_far, ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) *
            (x ^ (σ₁ - 1 / 2)) * (1 / |Real.log (x / (n : ℝ))|)) :=
          (Finset.sum_filter_add_sum_filter_not S_all isNear _).symm
      _ ≤ (1000 + 20 * maxLogDerivZeta₁OnOneTwo) * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
          have hM_nn := maxLogDerivZeta₁OnOneTwo_spec.1
          have hprod_nn : 0 ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by positivity
          have hc : 960 + (16 + 16 * maxLogDerivZeta₁OnOneTwo) ≤ 1000 + 20 * maxLogDerivZeta₁OnOneTwo := by
            clear * - hM_nn; linarith
          calc
            (∑ n ∈ S_near, ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) *
                  (x ^ (σ₁ - 1 / 2)) * (1 / |Real.log (x / (n : ℝ))|)) +
                (∑ n ∈ S_far, ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ₁)) *
                  (x ^ (σ₁ - 1 / 2)) * (1 / |Real.log (x / (n : ℝ))|))
              ≤ 960 * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) +
                  (16 + 16 * maxLogDerivZeta₁OnOneTwo) * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) :=
                add_le_add h_near_sum h_far_sum
            _ = (960 + (16 + 16 * maxLogDerivZeta₁OnOneTwo)) *
                  (Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ)) := by ring
            _ ≤ (1000 + 20 * maxLogDerivZeta₁OnOneTwo) *
                  (Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ)) :=
                mul_le_mul_of_nonneg_right hc hprod_nn
            _ = (1000 + 20 * maxLogDerivZeta₁OnOneTwo) * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by ring
  have hpart_bound : ∀ N : ℕ, a + 1 ≤ N →
      ((-(e_shift / (2 * (Real.pi : ℂ) * (Real.sqrt x : ℂ))) *
        (∫ y : ℝ in T₁..T₂, ∑ n ∈ Finset.range N, term_r n y)).re) ≤
      -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt x) * Real.cos θ_shift +
        (1000 + 20 * maxLogDerivZeta₁OnOneTwo) *
          Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
    intro N hN
    have hcont_term : ∀ n ∈ Finset.range N, Continuous (term_r n) := by
      intro n _
      by_cases hn2 : 2 ≤ n
      · rw [funext (hterm_explicit n hn2)]
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
      · have hlt2 : n < 2 := not_le.mp hn2
        interval_cases n
        · have h0 : term_r 0 = fun _ : ℝ => (0 : ℂ) := by
            ext y; dsimp only [term_r]; simp [LSeries.term]
          rw [h0]; exact continuous_const
        · have h1 : term_r 1 = fun _ : ℝ => (0 : ℂ) := by
            ext y; dsimp only [term_r]; simp [LSeries.term]
          rw [h1]; exact continuous_const
    rw [integral_sum_finset_gl (Finset.range N) hcont_term]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n : ℕ => (n : ℝ) = x),
      mul_add, Complex.add_re]
    have hres_re : (-(e_shift / (2 * (Real.pi : ℂ) * (Real.sqrt x : ℂ))) *
        ∑ n ∈ (Finset.range N).filter (fun n : ℕ => (n : ℝ) = x),
          ∫ y : ℝ in T₁..T₂, term_r n y).re ≤
        -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt x) * Real.cos θ_shift := by
      by_cases hex : ∃ n₀ : ℕ, (n₀ : ℝ) = x
      · let n₀ := Classical.choose hex
        have hn₀_eq : (n₀ : ℝ) = x := Classical.choose_spec hex
        have hΛ_eq : Λ_ab = ArithmeticFunction.vonMangoldt n₀ := by
          dsimp only [Λ_ab]; split_ifs; rfl
        have hn₀_ge2 : 2 ≤ n₀ := by
          have : (1 : ℝ) < (n₀ : ℝ) := by linarith
          exact_mod_cast (show 1 < n₀ by exact_mod_cast this)
        have hn₀_lt_N : n₀ < N := by
          have hxa : x ≤ (a : ℝ) := by rw [hx_def]; exact div_le_self (le_of_lt ha_pos) hb_ge1
          have : (n₀ : ℝ) ≤ (a : ℝ) := by linarith
          have hn₀_le_a : n₀ ≤ a := by exact_mod_cast this
          omega
        have hset_sing : (Finset.range N).filter (fun n : ℕ => (n : ℝ) = x) = {n₀} := by
          ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hnx⟩; exact Nat.cast_injective (R := ℝ) (hnx.trans hn₀_eq.symm)
          · rintro rfl; exact ⟨hn₀_lt_N, hn₀_eq⟩
        have hterm_n₀ : ∀ y : ℝ, term_r n₀ y = (Λ_ab : ℂ) := by
          intro y
          rw [hterm_explicit n₀ hn₀_ge2 y, hn₀_eq, div_self (ne_of_gt hx_pos), Real.log_one,
            zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← hΛ_eq,
            div_mul_cancel₀ _ (by positivity)]
        rw [hset_sing, Finset.sum_singleton]
        simp_rw [hterm_n₀]
        rw [intervalIntegral.integral_const, Complex.real_smul]
        have hre_val : (-(e_shift / (2 * (Real.pi : ℂ) * (Real.sqrt x : ℂ))) *
            (((T₂ - T₁ : ℝ) : ℂ) * (Λ_ab : ℂ))).re =
            -((T₂ - T₁) / (2 * Real.pi)) * (Λ_ab / Real.sqrt x) * Real.cos θ_shift := by
          have hrw : -(e_shift / (2 * (Real.pi : ℂ) * (Real.sqrt x : ℂ))) *
              (((T₂ - T₁ : ℝ) : ℂ) * (Λ_ab : ℂ)) =
              (((-((T₂ - T₁) / (2 * Real.pi)) * (Λ_ab / Real.sqrt x) : ℝ) : ℂ)) * e_shift := by
            push_cast; ring
          have he_re : e_shift.re = Real.cos θ_shift := by
            dsimp [e_shift]; rw [mul_comm Complex.I]; exact Complex.exp_ofReal_mul_I_re θ_shift
          rw [hrw, Complex.re_ofReal_mul, he_re]
        rw [hre_val]
        have hΛ_nn : 0 ≤ Λ_ab := by rw [hΛ_eq]; exact ArithmeticFunction.vonMangoldt_nonneg
        have hlen_div : T / (2 * Real.pi) ≤ (T₂ - T₁) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hT_len (by positivity)
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlen_div (div_nonneg hΛ_nn (le_of_lt hsqrtx_pos))) hcos_nn
        linarith
      · have hemp : (Finset.range N).filter (fun n : ℕ => (n : ℝ) = x) = ∅ := by
          ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          exact fun ⟨_, hnx⟩ => hex ⟨n, hnx⟩
        have hΛ0 : Λ_ab = 0 := by
          dsimp only [Λ_ab]; split_ifs; rfl
        rw [hemp, Finset.sum_empty, mul_zero, Complex.zero_re, hΛ0, zero_div, mul_zero, zero_mul]
    have hnonres_re : (-(e_shift / (2 * (Real.pi : ℂ) * (Real.sqrt x : ℂ))) *
        ∑ n ∈ (Finset.range N).filter (fun n : ℕ => (n : ℝ) ≠ x),
          ∫ y : ℝ in T₁..T₂, term_r n y).re ≤
        (1000 + 20 * maxLogDerivZeta₁OnOneTwo) *
          Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
      refine le_trans (Complex.re_le_norm _) ?_
      rw [neg_mul, norm_neg]
      exact hnonres_bound N
    linarith
  have htend_lhs : Filter.Tendsto (fun N : ℕ =>
      ((-(e_shift / (2 * (Real.pi : ℂ) * (Real.sqrt x : ℂ))) *
        (∫ y : ℝ in T₁..T₂, ∑ n ∈ Finset.range N, term_r n y)).re))
      Filter.atTop
      (nhds ((-(e_shift / (2 * (Real.pi : ℂ) * (Real.sqrt x : ℂ))) *
        (∫ y : ℝ in T₁..T₂, -(logDeriv riemannZeta ((σ₁ : ℂ) + (y : ℂ) * Complex.I) *
          g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)))).re)) := by
    have htend_int_r := right_edge_tendsto_int h₁₂ hσ₁_gt1 hsum_σ₁ term_r
      (by ext y; dsimp only [term_r]; simp [LSeries.term])
      (by ext y; dsimp only [term_r]; simp [LSeries.term])
      hterm_explicit hterm_norm hpt_tsum
    exact Complex.continuous_re.continuousAt.tendsto.comp (htend_int_r.const_mul _)
  exact le_of_tendsto htend_lhs (Filter.eventually_atTop.mpr ⟨a + 1, hpart_bound⟩)

/-- Oscillatory Dirichlet-series bound on `3/2 - y * I` for `left_edge_bound`. -/
private lemma left_edge_L1_bound {T₁ T₂ x : ℝ} (h₁₂ : T₁ ≤ T₂) (hx_gt1 : 1 < x) :
    ‖∫ y : ℝ in T₁..T₂,
        (-logDeriv riemannZeta ((3 / 2 : ℂ) - (y : ℂ) * Complex.I) *
          Complex.exp (Complex.I * (((y * Real.log x : ℝ) : ℂ))))‖ ≤
      4 * ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖ := by
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  let e_osc : ℝ → ℂ := fun y => Complex.exp (Complex.I * (((y * Real.log x : ℝ) : ℂ)))
  let f_L1 : ℝ → ℂ := fun y => -logDeriv riemannZeta ((3 / 2 : ℂ) - (y : ℂ) * Complex.I) * e_osc y
  let M_32 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖
  have hc_e : Continuous e_osc :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  have hc_L1 : ContinuousOn f_L1 (Set.Icc T₁ T₂) := by
    refine ContinuousOn.mul (ContinuousOn.neg fun y _ => ?_) hc_e.continuousOn
    let seg : ℝ → ℂ := fun v => (3 / 2 : ℂ) - (v : ℂ) * Complex.I
    have hs1 : seg y ≠ 1 := by intro h; have := congrArg Complex.re h; simp [seg] at this; norm_num at this
    have hnz := riemannZeta_ne_zero_of_one_le_re (s := seg y) (by simp [seg]; norm_num)
    have han := analyticOn_riemannZeta (seg y) hs1
    have hseg : Continuous seg := continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
    have h1 := han.deriv.continuousAt.comp hseg.continuousAt (x := y)
    have h2 := (han.continuousAt.comp hseg.continuousAt (x := y)).inv₀ hnz
    have hc_at : ContinuousAt (fun v : ℝ => logDeriv riemannZeta (seg v)) y := by
      simpa only [logDeriv_apply, div_eq_mul_inv, Pi.mul_def, Pi.inv_def, Function.comp_def] using h1.mul h2
    exact hc_at.continuousWithinAt
  have hi1 : IntervalIntegrable f_L1 volume T₁ T₂ := hc_L1.intervalIntegrable_of_Icc h₁₂
  let term_l : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      ((3 / 2 : ℂ) - (y : ℂ) * Complex.I) n * e_osc y
  have hsum_32 : Summable (fun n : ℕ => ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (3 / 2 : ℂ)) (by simp; norm_num)).norm
  have hterm_l_norm : ∀ (n : ℕ) (y : ℝ),
      ‖term_l n y‖ = ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖ := by
    intro n y
    dsimp [term_l]
    have he1 : ‖e_osc y‖ = 1 := by
      dsimp [e_osc]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, he1, mul_one]
    by_cases hn0 : n = 0
    · subst hn0; simp [LSeries.term]
    · simp only [LSeries.term, hn0, ↓reduceIte, norm_div]
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
      simp
  have hterm_l_exp : ∀ (n : ℕ), 2 ≤ n → ∀ y : ℝ,
      term_l n y = ((((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((((Real.log (n : ℝ) + Real.log x) * y : ℝ) : ℂ))) := by
    intro n hn2 y
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_c_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    dsimp [term_l, e_osc]
    simp only [LSeries.term, hn0, ↓reduceIte]
    rw [Complex.cpow_def_of_ne_zero hn_c_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (le_of_lt hn_pos), div_eq_mul_inv, ← Complex.exp_neg,
      mul_assoc, ← Complex.exp_add]
    have hexp_split : -((Real.log (n : ℝ) : ℂ) * ((3 / 2 : ℂ) - (y : ℂ) * Complex.I)) +
        Complex.I * (((y * Real.log x : ℝ) : ℂ)) =
        (((-(3 / 2 : ℝ) * Real.log (n : ℝ) : ℝ) : ℂ)) +
          Complex.I * ((((Real.log (n : ℝ) + Real.log x) * y : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hexp_split, Complex.exp_add, ← Complex.ofReal_exp]
    have hr : Real.exp (-(3 / 2 : ℝ) * Real.log (n : ℝ)) = 1 / ((n : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg (le_of_lt hn_pos), Real.rpow_def_of_pos hn_pos]; congr 1; ring
    rw [hr]; push_cast; ring
  have hpart_L1 : ∀ N : ℕ, ‖∫ y : ℝ in T₁..T₂, ∑ n ∈ Finset.range N, term_l n y‖ ≤ 4 * M_32 := by
    intro N
    have hcont_t : ∀ n ∈ Finset.range N, Continuous (term_l n) := by
      intro n _
      by_cases hn2 : 2 ≤ n
      · rw [funext (hterm_l_exp n hn2)]
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
      · have hlt2 : n < 2 := not_le.mp hn2
        interval_cases n
        · have h0 : term_l 0 = fun _ : ℝ => (0 : ℂ) := by
            ext y; dsimp only [term_l]; simp [LSeries.term]
          rw [h0]; exact continuous_const
        · have h1 : term_l 1 = fun _ : ℝ => (0 : ℂ) := by
            ext y; dsimp only [term_l]; simp [LSeries.term]
          rw [h1]; exact continuous_const
    rw [integral_sum_finset_gl (Finset.range N) hcont_t]
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := div_one_add_le_log_one_add (u := 1) zero_le_one
      norm_num at h; exact h
    have heach_n : ∀ n ∈ Finset.range N,
        ‖∫ y : ℝ in T₁..T₂, term_l n y‖ ≤
          4 * ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖ := by
      intro n _
      by_cases hn2 : 2 ≤ n
      · have hn0 : n ≠ 0 := by omega
        have hln_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) + Real.log x := by
          have hl : Real.log 2 ≤ Real.log (n : ℝ) :=
            Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
          linarith
        have hω_ne : Real.log (n : ℝ) + Real.log x ≠ 0 := by linarith
        simp_rw [hterm_l_exp n hn2, intervalIntegral.integral_const_mul]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
        have hosc := norm_integral_exp_I_mul_le (T₁ := T₁) (T₂ := T₂) hω_ne
        have hosc4 : 2 / |Real.log (n : ℝ) + Real.log x| ≤ 4 := by
          rw [abs_of_pos (by linarith)]
          have hd := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hln_ge
          norm_num at hd; exact hd
        have hnorm_eq : ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖ =
            (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) := by
          simp only [LSeries.term, hn0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
          simp
        rw [hnorm_eq]
        have hvm_nn : (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) :=
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        nlinarith [le_trans hosc hosc4, hvm_nn]
      · have hlt2 : n < 2 := not_le.mp hn2
        interval_cases n <;> simp [term_l, LSeries.term]
    calc
      ‖∑ n ∈ Finset.range N, ∫ y : ℝ in T₁..T₂, term_l n y‖
        ≤ ∑ n ∈ Finset.range N, ‖∫ y : ℝ in T₁..T₂, term_l n y‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, 4 * ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖ :=
          Finset.sum_le_sum heach_n
      _ = 4 * ∑ n ∈ Finset.range N, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * M_32 :=
          mul_le_mul_of_nonneg_left (hsum_32.sum_le_tsum _ fun _ _ => norm_nonneg _) (by norm_num)
  have hpt_L1 : ∀ y : ℝ, f_L1 y = ∑' n : ℕ, term_l n y := by
    intro y
    dsimp [f_L1, term_l]
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (s := (3 / 2 : ℂ) - (y : ℂ) * Complex.I) (by simp; norm_num)
    have hld : -logDeriv riemannZeta ((3 / 2 : ℂ) - (y : ℂ) * Complex.I) =
        LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ) - (y : ℂ) * Complex.I) := by
      rw [logDeriv_apply, hL]; ring
    rw [hld]; unfold LSeries; rw [← tsum_mul_right]
  have htend_L1 : Filter.Tendsto (fun N : ℕ => ‖∫ y : ℝ in T₁..T₂, ∑ n ∈ Finset.range N, term_l n y‖)
      Filter.atTop (nhds ‖∫ y : ℝ in T₁..T₂, f_L1 y‖) := by
    refine Filter.Tendsto.norm ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht0_L1 : Filter.Tendsto
        (fun N : ℕ =>
          ((∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖) -
            ∑ n ∈ Finset.range N, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖) *
            (T₂ - T₁))
        Filter.atTop (nhds 0) := by
      have hc : Filter.Tendsto
          (fun _ : ℕ => ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖)
          Filter.atTop
          (nhds (∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖)) :=
        tendsto_const_nhds
      simpa using (hc.sub hsum_32.hasSum.tendsto_sum_nat).mul_const (T₂ - T₁)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) ht0_L1
    have hc_p : Continuous (fun y : ℝ => ∑ n ∈ Finset.range N, term_l n y) := by
      refine continuous_sum_finset_gl (Finset.range N) fun n _ => ?_
      by_cases hn2 : 2 ≤ n
      · rw [funext (hterm_l_exp n hn2)]
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
      · have hlt2 : n < 2 := not_le.mp hn2
        interval_cases n
        · have h0 : term_l 0 = fun _ : ℝ => (0 : ℂ) := by
            ext y; dsimp only [term_l]; simp [LSeries.term]
          rw [h0]; exact continuous_const
        · have h1 : term_l 1 = fun _ : ℝ => (0 : ℂ) := by
            ext y; dsimp only [term_l]; simp [LSeries.term]
          rw [h1]; exact continuous_const
    rw [← intervalIntegral.integral_sub (hc_p.intervalIntegrable T₁ T₂) hi1]
    have hpt : ∀ y ∈ Set.uIoc T₁ T₂,
        ‖(∑ n ∈ Finset.range N, term_l n y) - f_L1 y‖ ≤
          (∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖) -
            ∑ n ∈ Finset.range N, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖ := by
      intro y _
      rw [hpt_L1 y, norm_sub_rev]
      have hs_y : Summable (fun n : ℕ => term_l n y) :=
        Summable.of_norm (hsum_32.congr fun n => (hterm_l_norm n y).symm)
      have hdiff : (∑' n : ℕ, term_l n y) - ∑ n ∈ Finset.range N, term_l n y =
          ∑' j : ℕ, term_l (j + N) y := by
        linear_combination -(hs_y.sum_add_tsum_nat_add N)
      have hmaj_tail : (∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖) -
          ∑ n ∈ Finset.range N, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖ =
          ∑' j : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) (j + N)‖ := by
        linarith [hsum_32.sum_add_tsum_nat_add N]
      rw [hdiff, hmaj_tail]
      have hs_shift : Summable (fun j : ℕ => ‖term_l (j + N) y‖) :=
        (summable_nat_add_iff N).mpr hs_y.norm
      have hm_shift : Summable (fun j : ℕ => ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) (j + N)‖) :=
        (summable_nat_add_iff N).mpr hsum_32
      exact le_trans (norm_tsum_le_tsum_norm hs_shift)
        (hs_shift.tsum_le_tsum (fun j => le_of_eq (hterm_l_norm (j + N) y)) hm_shift)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (sub_nonneg.mpr h₁₂)] at hb
    exact hb
  exact le_of_tendsto htend_L1 (Filter.Eventually.of_forall hpart_L1)

/-- Left vertical edge (`-1/2 + y * I`) bound via `logDeriv_riemannZeta_one_sub` + finite Gauss IBP. -/
private lemma left_edge_bound
    {T T₁ T₂ x θ_shift : ℝ} {a b : ℕ}
    (hb : 0 < b) (hba : b < a) (hx_def : x = (a : ℝ) / (b : ℝ))
    (hT : Real.exp 2000 ≤ T)
    (hT₁_lo : T - 1 ≤ T₁) (hT₁_hi : T₁ ≤ T)
    (hT₂_lo : 2 * T ≤ T₂) (hT₂_hi : T₂ ≤ 2 * T + 1) :
    let g : ℂ → ℂ := fun s => Complex.exp (s * (Real.log x : ℂ))
    let e_shift : ℂ := Complex.exp (Complex.I * (θ_shift : ℂ))
    let scale : ℂ := e_shift / (2 * (Real.pi : ℂ) * Complex.I * (Real.sqrt x : ℂ))
    let M_32 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖
    ‖scale * (Complex.I * ∫ y : ℝ in T₁..T₂,
        logDeriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * Complex.I) *
          g ((-1 / 2 : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      (100 + M_32) * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
  intro g e_shift scale M_32
  have he2000 : (2000 : ℝ) < Real.exp 2000 := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hT_pos : 0 < T := by linarith
  have hlogT_ge : 2000 ≤ Real.log T := by
    have hl := Real.log_le_log (Real.exp_pos 2000) hT
    rwa [Real.log_exp] at hl
  obtain ⟨hx_gt1_0, _, _, hinv_sqrtx_logx_0⟩ := inv_sqrt_mul_log_le_sqrt_mul hb hba
  have hx_gt1 : 1 < x := by simpa [hx_def] using hx_gt1_0
  have hinv_sqrtx_logx : 1 / (Real.sqrt x * Real.log x) ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    simpa [hx_def] using hinv_sqrtx_logx_0
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hsqrtx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hab_ge1 : (1 : ℝ) ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    rw [← Real.sqrt_one]
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 2 ≤ a by omega)
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h₁₂ : T₁ ≤ T₂ := by linarith
  have hT₁_ge20 : 20 ≤ T₁ := by linarith
  let e_osc : ℝ → ℂ := fun y => Complex.exp (Complex.I * (((y * Real.log x : ℝ) : ℂ)))
  let s_l : ℝ → ℂ := fun y => (-1 / 2 : ℂ) + (y : ℂ) * Complex.I
  have hg_left : ∀ y : ℝ, g (s_l y) = (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * e_osc y := by
    intro y
    dsimp [g, s_l, e_osc]
    have hexp : ((-1 / 2 : ℂ) + (y : ℂ) * Complex.I) * (Real.log x : ℂ) =
        (((-(1 / 2 : ℝ) * Real.log x : ℝ) : ℂ)) + Complex.I * (((y * Real.log x : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, ← Complex.ofReal_exp]
    have hinv_sq : Real.exp (-(1 / 2 : ℝ) * Real.log x) = (Real.sqrt x)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hx_pos), Real.rpow_def_of_pos hx_pos]
      congr 1; ring
    rw [hinv_sq]
  have hscale_factor : ‖scale * (Complex.I * ∫ y : ℝ in T₁..T₂, logDeriv riemannZeta (s_l y) * g (s_l y))‖ ≤
      (1 / (4 * x)) * ‖∫ y : ℝ in T₁..T₂, logDeriv riemannZeta (s_l y) * e_osc y‖ := by
    have hpull : (∫ y : ℝ in T₁..T₂, logDeriv riemannZeta (s_l y) * g (s_l y)) =
        (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * ∫ y : ℝ in T₁..T₂, logDeriv riemannZeta (s_l y) * e_osc y := by
      have hfn : (fun y : ℝ => logDeriv riemannZeta (s_l y) * g (s_l y)) =
          fun y : ℝ => (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * (logDeriv riemannZeta (s_l y) * e_osc y) := by
        ext y; rw [hg_left y]; ring
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [hpull, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrtx_pos)]
    have he_norm : ‖e_shift‖ = 1 := by
      dsimp [e_shift]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ_shift
    have hsc : ‖scale‖ ≤ 1 / (4 * Real.sqrt x) := by
      dsimp [scale]
      rw [norm_div, he_norm, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hsqrtx_pos]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi] : (4 : ℝ) ≤ 2 * Real.pi)
          (le_of_lt hsqrtx_pos))
    have hprod_x : (1 / (4 * Real.sqrt x)) * (Real.sqrt x)⁻¹ = 1 / (4 * x) := by
      have hsx2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx_pos)
      field_simp [ne_of_gt hsqrtx_pos, ne_of_gt hx_pos]
      linarith [hsx2]
    calc
      ‖scale‖ * ((Real.sqrt x)⁻¹ * ‖∫ y : ℝ in T₁..T₂, logDeriv riemannZeta (s_l y) * e_osc y‖)
        = (‖scale‖ * (Real.sqrt x)⁻¹) * ‖∫ y : ℝ in T₁..T₂, logDeriv riemannZeta (s_l y) * e_osc y‖ := by ring
      _ ≤ ((1 / (4 * Real.sqrt x)) * (Real.sqrt x)⁻¹) *
            ‖∫ y : ℝ in T₁..T₂, logDeriv riemannZeta (s_l y) * e_osc y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc (by positivity)) (norm_nonneg _)
      _ = (1 / (4 * x)) * ‖∫ y : ℝ in T₁..T₂, logDeriv riemannZeta (s_l y) * e_osc y‖ := by rw [hprod_x]
  -- Expand `logDeriv riemannZeta (s_l y)` via `logDeriv_riemannZeta_one_sub` + `digamma_apply_add_one`!
  let f_L1 : ℝ → ℂ := fun y => -logDeriv riemannZeta ((3 / 2 : ℂ) - (y : ℂ) * Complex.I) * e_osc y
  let c_L2 : ℂ := Complex.log (2 * (Real.pi : ℂ)) + ((Real.pi : ℂ) / 2) * Complex.I
  let f_L2 : ℝ → ℂ := fun y => c_L2 * e_osc y
  let f_L3 : ℝ → ℂ := fun y => ((Real.pi : ℂ) / 2) * (Complex.tan ((Real.pi : ℂ) * s_l y / 2) - Complex.I) * e_osc y
  let f_L4 : ℝ → ℂ := fun y => -Complex.digamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * e_osc y
  let f_L5 : ℝ → ℂ := fun y => (s_l y)⁻¹ * e_osc y
  have h_pt_left : ∀ y ∈ Set.uIcc T₁ T₂,
      logDeriv riemannZeta (s_l y) * e_osc y =
        f_L1 y + f_L2 y + f_L3 y + f_L4 y + f_L5 y := by
    intro y hy
    rw [Set.uIcc_of_le h₁₂] at hy
    have hy_pos : 0 < y := by linarith [hy.1]
    have hs_not_int : ∀ m : ℤ, s_l y ≠ (m : ℂ) := by
      intro m hm
      have : (s_l y).im = (m : ℂ).im := congrArg Complex.im hm
      simp [s_l] at this; linarith
    have hs_nz : riemannZeta (s_l y) ≠ 0 := by
      intro h0
      have hs1 : s_l y ≠ 1 := by simpa using hs_not_int 1
      have htriv : ¬∃ n : ℕ, s_l y = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩
        have : (s_l y).im = (-2 * ((n : ℂ) + 1)).im := congrArg Complex.im hn
        simp [s_l] at this; linarith
      have hre := (nontrivialZero_re_mem_Ioo ⟨h0, htriv, hs1⟩).1
      simp [s_l] at hre; linarith
    have hfe := logDeriv_riemannZeta_one_sub hs_not_int hs_nz
    have h1_sub : 1 - s_l y = (3 / 2 : ℂ) - (y : ℂ) * Complex.I := by dsimp [s_l]; ring
    have hdig_shift : Complex.digamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) =
        Complex.digamma (s_l y) + (s_l y)⁻¹ := by
      have hadd1 : s_l y + 1 = (1 / 2 : ℂ) + (y : ℂ) * Complex.I := by dsimp [s_l]; ring
      rw [← hadd1]
      exact Complex.digamma_apply_add_one (s_l y) fun m hm => hs_not_int (-(m : ℤ)) (by simpa using hm)
    have hdig_eq : -Complex.digamma (s_l y) =
        -Complex.digamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) + (s_l y)⁻¹ := by
      linear_combination hdig_shift
    rw [hfe, h1_sub]
    dsimp [f_L1, f_L2, c_L2, f_L3, f_L4, f_L5]
    linear_combination e_osc y * hdig_eq
  -- Continuity of all 5 pieces on `Set.Icc T₁ T₂`!
  have hc_e : Continuous e_osc :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  have hc_L1 : ContinuousOn f_L1 (Set.Icc T₁ T₂) := by
    refine ContinuousOn.mul (ContinuousOn.neg fun y _ => ?_) hc_e.continuousOn
    let seg : ℝ → ℂ := fun v => (3 / 2 : ℂ) - (v : ℂ) * Complex.I
    have hs1 : seg y ≠ 1 := by intro h; have := congrArg Complex.re h; simp [seg] at this; norm_num at this
    have hnz := riemannZeta_ne_zero_of_one_le_re (s := seg y) (by simp [seg]; norm_num)
    have han := analyticOn_riemannZeta (seg y) hs1
    have hseg : Continuous seg := continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
    have h1 := han.deriv.continuousAt.comp hseg.continuousAt (x := y)
    have h2 := (han.continuousAt.comp hseg.continuousAt (x := y)).inv₀ hnz
    have hc_at : ContinuousAt (fun v : ℝ => logDeriv riemannZeta (seg v)) y := by
      simpa only [logDeriv_apply, div_eq_mul_inv, Pi.mul_def, Pi.inv_def, Function.comp_def] using h1.mul h2
    exact hc_at.continuousWithinAt
  have hc_L2 : ContinuousOn f_L2 (Set.Icc T₁ T₂) := (continuous_const.mul hc_e).continuousOn
  have hc_L4 : ContinuousOn f_L4 (Set.Icc T₁ T₂) := by
    refine ContinuousOn.mul (ContinuousOn.neg fun y _ => ?_) hc_e.continuousOn
    let z_of : ℝ → ℂ := fun v => (1 / 2 : ℂ) + (v : ℂ) * Complex.I
    have hopen : IsOpen {w : ℂ | (0 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hd_on : DifferentiableOn ℂ Complex.Gamma {w : ℂ | (0 : ℝ) < w.re} := fun w hw =>
      (Complex.differentiableAt_Gamma w fun m hm => by
        have : w.re = -(m : ℝ) := by rw [hm]; simp
        have hw_re : (0 : ℝ) < w.re := hw
        linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
    have han := (hd_on.analyticOnNhd hopen) (z_of y) (by simp [z_of])
    have hG_ne := Complex.Gamma_ne_zero_of_re_pos (s := z_of y) (by simp [z_of])
    have hz_c : Continuous z_of := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h1 := han.deriv.continuousAt.comp hz_c.continuousAt (x := y)
    have h2 := (han.continuousAt.comp hz_c.continuousAt (x := y)).inv₀ hG_ne
    have hc_at : ContinuousAt (fun v : ℝ => Complex.digamma (z_of v)) y := by
      simpa only [Complex.digamma_def, logDeriv_apply, div_eq_mul_inv, Pi.mul_def, Pi.inv_def, Function.comp_def] using h1.mul h2
    exact hc_at.continuousWithinAt
  have hc_L5 : ContinuousOn f_L5 (Set.Icc T₁ T₂) := by
    refine ContinuousOn.mul (fun y hy => ?_) hc_e.continuousOn
    have hs_c : Continuous s_l := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hne : s_l y ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp [s_l] at this; linarith [hy.1]
    have hc_at : ContinuousAt (fun v : ℝ => (s_l v)⁻¹) y := by
      simpa only [Pi.inv_def] using hs_c.continuousAt.inv₀ hne
    exact hc_at.continuousWithinAt
  have hc_tot : ContinuousOn (fun y : ℝ => logDeriv riemannZeta (s_l y) * e_osc y) (Set.Icc T₁ T₂) := by
    refine ContinuousOn.mul (fun y hy => ?_) hc_e.continuousOn
    have hs1 : s_l y ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp [s_l] at this; linarith [hy.1]
    have hnz : riemannZeta (s_l y) ≠ 0 := by
      intro h0
      have htriv : ¬∃ n : ℕ, s_l y = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩; have := congrArg Complex.im hn; simp [s_l] at this; linarith [hy.1]
      have hre := (nontrivialZero_re_mem_Ioo ⟨h0, htriv, hs1⟩).1
      simp [s_l] at hre; linarith
    have han := analyticOn_riemannZeta (s_l y) hs1
    have hs_c : Continuous s_l := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h1 := han.deriv.continuousAt.comp hs_c.continuousAt (x := y)
    have h2 := (han.continuousAt.comp hs_c.continuousAt (x := y)).inv₀ hnz
    have hc_at : ContinuousAt (fun v : ℝ => logDeriv riemannZeta (s_l v)) y := by
      simpa only [logDeriv_apply, div_eq_mul_inv, Pi.mul_def, Pi.inv_def, Function.comp_def] using h1.mul h2
    exact hc_at.continuousWithinAt
  have hc_L3 : ContinuousOn f_L3 (Set.Icc T₁ T₂) := by
    have heq_L3 : Set.EqOn (fun y : ℝ => logDeriv riemannZeta (s_l y) * e_osc y -
        (f_L1 y + f_L2 y + f_L4 y + f_L5 y)) f_L3 (Set.Icc T₁ T₂) := fun y hy => by
      have h := h_pt_left y (by rwa [Set.uIcc_of_le h₁₂])
      linear_combination h
    exact (hc_tot.sub (((hc_L1.add hc_L2).add hc_L4).add hc_L5)).congr heq_L3.symm
  have hi1 : IntervalIntegrable f_L1 volume T₁ T₂ := hc_L1.intervalIntegrable_of_Icc h₁₂
  have hi2 : IntervalIntegrable f_L2 volume T₁ T₂ := hc_L2.intervalIntegrable_of_Icc h₁₂
  have hi3 : IntervalIntegrable f_L3 volume T₁ T₂ := hc_L3.intervalIntegrable_of_Icc h₁₂
  have hi4 : IntervalIntegrable f_L4 volume T₁ T₂ := hc_L4.intervalIntegrable_of_Icc h₁₂
  have hi5 : IntervalIntegrable f_L5 volume T₁ T₂ := hc_L5.intervalIntegrable_of_Icc h₁₂
  have hint_split : (∫ y : ℝ in T₁..T₂, logDeriv riemannZeta (s_l y) * e_osc y) =
      (∫ y : ℝ in T₁..T₂, f_L1 y) + (∫ y : ℝ in T₁..T₂, f_L2 y) +
      (∫ y : ℝ in T₁..T₂, f_L3 y) + (∫ y : ℝ in T₁..T₂, f_L4 y) +
      (∫ y : ℝ in T₁..T₂, f_L5 y) := by
    rw [intervalIntegral.integral_congr h_pt_left,
      intervalIntegral.integral_add (((hi1.add hi2).add hi3).add hi4) hi5,
      intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2]
  -- Bound each of the 5 integrals!
  -- 1. `f_L1`: Dirichlet series at `3/2 - y I` via `left_edge_L1_bound`!
  have hb_L1 : ‖∫ y : ℝ in T₁..T₂, f_L1 y‖ ≤ 4 * M_32 :=
    left_edge_L1_bound h₁₂ hx_gt1
  -- 2. `f_L2`: constant `c_L2 * e_osc y`!
  have hb_L2 : ‖∫ y : ℝ in T₁..T₂, f_L2 y‖ ≤ 20 / Real.log x := by
    dsimp [f_L2]
    rw [intervalIntegral.integral_const_mul, norm_mul]
    have hc_norm : ‖c_L2‖ ≤ 10 := by
      dsimp [c_L2]
      have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [h2pi, ← Complex.ofReal_log (by positivity)]
      have hl_le : Real.log (2 * Real.pi) ≤ 8 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.pi), Real.pi_le_four]
      have h1 : ‖(Real.log (2 * Real.pi) : ℂ)‖ ≤ 8 := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
        exact hl_le
      have h2 : ‖((Real.pi : ℂ) / 2) * Complex.I‖ ≤ 2 := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          Complex.norm_ofNat, Complex.norm_I, mul_one]
        linarith [Real.pi_le_four]
      exact le_trans (norm_add_le _ _) (by linarith)
    have hosc : ‖∫ y : ℝ in T₁..T₂, e_osc y‖ ≤ 2 / Real.log x := by
      have hfn : e_osc = fun y : ℝ => Complex.exp (Complex.I * (((Real.log x * y : ℝ) : ℂ))) := by
        ext y; dsimp [e_osc]; ring_nf
      rw [hfn]
      have h := norm_integral_exp_I_mul_le (T₁ := T₁) (T₂ := T₂) (ne_of_gt hlogx_pos)
      rwa [abs_of_pos hlogx_pos] at h
    calc
      ‖c_L2‖ * ‖∫ y : ℝ in T₁..T₂, e_osc y‖
        ≤ 10 * (2 / Real.log x) := mul_le_mul hc_norm hosc (norm_nonneg _) (by norm_num)
      _ = 20 / Real.log x := by ring
  -- 3. `f_L3`: exponential tail `(π / 2) * (tan - I) * e_osc`!
  have hb_L3 : ‖∫ y : ℝ in T₁..T₂, f_L3 y‖ ≤ 16 := by
    have hpt : ∀ y ∈ Set.uIoc T₁ T₂, ‖f_L3 y‖ ≤ 8 * Real.exp (-2 * T₁) := by
      intro y hy
      rw [Set.uIoc_of_le h₁₂] at hy
      dsimp [f_L3]
      have he1 : ‖e_osc y‖ = 1 := by
        dsimp [e_osc]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, he1, mul_one, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_ofNat]
      have ht := norm_tan_left_edge_sub_I_le (y := y) (by linarith [hy.1])
      have hexp_le : Real.exp (-Real.pi * y) ≤ Real.exp (-2 * T₁) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.two_le_pi, hy.1])
      calc
        (Real.pi / 2) * ‖Complex.tan ((Real.pi : ℂ) * s_l y / 2) - Complex.I‖
          ≤ 2 * (4 * Real.exp (-2 * T₁)) :=
            mul_le_mul (by linarith [Real.pi_le_four])
              (le_trans ht (mul_le_mul_of_nonneg_left hexp_le (by norm_num)))
              (norm_nonneg _) zero_le_two
        _ = 8 * Real.exp (-2 * T₁) := by ring
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (sub_nonneg.mpr h₁₂)] at hb
    have h_small : (T₂ - T₁) * Real.exp (-2 * T₁) ≤ 2 := by
      have hneg2 : (-2 : ℝ) * T₁ = -(2 * T₁) := by ring
      rw [hneg2, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hlin := Real.add_one_le_exp (2 * T₁)
      clear * - hT₁_lo hT₁_hi hT₂_lo hT₂_hi hT₁_ge20 hlin
      linarith
    clear * - hb h_small
    nlinarith
  -- 4. `f_L4`: `-digamma (1/2 + y I) * e_osc y` via `norm_integral_digamma_half_osc_le`!
  have hb_L4 : ‖∫ y : ℝ in T₁..T₂, f_L4 y‖ ≤ (10 * Real.log T) / Real.log x := by
    have hneg_fn : f_L4 = fun y : ℝ => -(Complex.digamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) * e_osc y) := by
      ext y; dsimp [f_L4]; ring
    rw [hneg_fn, intervalIntegral.integral_neg, norm_neg]
    have hd := norm_integral_digamma_half_osc_le hT₁_ge20 h₁₂ (by linarith) hx_gt1
    have hlogT₂ : Real.log T₂ ≤ 2 * Real.log T := by
      have hl := Real.log_le_log (by linarith) (by linarith : T₂ ≤ 3 * T)
      rw [Real.log_mul (by norm_num) (ne_of_gt hT_pos)] at hl
      have hl3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    exact le_trans hd (div_le_div_of_nonneg_right (by linarith) (le_of_lt hlogx_pos))
  -- 5. `f_L5`: `(s_l y)⁻¹ * e_osc y` via 1-line integration by parts!
  have hb_L5 : ‖∫ y : ℝ in T₁..T₂, f_L5 y‖ ≤ 4 / Real.log x := by
    let E_osc : ℝ → ℂ := fun y => e_osc y / (Complex.I * (Real.log x : ℂ))
    have hI_ne : Complex.I * (Real.log x : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hlogx_pos))
    have hd_prod : ∀ y ∈ Set.uIcc T₁ T₂,
        HasDerivAt (fun u : ℝ => (s_l u)⁻¹ * E_osc u)
          ((-Complex.I / ((s_l y) ^ (2 : ℕ))) * E_osc y + f_L5 y) y := by
      intro y hy
      rw [Set.uIcc_of_le h₁₂] at hy
      have hne : s_l y ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp [s_l] at this; linarith [hy.1]
      have hd_s : HasDerivAt s_l Complex.I y := by
        dsimp [s_l]
        simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (-1 / 2 : ℂ)
      have hd_E : HasDerivAt E_osc (e_osc y) y := by
        have hr : HasDerivAt (fun u : ℝ => u * Real.log x) (Real.log x) y := by
          simpa using (hasDerivAt_id y).mul_const (Real.log x)
        exact ((hr.ofReal_comp.const_mul Complex.I).cexp.div_const _).congr_deriv
          (mul_div_cancel_right₀ _ hI_ne)
      simpa only [Pi.inv_def, Pi.mul_def, neg_div, f_L5] using (hd_s.inv hne).mul hd_E
    have hc_der : ContinuousOn (fun y : ℝ => (-Complex.I / ((s_l y) ^ (2 : ℕ))) * E_osc y)
        (Set.Icc T₁ T₂) := by
      refine ContinuousOn.mul (fun y hy => ?_) (hc_e.div_const _).continuousOn
      have hne : s_l y ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp [s_l] at this; linarith [hy.1]
      have hs_c : Continuous (fun u : ℝ => (s_l u) ^ (2 : ℕ)) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2
      have hc_inv : ContinuousAt (fun u : ℝ => ((s_l u) ^ (2 : ℕ))⁻¹) y := by
        simpa only [Pi.inv_def] using hs_c.continuousAt.inv₀ (pow_ne_zero 2 hne)
      simpa only [div_eq_mul_inv, Pi.mul_def] using (continuousAt_const.mul hc_inv).continuousWithinAt
    have hi_der : IntervalIntegrable
        (fun y : ℝ => (-Complex.I / ((s_l y) ^ (2 : ℕ))) * E_osc y) volume T₁ T₂ :=
      hc_der.intervalIntegrable_of_Icc h₁₂
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod (hi_der.add hi5)
    rw [intervalIntegral.integral_add hi_der hi5] at hftc
    have heq5 : (∫ y : ℝ in T₁..T₂, f_L5 y) =
        (s_l T₂)⁻¹ * E_osc T₂ - (s_l T₁)⁻¹ * E_osc T₁ -
          ∫ y : ℝ in T₁..T₂, (-Complex.I / ((s_l y) ^ (2 : ℕ))) * E_osc y := by
      rw [← hftc, add_sub_cancel_left]
    rw [heq5]
    have hE_norm : ∀ y : ℝ, ‖E_osc y‖ = 1 / Real.log x := fun y => by
      dsimp [E_osc, e_osc]
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hlogx_pos, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hsl_ge : ∀ y : ℝ, T₁ ≤ y → 1 ≤ ‖s_l y‖ ∧ T₁ ≤ ‖s_l y‖ := fun y hy => by
      have hy_pos : 0 < y := by clear * - hT₁_ge20 hy; linarith
      have him_eq : (s_l y).im = y := by simp [s_l]
      have him : y ≤ ‖s_l y‖ := by
        have h := Complex.abs_im_le_norm (s_l y)
        rwa [him_eq, abs_of_pos hy_pos] at h
      clear * - hT₁_ge20 hy him
      exact ⟨by linarith, by linarith⟩
    have hb_b2 : ‖(s_l T₂)⁻¹ * E_osc T₂‖ ≤ 1 / Real.log x := by
      rw [norm_mul, norm_inv, hE_norm T₂]
      exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (hsl_ge T₂ h₁₂).1)
    have hb_b1 : ‖(s_l T₁)⁻¹ * E_osc T₁‖ ≤ 1 / Real.log x := by
      rw [norm_mul, norm_inv, hE_norm T₁]
      exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (hsl_ge T₁ le_rfl).1)
    have hb_int5 : ‖∫ y : ℝ in T₁..T₂, (-Complex.I / ((s_l y) ^ (2 : ℕ))) * E_osc y‖ ≤ 2 / Real.log x := by
      have hpt : ∀ y ∈ Set.uIoc T₁ T₂,
          ‖(-Complex.I / ((s_l y) ^ (2 : ℕ))) * E_osc y‖ ≤ (1 / (T₁ ^ (2 : ℕ))) * (1 / Real.log x) := by
        intro y hy
        rw [Set.uIoc_of_le h₁₂] at hy
        rw [norm_mul, norm_div, norm_neg, Complex.norm_I, norm_pow, hE_norm y]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by linarith) (hsl_ge y (le_of_lt hy.1)).2 2)
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [abs_of_nonneg (sub_nonneg.mpr h₁₂)] at hb
      have hlen : (1 / (T₁ ^ (2 : ℕ))) * (T₂ - T₁) ≤ 2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        clear * - hT₁_lo hT₁_hi hT₂_lo hT₂_hi hT₁_ge20
        nlinarith
      have hrw : (1 / (T₁ ^ (2 : ℕ))) * (1 / Real.log x) * (T₂ - T₁) =
          ((1 / (T₁ ^ (2 : ℕ))) * (T₂ - T₁)) * (1 / Real.log x) := by ring
      rw [hrw] at hb
      exact le_trans hb (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ 1 / Real.log x))
    have t1 := norm_sub_le ((s_l T₂)⁻¹ * E_osc T₂ - (s_l T₁)⁻¹ * E_osc T₁)
      (∫ y : ℝ in T₁..T₂, (-Complex.I / ((s_l y) ^ (2 : ℕ))) * E_osc y)
    have t2 := norm_sub_le ((s_l T₂)⁻¹ * E_osc T₂) ((s_l T₁)⁻¹ * E_osc T₁)
    have hrw124 : 1 / Real.log x + 1 / Real.log x + 2 / Real.log x = 4 / Real.log x := by ring
    clear * - t1 t2 hb_b2 hb_b1 hb_int5 hrw124
    linarith
  -- Combine all 5 bounds and multiply by `1 / (4 * x)`!
  have h1_4x_le1 : 1 / (4 * x) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by clear * - hx_gt1; linarith)
  have h1_4x_sqrtx : (1 / (4 * x)) * (1 / Real.log x) ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    have hsx_le_x : Real.sqrt x ≤ 4 * x := by
      have hsx_le : Real.sqrt x ≤ x :=
        Real.sqrt_le_iff.mpr ⟨le_of_lt hx_pos, by clear * - hx_gt1; nlinarith⟩
      clear * - hsx_le hx_pos; linarith
    calc
      (1 / (4 * x)) * (1 / Real.log x)
        = 1 / ((4 * x) * Real.log x) := by ring
      _ ≤ 1 / (Real.sqrt x * Real.log x) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_right hsx_le_x (le_of_lt hlogx_pos))
      _ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := hinv_sqrtx_logx
  have hM32_nn : 0 ≤ M_32 := tsum_nonneg fun _ => norm_nonneg _
  have hsum5 : ‖∫ y : ℝ in T₁..T₂, logDeriv riemannZeta (s_l y) * e_osc y‖ ≤
      4 * M_32 + 16 + (10 * Real.log T + 24) * (1 / Real.log x) := by
    rw [hint_split]
    have t1 := norm_add_le
      ((∫ y : ℝ in T₁..T₂, f_L1 y) + (∫ y : ℝ in T₁..T₂, f_L2 y) +
        (∫ y : ℝ in T₁..T₂, f_L3 y) + (∫ y : ℝ in T₁..T₂, f_L4 y))
      (∫ y : ℝ in T₁..T₂, f_L5 y)
    have t2 := norm_add_le
      ((∫ y : ℝ in T₁..T₂, f_L1 y) + (∫ y : ℝ in T₁..T₂, f_L2 y) +
        (∫ y : ℝ in T₁..T₂, f_L3 y))
      (∫ y : ℝ in T₁..T₂, f_L4 y)
    have t3 := norm_add_le
      ((∫ y : ℝ in T₁..T₂, f_L1 y) + (∫ y : ℝ in T₁..T₂, f_L2 y))
      (∫ y : ℝ in T₁..T₂, f_L3 y)
    have t4 := norm_add_le (∫ y : ℝ in T₁..T₂, f_L1 y) (∫ y : ℝ in T₁..T₂, f_L2 y)
    have hrw : 20 / Real.log x + (10 * Real.log T) / Real.log x + 4 / Real.log x =
        (10 * Real.log T + 24) * (1 / Real.log x) := by ring
    clear * - t1 t2 t3 t4 hb_L1 hb_L2 hb_L3 hb_L4 hb_L5 hrw
    linarith
  refine le_trans hscale_factor ?_
  calc
    (1 / (4 * x)) * ‖∫ y : ℝ in T₁..T₂, logDeriv riemannZeta (s_l y) * e_osc y‖
      ≤ (1 / (4 * x)) * (4 * M_32 + 16 + (10 * Real.log T + 24) * (1 / Real.log x)) :=
        mul_le_mul_of_nonneg_left hsum5 (by positivity)
    _ = (1 / (4 * x)) * (4 * M_32 + 16) +
          (10 * Real.log T + 24) * ((1 / (4 * x)) * (1 / Real.log x)) := by ring
    _ ≤ (1 / 4) * (4 * M_32 + 16) +
          (10 * Real.log T + 24) * Real.sqrt ((a : ℝ) * (b : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_right h1_4x_le1 (by positivity))
          (mul_le_mul_of_nonneg_left h1_4x_sqrtx (by clear * - hlogT_ge; linarith))
    _ ≤ (100 + M_32) * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
        have hL2 : (1 : ℝ) ≤ (Real.log T) ^ (2 : ℕ) := by clear * - hlogT_ge; nlinarith
        have hL_le_L2 : Real.log T ≤ (Real.log T) ^ (2 : ℕ) := by clear * - hlogT_ge; nlinarith
        have hSL_ge1 : (1 : ℝ) ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
          simpa using mul_le_mul hab_ge1 hL2 zero_le_one (Real.sqrt_nonneg _)
        have hM_le : M_32 ≤ M_32 * (Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ)) :=
          le_mul_of_one_le_right hM32_nn hSL_ge1
        have h10_le : (10 * Real.log T + 24) * Real.sqrt ((a : ℝ) * (b : ℝ)) + 4 ≤
            100 * (Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ)) := by
          have hab_nn : 0 ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := Real.sqrt_nonneg _
          clear * - hab_ge1 hab_nn hL2 hL_le_L2 hlogT_ge
          nlinarith
        clear * - hM_le h10_le
        linarith

/-- Explicit `T`-independent implied constant for `gonek_landau_dyadic`. -/
def gonekLandauConst : ℝ :=
  3000000 + 200 * maxLogDerivZeta₁OnOneTwo +
    10 * (∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖)

theorem gonekLandauConst_nonneg : 0 ≤ gonekLandauConst := by
  unfold gonekLandauConst
  have h1 := maxLogDerivZeta₁OnOneTwo_spec.1
  have h2 : 0 ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖ :=
    tsum_nonneg fun _ => norm_nonneg _
  linarith

/-- Rectangle argument-principle evaluation of `logDeriv riemannZeta * exp (s * log x)` on `[-1/2, σ₁] × [T₁, T₂]`. -/
private lemma contour_zeta_eq_sum_zeros
    {T₁ T₂ σ₁ x : ℝ} (hT₁_pos : 0 < T₁) (h₁₂_lt : T₁ < T₂)
    (hσ₁_gt1 : 1 < σ₁) (hσ₁_le2 : σ₁ ≤ 2)
    (hnz_T₁ : ∀ σ ∈ Set.Icc (-1 : ℝ) 5, riemannZeta ((σ : ℂ) + (T₁ : ℂ) * Complex.I) ≠ 0)
    (hnz_T₂ : ∀ σ ∈ Set.Icc (-1 : ℝ) 5, riemannZeta ((σ : ℂ) + (T₂ : ℂ) * Complex.I) ≠ 0) :
    let g : ℂ → ℂ := fun s => Complex.exp (s * (Real.log x : ℂ))
    rectBoundaryIntegral (fun z => logDeriv riemannZeta z * g z) (-1 / 2) σ₁ T₁ T₂ =
      2 * (Real.pi : ℂ) * Complex.I * ∑ ρ ∈ zetaZeroSetIoc T₁ T₂, (zetaZeroMult ρ : ℂ) * g ρ := by
  intro g
  have h₁₂ : T₁ ≤ T₂ := le_of_lt h₁₂_lt
  have hg_diff : Differentiable ℂ g :=
    (differentiable_id.mul_const (Real.log x : ℂ)).cexp
  have hhalf_cast : (((-1 / 2 : ℝ) : ℂ)) = (-1 / 2 : ℂ) := by push_cast; ring
  have h_nz_left_zeta : ∀ y : ℝ, 0 < y → riemannZeta ((((-1 / 2 : ℝ) : ℂ)) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro y hy h0
    rw [hhalf_cast] at h0
    have hs1 : (-1 / 2 : ℂ) + (y : ℂ) * Complex.I ≠ 1 := by
      intro h; have : (((-1 / 2 : ℂ) + (y : ℂ) * Complex.I)).im = 0 := by rw [h]; simp
      simp at this; linarith
    have htriv : ¬∃ n : ℕ, (-1 / 2 : ℂ) + (y : ℂ) * Complex.I = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have : (((-1 / 2 : ℂ) + (y : ℂ) * Complex.I)).im = (-2 * ((n : ℂ) + 1)).im := congrArg Complex.im hn
      simp at this; linarith
    have hnt : IsNontrivialZetaZero ((-1 / 2 : ℂ) + (y : ℂ) * Complex.I) := ⟨h0, htriv, hs1⟩
    have hre := (nontrivialZero_re_mem_Ioo hnt).1
    simp at hre; linarith
  have hz1_nz_of_zeta : ∀ z : ℂ, z ≠ 1 → riemannZeta z ≠ 0 → riemannZeta₁ z ≠ 0 := by
    intro z hz1 hnz h0
    apply hnz
    rw [riemannZeta_eq_inv_sub_mul hz1, h0, mul_zero]
  have hrect_ne1 : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) σ₁ ×ℂ Set.Icc T₁ T₂, z ≠ 1 := by
    intro z hz h1
    have him := (Complex.mem_reProdIm.mp hz).2.1
    rw [h1] at him; simp at him; linarith
  let Z := zetaZeroSetIoc T₁ T₂
  have hZ_in : ∀ ρ ∈ Z, (-1 / 2 : ℝ) < ρ.re ∧ ρ.re < σ₁ ∧ T₁ < ρ.im ∧ ρ.im < T₂ := by
    intro ρ hρ
    obtain ⟨hnt, him_gt, him_le⟩ := (mem_zetaZeroSetIoc (le_of_lt hT₁_pos)).mp hρ
    obtain ⟨hre0, hre1⟩ := nontrivialZero_re_mem_Ioo hnt
    have him_ne : ρ.im ≠ T₂ := fun heq => by
      have hc : ρ = (ρ.re : ℂ) + (T₂ : ℂ) * Complex.I := by
        rw [← heq]; exact (Complex.re_add_im ρ).symm
      rw [hc] at hnt
      exact hnz_T₂ ρ.re ⟨by linarith, by linarith⟩ hnt.1
    exact ⟨by linarith, by linarith, him_gt, lt_of_le_of_ne him_le him_ne⟩
  have hZ_all : ∀ z : ℂ, (-1 / 2 : ℝ) ≤ z.re → z.re ≤ σ₁ → T₁ ≤ z.im → z.im ≤ T₂ →
      riemannZeta₁ z = 0 → z ∈ Z := by
    intro z hre_lo hre_hi hzim_lo hzim_hi hz1_0
    have hz_ne1 : z ≠ 1 := fun h1 => by rw [h1] at hzim_lo; simp at hzim_lo; linarith
    have hzeta0 : riemannZeta z = 0 := by rw [riemannZeta_eq_inv_sub_mul hz_ne1, hz1_0, mul_zero]
    have htriv : ¬∃ n : ℕ, z = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have : z.im = (-2 * ((n : ℂ) + 1)).im := congrArg Complex.im hn
      simp at this; linarith
    have hnt : IsNontrivialZetaZero z := ⟨hzeta0, htriv, hz_ne1⟩
    have hzim_ne_T₁ : z.im ≠ T₁ := fun heq => by
      have hc : z = (z.re : ℂ) + (T₁ : ℂ) * Complex.I := by
        rw [← heq]; exact (Complex.re_add_im z).symm
      rw [hc] at hzeta0
      exact hnz_T₁ z.re ⟨by linarith, by linarith⟩ hzeta0
    exact (mem_zetaZeroSetIoc (le_of_lt hT₁_pos)).mpr ⟨hnt, lt_of_le_of_ne hzim_lo hzim_ne_T₁.symm, hzim_hi⟩
  have hap1 := rect_weighted_argument_principle differentiable_riemannZeta₁ hg_diff
    (by linarith : (-1 / 2 : ℝ) < σ₁) h₁₂_lt (z₀ := 1) (by simp)
    (fun σ hσ => hz1_nz_of_zeta _ (by intro h; have := congrArg Complex.im h; simp at this; linarith)
      (hnz_T₁ σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩))
    (fun σ hσ => hz1_nz_of_zeta _ (by intro h; have := congrArg Complex.im h; simp at this; linarith)
      (hnz_T₂ σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩))
    (fun y hy => hz1_nz_of_zeta _ (by intro h; have := congrArg Complex.im h; simp at this; linarith [hy.1])
      (h_nz_left_zeta y (by linarith [hy.1])))
    (fun y hy => hz1_nz_of_zeta _ (by intro h; have := congrArg Complex.im h; simp at this; linarith [hy.1])
      (riemannZeta_ne_zero_of_one_le_re (by simp; linarith)))
    hZ_in hZ_all
  have hpt_ld : ∀ z : ℂ, z ≠ 1 → riemannZeta z ≠ 0 →
      logDeriv riemannZeta z * g z = -(z - 1)⁻¹ * g z + logDeriv riemannZeta₁ z * g z := by
    intro z hz1 hnz
    have hopen : IsOpen {w : ℂ | w ≠ (1 : ℂ)} := isOpen_ne
    have heq : riemannZeta =ᶠ[nhds z] ((fun w : ℂ => (w - 1)⁻¹) * riemannZeta₁) := by
      filter_upwards [hopen.mem_nhds hz1] with w hw
      exact riemannZeta_eq_inv_sub_mul hw
    have hz1_nz := hz1_nz_of_zeta z hz1 hnz
    have hm := logDeriv_mul (f := fun w : ℂ => (w - 1)⁻¹) (g := riemannZeta₁) z
      (inv_ne_zero (sub_ne_zero.mpr hz1)) hz1_nz
      (((differentiableAt_id (x := z)).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hz1))
      (differentiable_riemannZeta₁ z)
    have hd_inv : HasDerivAt (fun w : ℂ => (w - 1)⁻¹) (-((z - 1) ^ (2 : ℕ))⁻¹) z := by
      simpa only [id_eq, Pi.inv_def, neg_div, one_div] using
        ((hasDerivAt_id z).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hz1)
    have hi : logDeriv (fun w : ℂ => (w - 1)⁻¹) z = -(z - 1)⁻¹ := by
      rw [logDeriv_apply, hd_inv.deriv]
      field_simp [sub_ne_zero.mpr hz1]
    rw [(logDeriv_congr_nhds heq).eq_of_nhds, hm, hi, add_mul]
  have hcongr := rectBoundaryIntegral_congr
    (f := fun z => logDeriv riemannZeta z * g z)
    (g := fun z => -(z - 1)⁻¹ * g z + logDeriv riemannZeta₁ z * g z)
    (a := -1 / 2) (b := σ₁) (c := T₁) (d := T₂)
    (by linarith : (-1 / 2 : ℝ) ≤ σ₁) h₁₂
    (fun σ hσ => hpt_ld _ (by intro h; have := congrArg Complex.im h; simp at this; linarith)
      (hnz_T₁ σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩))
    (fun σ hσ => hpt_ld _ (by intro h; have := congrArg Complex.im h; simp at this; linarith)
      (hnz_T₂ σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩))
    (fun y hy => hpt_ld _ (by intro h; have := congrArg Complex.im h; simp at this; linarith [hy.1])
      (h_nz_left_zeta y (by linarith [hy.1])))
    (fun y hy => hpt_ld _ (by intro h; have := congrArg Complex.im h; simp at this; linarith [hy.1])
      (riemannZeta_ne_zero_of_one_le_re (by simp; linarith)))
  have hpole_diff : DifferentiableOn ℂ (fun z => -(z - 1)⁻¹ * g z)
      (Set.Icc (-1 / 2 : ℝ) σ₁ ×ℂ Set.Icc T₁ T₂) := by
    refine DifferentiableOn.mul (DifferentiableOn.neg ?_) hg_diff.differentiableOn
    exact (differentiableOn_id.sub (differentiableOn_const 1)).inv
      fun z hz => sub_ne_zero.mpr (hrect_ne1 z hz)
  have hld_z1_cont : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ t ∈ Set.Icc (-1 / 2 : ℝ) σ₁, riemannZeta₁ (γ t) ≠ 0) →
      ContinuousOn (fun t : ℝ => logDeriv riemannZeta₁ (γ t) * g (γ t)) (Set.Icc (-1 / 2 : ℝ) σ₁) := by
    intro γ hγ hnz t ht
    have h1 := (differentiable_riemannZeta₁.deriv.continuous.comp hγ).continuousAt (x := t)
    have h2 := ((differentiable_riemannZeta₁.continuous.comp hγ).continuousAt (x := t)).inv₀ (hnz t ht)
    have h3 := (hg_diff.continuous.comp hγ).continuousAt (x := t)
    have hc : ContinuousAt (fun u : ℝ => logDeriv riemannZeta₁ (γ u) * g (γ u)) t := by
      simpa only [logDeriv_apply, div_eq_mul_inv, Pi.mul_def, Pi.inv_def, Function.comp_def] using (h1.mul h2).mul h3
    exact hc.continuousWithinAt
  have hld_z1_cont_v : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ t ∈ Set.Icc T₁ T₂, riemannZeta₁ (γ t) ≠ 0) →
      ContinuousOn (fun t : ℝ => logDeriv riemannZeta₁ (γ t) * g (γ t)) (Set.Icc T₁ T₂) := by
    intro γ hγ hnz t ht
    have h1 := (differentiable_riemannZeta₁.deriv.continuous.comp hγ).continuousAt (x := t)
    have h2 := ((differentiable_riemannZeta₁.continuous.comp hγ).continuousAt (x := t)).inv₀ (hnz t ht)
    have h3 := (hg_diff.continuous.comp hγ).continuousAt (x := t)
    have hc : ContinuousAt (fun u : ℝ => logDeriv riemannZeta₁ (γ u) * g (γ u)) t := by
      simpa only [logDeriv_apply, div_eq_mul_inv, Pi.mul_def, Pi.inv_def, Function.comp_def] using (h1.mul h2).mul h3
    exact hc.continuousWithinAt
  have hc_h : Continuous (fun u : ℝ => (u : ℂ) + (T₁ : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_t : Continuous (fun u : ℝ => (u : ℂ) + (T₂ : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_l : Continuous (fun v : ℝ => (((-1 / 2 : ℝ) : ℂ)) + (v : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc_r : Continuous (fun v : ℝ => (σ₁ : ℂ) + (v : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hm_b : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) σ₁, (u : ℂ) + (T₁ : ℂ) * Complex.I ∈ Set.Icc (-1 / 2 : ℝ) σ₁ ×ℂ Set.Icc T₁ T₂ := by
    intro u hu; refine Complex.mem_reProdIm.mpr ⟨by simpa using hu, ⟨by simp, by simp [h₁₂]⟩⟩
  have hm_t : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) σ₁, (u : ℂ) + (T₂ : ℂ) * Complex.I ∈ Set.Icc (-1 / 2 : ℝ) σ₁ ×ℂ Set.Icc T₁ T₂ := by
    intro u hu; refine Complex.mem_reProdIm.mpr ⟨by simpa using hu, ⟨by simp [h₁₂], by simp⟩⟩
  have hm_l : ∀ v ∈ Set.Icc T₁ T₂, (((-1 / 2 : ℝ) : ℂ)) + (v : ℂ) * Complex.I ∈ Set.Icc (-1 / 2 : ℝ) σ₁ ×ℂ Set.Icc T₁ T₂ := by
    intro v hv; refine Complex.mem_reProdIm.mpr ⟨⟨by simp, by simp; linarith⟩, by simpa using hv⟩
  have hm_r : ∀ v ∈ Set.Icc T₁ T₂, (σ₁ : ℂ) + (v : ℂ) * Complex.I ∈ Set.Icc (-1 / 2 : ℝ) σ₁ ×ℂ Set.Icc T₁ T₂ := by
    intro v hv; refine Complex.mem_reProdIm.mpr ⟨⟨by simp; linarith, by simp⟩, by simpa using hv⟩
  rw [hcongr, rectBoundaryIntegral_add
    (f := fun z => -(z - 1)⁻¹ * g z) (g := fun z => logDeriv riemannZeta₁ z * g z)
    (a := -1 / 2) (b := σ₁) (c := T₁) (d := T₂)
    (by linarith : (-1 / 2 : ℝ) ≤ σ₁) h₁₂
    (hpole_diff.continuousOn.comp hc_h.continuousOn hm_b)
    (hpole_diff.continuousOn.comp hc_t.continuousOn hm_t)
    (hpole_diff.continuousOn.comp hc_l.continuousOn hm_l)
    (hpole_diff.continuousOn.comp hc_r.continuousOn hm_r)
    (hld_z1_cont hc_h fun σ hσ => hz1_nz_of_zeta _ (hrect_ne1 _ (hm_b σ hσ))
      (hnz_T₁ σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩))
    (hld_z1_cont hc_t fun σ hσ => hz1_nz_of_zeta _ (hrect_ne1 _ (hm_t σ hσ))
      (hnz_T₂ σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩))
    (hld_z1_cont_v hc_l fun y hy => hz1_nz_of_zeta _ (hrect_ne1 _ (hm_l y hy))
      (h_nz_left_zeta y (by linarith [hy.1])))
    (hld_z1_cont_v hc_r fun y hy => hz1_nz_of_zeta _ (hrect_ne1 _ (hm_r y hy))
      (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))),
    rectBoundaryIntegral_eq_zero_of_differentiableOn
      (a := -1 / 2) (b := σ₁) (c := T₁) (d := T₂)
      (by linarith : (-1 / 2 : ℝ) ≤ σ₁) h₁₂ hpole_diff,
    zero_add, hap1]
  congr 1
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨hnt, _, _⟩ := (mem_zetaZeroSetIoc (le_of_lt hT₁_pos)).mp hρ
  rw [analyticOrderNatAt_riemannZeta₁_eq' hnt.2.2]

/-- **Gonek–Landau Dyadic Explicit-Formula Lemma (`gonek_landau_dyadic`)**
(Kirila 2020, Lemma 5.1, p. 484):
Proved unconditionally from Mathlib `v4.36.0` under `RiemannZetaZerosOnLine`. -/
theorem gonek_landau_dyadic (h_rh : RiemannZetaZerosOnLine)
    {T : ℝ} (hT : Real.exp 2000 ≤ T) (a b : ℕ) (hb : 0 < b) (hba : b < a) :
    ∃ Λ_ab : ℝ, 0 ≤ Λ_ab ∧
      ∀ θ_shift : ℝ, 0 ≤ Real.cos θ_shift →
        (∑ idx ∈ Finset.Ico (zetaCountUpTo T) (zetaCountUpTo (2 * T)),
          Real.cos ((zetaZeroAt idx).im * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
          -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((a : ℝ) / (b : ℝ))) * Real.cos θ_shift +
            gonekLandauConst * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
  have he2000 : (2000 : ℝ) < Real.exp 2000 := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hT_ge2000 : 2000 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hlogT_ge : 2000 ≤ Real.log T := by
    have hl := Real.log_le_log (Real.exp_pos 2000) hT
    rwa [Real.log_exp] at hl
  have hlogT_pos : 0 < Real.log T := by linarith
  have hC_ge : 1000000 ≤ gonekLandauConst := by
    unfold gonekLandauConst
    have h1 := maxLogDerivZeta₁OnOneTwo_spec.1
    have h2 : 0 ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖ :=
      tsum_nonneg fun _ => norm_nonneg _
    linarith
  -- Case 1: `T ^ 2 ≤ a * b` (trivial bound via `rvm_dyadic_thm`!)
  by_cases hab_large : T ^ (2 : ℕ) ≤ (a : ℝ) * (b : ℝ)
  · refine ⟨0, le_rfl, fun θ_shift _ => ?_⟩
    rw [zero_div, mul_zero, zero_mul, zero_add]
    have hsqrt_ge_T : T ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := by
      have h := Real.sqrt_le_sqrt hab_large
      rwa [Real.sqrt_sq (le_of_lt hT_pos)] at h
    have hrvm := (rvm_dyadic_thm hT).2
    have hsum_le : (∑ idx ∈ Finset.Ico (zetaCountUpTo T) (zetaCountUpTo (2 * T)),
        Real.cos ((zetaZeroAt idx).im * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
        ((zetaCountUpTo (2 * T) - zetaCountUpTo T : ℕ) : ℝ) := by
      calc
        (∑ idx ∈ Finset.Ico (zetaCountUpTo T) (zetaCountUpTo (2 * T)),
            Real.cos ((zetaZeroAt idx).im * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift))
          ≤ ∑ _idx ∈ Finset.Ico (zetaCountUpTo T) (zetaCountUpTo (2 * T)), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => Real.cos_le_one _
        _ = ((zetaCountUpTo (2 * T) - zetaCountUpTo T : ℕ) : ℝ) := by simp [Nat.card_Ico]
    have h2pi_le1 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
    calc
      (∑ idx ∈ Finset.Ico (zetaCountUpTo T) (zetaCountUpTo (2 * T)),
          Real.cos ((zetaZeroAt idx).im * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift))
        ≤ (2 / Real.pi) * T * Real.log T := le_trans hsum_le hrvm
      _ ≤ 1 * T * Real.log T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2pi_le1 (le_of_lt hT_pos))
            (le_of_lt hlogT_pos)
      _ ≤ gonekLandauConst * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
          have h1 : 1 * T ≤ gonekLandauConst * Real.sqrt ((a : ℝ) * (b : ℝ)) := by
            nlinarith [hC_ge, hsqrt_ge_T, Real.sqrt_nonneg ((a : ℝ) * (b : ℝ))]
          have h2 : Real.log T ≤ (Real.log T) ^ (2 : ℕ) := by nlinarith
          exact mul_le_mul h1 h2 (le_of_lt hlogT_pos) (by positivity)
  -- Case 2: `(a : ℝ) * (b : ℝ) < T ^ 2` (contour shift on `[-1/2, σ₁] × [T₁, T₂]`)!
  have hab_lt_T2 : (a : ℝ) * (b : ℝ) < T ^ (2 : ℕ) := lt_of_not_ge hab_large
  set x : ℝ := (a : ℝ) / (b : ℝ)
  obtain ⟨hx_gt1, hlogx_ge, hsqrtx_le, hinv_sqrtx_logx_le⟩ := inv_sqrt_mul_log_le_sqrt_mul hb hba
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hsqrtx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (lt_trans hb hba)
  have hab_ge1 : (1 : ℝ) ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [hb_ge1, show (2 : ℝ) ≤ (a : ℝ) by exact_mod_cast (show 2 ≤ a by omega)])
  have hx_lt_T2 : x < T ^ (2 : ℕ) := by
    have hxa : x ≤ (a : ℝ) := div_le_self (le_of_lt ha_pos) hb_ge1
    have ha_ab : (a : ℝ) ≤ (a : ℝ) * (b : ℝ) := le_mul_of_one_le_right (le_of_lt ha_pos) hb_ge1
    linarith
  have hlogx_le_2logT : Real.log x ≤ 2 * Real.log T := by
    have hl := Real.log_le_log hx_pos (le_of_lt hx_lt_T2)
    rwa [Real.log_pow, Nat.cast_ofNat] at hl
  set σ₁ : ℝ := 1 + (Real.log T)⁻¹
  have hσ₁_gt1 : 1 < σ₁ := by dsimp [σ₁]; linarith [inv_pos.mpr hlogT_pos]
  have hσ₁_le2 : σ₁ ≤ 2 := by
    dsimp [σ₁]; linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ Real.log T)]
  have hx_inv_logT_le : x ^ ((Real.log T)⁻¹) ≤ 8 := by
    rw [Real.rpow_def_of_pos hx_pos]
    have hprod : Real.log x * (Real.log T)⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hlogT_pos]; exact hlogx_le_2logT
    have he2 : Real.exp 2 ≤ 8 := by
      have h3 : (Real.exp 1) ^ (2 : ℕ) ≤ (2.8 : ℝ) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (by linarith [Real.exp_one_lt_d9]) 2
      have hrw : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    exact le_trans (Real.exp_le_exp.mpr hprod) he2
  have hx_σ1_sub_half : x ^ (σ₁ - 1 / 2) ≤ 8 * Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    have hsub : σ₁ - 1 / 2 = (1 / 2 : ℝ) + (Real.log T)⁻¹ := by dsimp [σ₁]; ring
    rw [hsub, Real.rpow_add hx_pos, ← Real.sqrt_eq_rpow]
    calc
      Real.sqrt x * x ^ ((Real.log T)⁻¹)
        ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) * 8 :=
          mul_le_mul hsqrtx_le hx_inv_logT_le (by positivity) (by positivity)
      _ = 8 * Real.sqrt ((a : ℝ) * (b : ℝ)) := mul_comm _ _
  -- Define `Λ_ab`: `vonMangoldt n₀` if `∃ n₀ : ℕ, (n₀ : ℝ) = x`, else `0`!
  let Λ_ab : ℝ :=
    if hex : ∃ n₀ : ℕ, (n₀ : ℝ) = x then ArithmeticFunction.vonMangoldt (Classical.choose hex) else 0
  have hΛ_ab_nn : 0 ≤ Λ_ab := by
    dsimp [Λ_ab]
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  refine ⟨Λ_ab, hΛ_ab_nn, fun θ_shift hcos_nn => ?_⟩
  -- Select good ordinates `T₁ ∈ [T - 1, T]` and `T₂ ∈ [2 * T, 2 * T + 1]`!
  obtain ⟨T₁, hT₁_icc, hnz_T₁, hhor_T₁, _⟩ :=
    exists_good_ordinate_in_Icc (T := T - 1) (by linarith)
  obtain ⟨T₂, hT₂_icc, hnz_T₂, hhor_T₂, _⟩ :=
    exists_good_ordinate_in_Icc (T := 2 * T) (by linarith)
  have hT₁_hi : T₁ ≤ T := by linarith [hT₁_icc.2]
  have hT₁_ge20 : 20 ≤ T₁ := by linarith [hT₁_icc.1]
  have hT₁_pos : 0 < T₁ := by linarith
  have h₁₂_lt : T₁ < T₂ := by linarith [hT₁_hi, hT₂_icc.1]
  have h₁₂ : T₁ ≤ T₂ := le_of_lt h₁₂_lt
  have hT₂_sub_T₁_ge : T ≤ T₂ - T₁ := by linarith [hT₁_hi, hT₂_icc.1]
  have hlog_Tsub1 : Real.log (T - 1) ≤ Real.log T := Real.log_le_log (by linarith) (by linarith)
  have hlog_2T : Real.log (2 * T) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hT_pos)]
    linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlog_T₂ : Real.log T₂ ≤ 2 * Real.log T := by
    have hl := Real.log_le_log (by linarith) (by linarith [hT₂_icc.2] : T₂ ≤ 3 * T)
    rw [Real.log_mul (by norm_num) (ne_of_gt hT_pos)] at hl
    have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  -- Entire weight `g s := exp (s * log x)`!
  let g : ℂ → ℂ := fun s => Complex.exp (s * (Real.log x : ℂ))
  have hg_norm : ∀ s : ℂ, ‖g s‖ = x ^ s.re := by
    intro s
    dsimp [g]
    rw [Complex.norm_exp, Real.rpow_def_of_pos hx_pos]
    have hre : (s * (Real.log x : ℂ)).re = s.re * Real.log x := by simp
    rw [hre, mul_comm]
  have hhalf_cast : (((-1 / 2 : ℝ) : ℂ)) = (-1 / 2 : ℂ) := by push_cast; ring
  let Z := zetaZeroSetIoc T₁ T₂
  have hrect_zeta_eq : rectBoundaryIntegral (fun z => logDeriv riemannZeta z * g z) (-1 / 2) σ₁ T₁ T₂ =
      2 * (Real.pi : ℂ) * Complex.I * ∑ ρ ∈ Z, (zetaZeroMult ρ : ℂ) * g ρ :=
    contour_zeta_eq_sum_zeros (x := x) hT₁_pos h₁₂_lt hσ₁_gt1 hσ₁_le2 hnz_T₁ hnz_T₂
  -- Evaluate the RHS zero sum under `h_rh : RiemannZetaZerosOnLine`!
  let e_shift : ℂ := Complex.exp (Complex.I * (θ_shift : ℂ))
  have he_shift_norm : ‖e_shift‖ = 1 := by
    dsimp [e_shift]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ_shift
  have hZ_phase_re : ((e_shift / (2 * (Real.pi : ℂ) * Complex.I * (Real.sqrt x : ℂ))) *
      (2 * (Real.pi : ℂ) * Complex.I * ∑ ρ ∈ Z, (zetaZeroMult ρ : ℂ) * g ρ)).re =
      ∑ ρ ∈ Z, (zetaZeroMult ρ : ℝ) * Real.cos (ρ.im * Real.log x + θ_shift) := by
    have hden_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (Real.sqrt x : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrtx_pos))
    have hcancel : (e_shift / (2 * (Real.pi : ℂ) * Complex.I * (Real.sqrt x : ℂ))) *
        (2 * (Real.pi : ℂ) * Complex.I * ∑ ρ ∈ Z, (zetaZeroMult ρ : ℂ) * g ρ) =
        ∑ ρ ∈ Z, (zetaZeroMult ρ : ℂ) * ((g ρ / (Real.sqrt x : ℂ)) * e_shift) := by
      have h1 : (e_shift / (2 * (Real.pi : ℂ) * Complex.I * (Real.sqrt x : ℂ))) *
          (2 * (Real.pi : ℂ) * Complex.I * ∑ ρ ∈ Z, (zetaZeroMult ρ : ℂ) * g ρ) =
          (e_shift / (Real.sqrt x : ℂ)) * ∑ ρ ∈ Z, (zetaZeroMult ρ : ℂ) * g ρ := by
        field_simp [hden_ne, Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrtx_pos)]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    rw [hcancel, Complex.re_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨hnt, _, _⟩ := (mem_zetaZeroSetIoc (le_of_lt hT₁_pos)).mp hρ
    have hρ_re : ρ.re = 1 / 2 := h_rh ρ hnt.1 hnt.2.1 hnt.2.2
    have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im ρ, hρ_re]
      push_cast; rfl
    have hg_ρ : (g ρ / (Real.sqrt x : ℂ)) * e_shift =
        Complex.exp (((ρ.im * Real.log x + θ_shift : ℝ) : ℂ) * Complex.I) := by
      dsimp [g, e_shift]
      have hexp_half : Complex.exp (((1 / 2 : ℂ) * (Real.log x : ℂ))) = (Real.sqrt x : ℂ) := by
        have hr : (1 / 2 : ℂ) * (Real.log x : ℂ) = (((1 / 2 : ℝ) * Real.log x : ℝ) : ℂ) := by
          push_cast; ring
        rw [hr, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos, mul_comm]
      have harg : ρ * (Real.log x : ℂ) =
          (1 / 2 : ℂ) * (Real.log x : ℂ) + ((ρ.im * Real.log x : ℝ) : ℂ) * Complex.I := by
        conv_lhs => rw [hρ_eq]
        push_cast; ring
      rw [harg, Complex.exp_add, hexp_half,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrtx_pos)),
        ← Complex.exp_add]
      exact congrArg Complex.exp (by push_cast; ring)
    rw [hg_ρ]
    have hre_term : ((zetaZeroMult ρ : ℂ) * Complex.exp (((ρ.im * Real.log x + θ_shift : ℝ) : ℂ) * Complex.I)).re =
        (zetaZeroMult ρ : ℝ) * Real.cos (ρ.im * Real.log x + θ_shift) := by
      have hm : (zetaZeroMult ρ : ℂ) = ((zetaZeroMult ρ : ℝ) : ℂ) := by simp
      rw [hm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact hre_term
  -- Relate `∑_{idx ∈ Ico N(T) N(2T)} cos(...)` to `∑_{ρ ∈ Z} mult(ρ) * cos(...)` + boundary zeros!
  have hdyad_vs_Z : (∑ idx ∈ Finset.Ico (zetaCountUpTo T) (zetaCountUpTo (2 * T)),
        Real.cos ((zetaZeroAt idx).im * Real.log x + θ_shift)) ≤
      (∑ ρ ∈ Z, (zetaZeroMult ρ : ℝ) * Real.cos (ρ.im * Real.log x + θ_shift)) +
        1000 * Real.log T := by
    have hsum_eq := sum_Ico_zetaZeroAt_eq hT_pos (by linarith : T ≤ 2 * T)
      (f := fun ρ : ℂ => Real.cos (ρ.im * Real.log x + θ_shift))
    rw [hsum_eq]
    simp only [nsmul_eq_mul]
    have hsub_Z : zetaZeroSetIoc T (2 * T) ⊆ Z := by
      intro ρ hρ
      obtain ⟨hnt, hgt, hle⟩ := (mem_zetaZeroSetIoc (le_of_lt hT_pos)).mp hρ
      exact (mem_zetaZeroSetIoc (le_of_lt hT₁_pos)).mpr ⟨hnt, lt_of_le_of_lt hT₁_hi hgt,
        le_trans hle hT₂_icc.1⟩
    rw [← Finset.sum_sdiff hsub_Z]
    have hsdiff_sub : Z \ zetaZeroSetIoc T (2 * T) ⊆
        zetaZeroSetIoc T₁ T ∪ zetaZeroSetIoc (2 * T) T₂ := by
      intro ρ hρ
      obtain ⟨hZ, hnot⟩ := Finset.mem_sdiff.mp hρ
      obtain ⟨hnt, hgt1, hle2⟩ := (mem_zetaZeroSetIoc (le_of_lt hT₁_pos)).mp hZ
      by_cases hleT : ρ.im ≤ T
      · exact Finset.mem_union_left _ ((mem_zetaZeroSetIoc (le_of_lt hT₁_pos)).mpr ⟨hnt, hgt1, hleT⟩)
      · have hgt2T : 2 * T < ρ.im := by
          by_contra hle2T
          exact hnot ((mem_zetaZeroSetIoc (le_of_lt hT_pos)).mpr ⟨hnt, lt_of_not_ge hleT, le_of_not_gt hle2T⟩)
        exact Finset.mem_union_right _ ((mem_zetaZeroSetIoc (by linarith)).mpr ⟨hnt, hgt2T, hle2⟩)
    have hbd_sdiff : ∑ ρ ∈ Z \ zetaZeroSetIoc T (2 * T),
        |(zetaZeroMult ρ : ℝ) * Real.cos (ρ.im * Real.log x + θ_shift)| ≤ 1000 * Real.log T := by
      have h1 : ∀ ρ : ℂ, |(zetaZeroMult ρ : ℝ) * Real.cos (ρ.im * Real.log x + θ_shift)| ≤
          (zetaZeroMult ρ : ℝ) := fun ρ => by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.abs_cos_le_one _)
      have hcard1 : ((∑ ρ ∈ zetaZeroSetIoc T₁ T, zetaZeroMult ρ : ℕ) : ℝ) ≤ 200 * Real.log T := by
        rw [← zetaCountUpTo_sub_eq_sum_Ioc (le_of_lt hT₁_pos) hT₁_hi]
        have hm1 : zetaCountUpTo (T - 2) ≤ zetaCountUpTo T₁ := zetaCountUpTo_mono (by linarith [hT₁_icc.1])
        have hm2 : zetaCountUpTo T ≤ zetaCountUpTo (T + 2) := zetaCountUpTo_mono (by linarith)
        have hnat : zetaCountUpTo T - zetaCountUpTo T₁ ≤
            zetaCountUpTo (T + 2) - zetaCountUpTo (T - 2) := by omega
        exact le_trans (Nat.cast_le.mpr hnat) (zetaCountUpTo_strip_le (by linarith))
      have hcard2 : ((∑ ρ ∈ zetaZeroSetIoc (2 * T) T₂, zetaZeroMult ρ : ℕ) : ℝ) ≤ 400 * Real.log T := by
        rw [← zetaCountUpTo_sub_eq_sum_Ioc (by linarith) hT₂_icc.1]
        have hm1 : zetaCountUpTo (2 * T - 2) ≤ zetaCountUpTo (2 * T) := zetaCountUpTo_mono (by linarith)
        have hm2 : zetaCountUpTo T₂ ≤ zetaCountUpTo (2 * T + 2) := zetaCountUpTo_mono (by linarith [hT₂_icc.2])
        have hnat : zetaCountUpTo T₂ - zetaCountUpTo (2 * T) ≤
            zetaCountUpTo (2 * T + 2) - zetaCountUpTo (2 * T - 2) := by omega
        have hst := zetaCountUpTo_strip_le (T := 2 * T) (by linarith)
        exact le_trans (Nat.cast_le.mpr hnat) (by linarith [hst, hlog_2T])
      calc
        ∑ ρ ∈ Z \ zetaZeroSetIoc T (2 * T),
            |(zetaZeroMult ρ : ℝ) * Real.cos (ρ.im * Real.log x + θ_shift)|
          ≤ ∑ ρ ∈ Z \ zetaZeroSetIoc T (2 * T), (zetaZeroMult ρ : ℝ) :=
            Finset.sum_le_sum fun ρ _ => h1 ρ
        _ ≤ ∑ ρ ∈ zetaZeroSetIoc T₁ T ∪ zetaZeroSetIoc (2 * T) T₂, (zetaZeroMult ρ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun _ _ _ => Nat.cast_nonneg _
        _ ≤ (∑ ρ ∈ zetaZeroSetIoc T₁ T, (zetaZeroMult ρ : ℝ)) +
              (∑ ρ ∈ zetaZeroSetIoc (2 * T) T₂, (zetaZeroMult ρ : ℝ)) :=
            sum_union_le_of_nonneg (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
        _ ≤ 200 * Real.log T + 400 * Real.log T := by
            rw [← Nat.cast_sum, ← Nat.cast_sum]; linarith
        _ ≤ 1000 * Real.log T := by linarith
    have hneg_le : -(∑ ρ ∈ Z \ zetaZeroSetIoc T (2 * T),
        (zetaZeroMult ρ : ℝ) * Real.cos (ρ.im * Real.log x + θ_shift)) ≤ 1000 * Real.log T :=
      le_trans (neg_le_abs _) (le_trans (Finset.abs_sum_le_sum_abs _ _) hbd_sdiff)
    linarith
  -- Decompose `(e_shift / (2πI √x)) * rectBoundaryIntegral` into the 4 edges!
  let scale : ℂ := e_shift / (2 * (Real.pi : ℂ) * Complex.I * (Real.sqrt x : ℂ))
  have hscale_norm : ‖scale‖ = 1 / (2 * Real.pi * Real.sqrt x) := by
    dsimp [scale]
    rw [norm_div, he_shift_norm, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrtx_pos]
  let I_bot : ℂ := ∫ u : ℝ in (-1 / 2 : ℝ)..σ₁, logDeriv riemannZeta ((u : ℂ) + (T₁ : ℂ) * Complex.I) * g ((u : ℂ) + (T₁ : ℂ) * Complex.I)
  let I_top : ℂ := ∫ u : ℝ in (-1 / 2 : ℝ)..σ₁, logDeriv riemannZeta ((u : ℂ) + (T₂ : ℂ) * Complex.I) * g ((u : ℂ) + (T₂ : ℂ) * Complex.I)
  let I_right : ℂ := ∫ y : ℝ in T₁..T₂, logDeriv riemannZeta ((σ₁ : ℂ) + (y : ℂ) * Complex.I) * g ((σ₁ : ℂ) + (y : ℂ) * Complex.I)
  let I_left : ℂ := ∫ y : ℝ in T₁..T₂, logDeriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * Complex.I) * g ((-1 / 2 : ℂ) + (y : ℂ) * Complex.I)
  have hrect_def : rectBoundaryIntegral (fun z => logDeriv riemannZeta z * g z) (-1 / 2) σ₁ T₁ T₂ =
      I_bot - I_top + Complex.I * I_right - Complex.I * I_left := by
    unfold rectBoundaryIntegral
    simp only [hhalf_cast]
    rfl
  -- Edge Bound 1: Bottom & Top horizontal segments!
  have h_bot_bound : ‖scale * I_bot‖ ≤ 500000 * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
    have hpt : ∀ u ∈ Set.uIoc (-1 / 2 : ℝ) σ₁,
        ‖logDeriv riemannZeta ((u : ℂ) + (T₁ : ℂ) * Complex.I) * g ((u : ℂ) + (T₁ : ℂ) * Complex.I)‖ ≤
          (90000 * (Real.log T) ^ (2 : ℕ)) * (x ^ σ₁) := by
      intro u hu
      rw [Set.uIoc_of_le (by linarith : (-1 / 2 : ℝ) ≤ σ₁)] at hu
      rw [norm_mul, hg_norm]
      have h1 : ‖logDeriv riemannZeta ((u : ℂ) + (T₁ : ℂ) * Complex.I)‖ ≤ 90000 * (Real.log T) ^ (2 : ℕ) := by
        refine le_trans (hhor_T₁ u ⟨by linarith [hu.1], by linarith [hu.2]⟩) ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_Tsub1 2) (by norm_num)
      have h2 : x ^ (((u : ℂ) + (T₁ : ℂ) * Complex.I).re) ≤ x ^ σ₁ := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hx_gt1) hu.2
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (by linarith : 0 ≤ σ₁ - (-1 / 2))] at hb
    rw [norm_mul, hscale_norm]
    have hx_div : x ^ σ₁ / Real.sqrt x = x ^ (σ₁ - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos]
    have hlen : σ₁ - (-1 / 2) ≤ 5 / 2 := by linarith
    have h2pi_ge4 : 4 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    calc
      (1 / (2 * Real.pi * Real.sqrt x)) * ‖I_bot‖
        ≤ (1 / (4 * Real.sqrt x)) * ((90000 * (Real.log T) ^ (2 : ℕ)) * (x ^ σ₁) * (5 / 2)) := by
          refine mul_le_mul (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right h2pi_ge4 (le_of_lt hsqrtx_pos)))
            (le_trans hb (mul_le_mul_of_nonneg_left hlen (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = 56250 * (x ^ σ₁ / Real.sqrt x) * (Real.log T) ^ (2 : ℕ) := by ring
      _ ≤ 56250 * (8 * Real.sqrt ((a : ℝ) * (b : ℝ))) * (Real.log T) ^ (2 : ℕ) := by
          rw [hx_div]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_σ1_sub_half (by norm_num)) (by positivity)
      _ ≤ 500000 * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
          have hprod_nn : 0 ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by positivity
          clear * - hprod_nn
          linarith
  have h_top_bound : ‖scale * I_top‖ ≤ 1800000 * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
    have hσ_lo : (-1 / 2 : ℝ) ≤ σ₁ := by clear * - hσ₁_gt1; linarith
    have h90_360 : 90000 * (Real.log (2 * T)) ^ (2 : ℕ) ≤ 360000 * (Real.log T) ^ (2 : ℕ) := by
      have h2T_nn : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by clear * - hT_ge2000; linarith)
      have hp := pow_le_pow_left₀ h2T_nn hlog_2T 2
      clear * - hp; linarith
    have hpt : ∀ u ∈ Set.uIoc (-1 / 2 : ℝ) σ₁,
        ‖logDeriv riemannZeta ((u : ℂ) + (T₂ : ℂ) * Complex.I) * g ((u : ℂ) + (T₂ : ℂ) * Complex.I)‖ ≤
          (360000 * (Real.log T) ^ (2 : ℕ)) * (x ^ σ₁) := by
      intro u hu
      rw [Set.uIoc_of_le hσ_lo] at hu
      rw [norm_mul, hg_norm]
      have hu_icc : u ∈ Set.Icc (-1 : ℝ) 5 := by
        have h1 := hu.1; have h2 := hu.2
        clear * - h1 h2 hσ₁_le2
        exact ⟨by linarith, by linarith⟩
      have h1 : ‖logDeriv riemannZeta ((u : ℂ) + (T₂ : ℂ) * Complex.I)‖ ≤ 360000 * (Real.log T) ^ (2 : ℕ) :=
        le_trans (hhor_T₂ u hu_icc) h90_360
      have h2 : x ^ (((u : ℂ) + (T₂ : ℂ) * Complex.I).re) ≤ x ^ σ₁ := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hx_gt1) hu.2
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (by clear * - hσ_lo; linarith : 0 ≤ σ₁ - (-1 / 2))] at hb
    rw [norm_mul, hscale_norm]
    have hx_div : x ^ σ₁ / Real.sqrt x = x ^ (σ₁ - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos]
    have hlen : σ₁ - (-1 / 2) ≤ 5 / 2 := by clear * - hσ₁_le2; linarith
    have h2pi_ge4 : 4 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    calc
      (1 / (2 * Real.pi * Real.sqrt x)) * ‖I_top‖
        ≤ (1 / (4 * Real.sqrt x)) * ((360000 * (Real.log T) ^ (2 : ℕ)) * (x ^ σ₁) * (5 / 2)) := by
          refine mul_le_mul (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right h2pi_ge4 (le_of_lt hsqrtx_pos)))
            (le_trans hb (mul_le_mul_of_nonneg_left hlen (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = 225000 * (x ^ σ₁ / Real.sqrt x) * (Real.log T) ^ (2 : ℕ) := by ring
      _ ≤ 225000 * (8 * Real.sqrt ((a : ℝ) * (b : ℝ))) * (Real.log T) ^ (2 : ℕ) := by
          rw [hx_div]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_σ1_sub_half (by norm_num)) (by positivity)
      _ ≤ 1800000 * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) :=
          le_of_eq (by ring)
  -- Edge Bounds 2 & 3: Right & Left vertical segments!
  have h_right_bound : (scale * (Complex.I * I_right)).re ≤
      -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt x) * Real.cos θ_shift +
        (1000 + 20 * maxLogDerivZeta₁OnOneTwo) *
          Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) :=
    right_edge_bound hb hba rfl hT h₁₂ hT₂_sub_T₁_ge hcos_nn hab_lt_T2
  let M_32 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((3 / 2 : ℂ)) n‖
  have h_left_bound : ‖scale * (Complex.I * I_left)‖ ≤
      (100 + M_32) * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) :=
    left_edge_bound (θ_shift := θ_shift) hb hba rfl hT hT₁_icc.1 hT₁_hi hT₂_icc.1 hT₂_icc.2
  -- Combine all four edges with `hZ_phase_re` and `hdyad_vs_Z`!
  have hZ_eq_edges : ∑ ρ ∈ Z, (zetaZeroMult ρ : ℝ) * Real.cos (ρ.im * Real.log x + θ_shift) =
      (scale * I_bot).re - (scale * I_top).re +
        (scale * (Complex.I * I_right)).re - (scale * (Complex.I * I_left)).re := by
    have h1 : scale * rectBoundaryIntegral (fun z => logDeriv riemannZeta z * g z) (-1 / 2) σ₁ T₁ T₂ =
        scale * I_bot - scale * I_top + scale * (Complex.I * I_right) - scale * (Complex.I * I_left) := by
      rw [hrect_def]; ring
    have h2 := congrArg Complex.re h1
    rw [hrect_zeta_eq] at h2
    have h3 : (scale * (2 * (Real.pi : ℂ) * Complex.I * ∑ ρ ∈ Z, (zetaZeroMult ρ : ℂ) * g ρ)).re =
        ∑ ρ ∈ Z, (zetaZeroMult ρ : ℝ) * Real.cos (ρ.im * Real.log x + θ_shift) := hZ_phase_re
    rw [h3] at h2
    simpa only [Complex.sub_re, Complex.add_re] using h2
  have hre_bot : (scale * I_bot).re ≤ ‖scale * I_bot‖ := Complex.re_le_norm _
  have hre_top : -(scale * I_top).re ≤ ‖scale * I_top‖ :=
    le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
  have hre_left : -(scale * (Complex.I * I_left)).re ≤ ‖scale * (Complex.I * I_left)‖ :=
    le_trans (neg_le_abs _) (Complex.abs_re_le_norm _)
  have h1000_log : 1000 * Real.log T ≤ 1000 * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
    have hL2 : Real.log T ≤ (Real.log T) ^ (2 : ℕ) := by clear * - hlogT_ge; nlinarith
    have h1 : 1 * Real.log T ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) :=
      mul_le_mul hab_ge1 hL2 (le_of_lt hlogT_pos) (Real.sqrt_nonneg _)
    clear * - h1
    linarith
  have hconst_dom :
      (500000 + 1800000 + (1000 + 20 * maxLogDerivZeta₁OnOneTwo) + (100 + M_32) + 1000) *
        Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) ≤
      gonekLandauConst * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ) := by
    have hMz1_nn := maxLogDerivZeta₁OnOneTwo_spec.1
    have hM32_nn : 0 ≤ M_32 := tsum_nonneg fun _ => norm_nonneg _
    have hc : 500000 + 1800000 + (1000 + 20 * maxLogDerivZeta₁OnOneTwo) + (100 + M_32) + 1000 ≤
        gonekLandauConst := by
      unfold gonekLandauConst
      dsimp [M_32] at hM32_nn ⊢
      clear * - hMz1_nn hM32_nn
      linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
      (sq_nonneg _)
  clear * - hdyad_vs_Z hZ_eq_edges hre_bot hre_top hre_left
    h_bot_bound h_top_bound h_right_bound h_left_bound h1000_log hconst_dom
  linarith
end Kirila2020DiscreteMoments

