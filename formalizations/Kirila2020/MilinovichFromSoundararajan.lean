/-
Copyright (c) 2026 Scott Kirila. All rights reserved.
Released under Apache 2.0 license.

# Elimination of Milinovich (2010) via Soundararajan's Level-Set Method

This self-contained Lean 4 (`v4.36.0` + Mathlib) module proves positive-integer (`m : ℕ`, `1 ≤ m`)
discrete moment upper bounds for `‖ζ'(ρ)‖^{2m}` (`milinovich_deriv_from_soundararajan`) and
`‖ζ(ρ + α)‖^{2m}` (`milinovich_shifted_from_harper`) directly from Soundararajan's (2009) /
Harper's (2013) log-derivative and shifted-log Dirichlet polynomial inputs, Gonek–Landau Lemma 5.1,
Riemann–von Mangoldt dyadic zero-counting, Mertens' second theorem, and `χ`-symmetry—eliminating
Milinovich (2010) as an independent external prerequisite in `Kirila2020CitedLiterature`.
-/

import Kirila2020.DiscreteMomentsCore

noncomputable section
open scoped Classical

namespace Kirila2020DiscreteMoments

section MilinovichLevelSetEngine
open Complex Finset Real

/-- General decomposition of `truncSetUpTo L X` into primes `p ≤ X` and prime squares `p^2 ≤ ⌊X⌋₊`
with `p ≤ L`, valid for **all** `L X : ℝ` (without requiring `L^2 ≤ X`). -/
theorem sum_truncSetUpTo_eq_sum_primes_general (L X : ℝ) (f : ℕ → ℝ) :
    ∑ n ∈ truncSetUpTo L X, f n =
      (∑ p ∈ primeSetUpTo X, f p) +
      (∑ p ∈ (primeSetUpTo X).filter (fun p : ℕ => (p : ℝ) ≤ L ∧ p ^ 2 ≤ ⌊X⌋₊), f (p ^ 2)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (truncSetUpTo L X) Nat.Prime f]
  have h_primes : (truncSetUpTo L X).filter Nat.Prime = primeSetUpTo X := by
    ext n
    simp only [Finset.mem_filter, mem_truncSetUpTo, mem_primeSetUpTo]
    exact ⟨fun ⟨⟨h1, _⟩, hp⟩ => ⟨h1, hp⟩, fun ⟨h1, hp⟩ => ⟨⟨h1, Or.inl hp⟩, hp⟩⟩
  have h_squares : (truncSetUpTo L X).filter (fun n => ¬Nat.Prime n) =
      ((primeSetUpTo X).filter (fun p : ℕ => (p : ℝ) ≤ L ∧ p ^ 2 ≤ ⌊X⌋₊)).image (fun p => p ^ 2) := by
    ext n
    simp only [Finset.mem_filter, mem_truncSetUpTo, Finset.mem_image, mem_primeSetUpTo, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, hnX⟩, hsup⟩, hnotp⟩
      rcases hsup with hp | ⟨p, hp, rfl, hpL⟩
      · exact absurd hp hnotp
      · refine ⟨p, ⟨⟨⟨hp.two_le, ?_⟩, hp⟩, hpL, hnX⟩, rfl⟩
        exact le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) p) hnX
    · rintro ⟨p, ⟨⟨⟨hp2, _⟩, hp⟩, hpL, hp2X⟩, rfl⟩
      refine ⟨⟨⟨?_, hp2X⟩, Or.inr ⟨p, hp, rfl, hpL⟩⟩, ?_⟩
      · nlinarith
      · intro hpr
        exact Nat.not_prime_mul hp.ne_one hp.ne_one (by simpa [sq] using hpr)
  rw [h_primes, h_squares, Finset.sum_image]
  intro p _ q _ hpq
  nlinarith

/-- Explicit integer-moment exponent `E_mil(m) = 2m * (exp(300m + 20) + 2)` produced by
Soundararajan's level-set frequency method. -/
def milinovichExp (m : ℕ) : ℝ :=
  2 * (m : ℝ) * (Real.exp (300 * (m : ℝ) + 20) + 2)

theorem milinovichExp_nonneg (m : ℕ) : 0 ≤ milinovichExp m := by
  unfold milinovichExp
  positivity

/-- Universal `log(log T)` threshold for the Soundararajan level-set integer-moment engine. -/
def milinovichLogLogThreshold (M₀ C_M C_landau c_rvM : ℝ) : ℝ :=
  max 1000
    (max (10 * (|M₀| + C_M + 2))
      (Real.log ((C_landau + 1) / c_rvM + 2) + 20))

/-- Explicit `m`-dependent constant `C_mil_engine` for `soundararajan_level_set_moment_engine`. -/
def milinovichEngineConst (T_lit M₀ C_M C_landau c_rvM B₀ : ℝ) (m : ℕ) : ℝ :=
  let U_m := milinovichLogLogThreshold M₀ C_M C_landau c_rvM
  let T_m := max T_lit (Real.exp (Real.exp U_m))
  max (((B₀ * Real.log T_m * Real.exp (2 * Real.log T_m + 1)) ^ (2 * m)) + 1)
    (10 * (B₀ ^ (2 * m)) + 1)

theorem one_le_milinovichEngineConst (T_lit M₀ C_M C_landau c_rvM : ℝ) {B₀ : ℝ}
    (hB₀ : 1 ≤ B₀) (m : ℕ) :
    1 ≤ milinovichEngineConst T_lit M₀ C_M C_landau c_rvM B₀ m := by
  unfold milinovichEngineConst
  refine le_trans ?_ (le_max_right _ _)
  have : 0 ≤ 10 * (B₀ ^ (2 * m)) := by positivity
  linarith

/-- Elementary inequality `101 ≤ Real.exp 7` (`101 < 128 = 2^7 < e^7`). -/
lemma hundred_one_le_exp_seven : (101 : ℝ) ≤ Real.exp 7 := by
  have h2_7 : (2 : ℝ) ^ (7 : ℕ) < (Real.exp 1) ^ (7 : ℕ) :=
    pow_lt_pow_left₀ Real.exp_one_gt_two zero_le_two (by decide)
  have hrw : (Real.exp 1) ^ (7 : ℕ) = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hrw] at h2_7
  linarith [show (101 : ℝ) < (2 : ℝ) ^ (7 : ℕ) by norm_num]

/-- Elementary inequality `1 ≤ 2 * Real.log 2` (`e < 3 < 4 = 2^2`). -/
lemma one_le_two_mul_log_two : (1 : ℝ) ≤ 2 * Real.log 2 := by
  have he4 : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := by linarith [Real.exp_one_lt_three]
  have hlog := Real.log_lt_log (Real.exp_pos 1) he4
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

/-- Single-scale `2R`-th Dirichlet polynomial moment bound over `truncSetUpTo (Real.log T) X`,
combining `lemma_5_3_and_7_mixed_moments`, `sum_truncSetUpTo_eq_sum_primes_general`, `even_pow_add_le`,
and `steinhausExpAt_even_moment_primes`. -/
theorem single_trunc_even_moment_le {ι_z : Type*} (Γ : Finset ι_z) (γ_of : ι_z → ℝ)
    {L T X u α_im C_landau : ℝ} (R : ℕ)
    (hT_gt1 : 1 < T) (hX_pos : 0 < X) (hu_nn : 0 ≤ u) (hCL_nn : 0 ≤ C_landau)
    (hα : |α_im| ≤ (Real.log T)⁻¹)
    (hX_2R : X ^ (2 * R) = T ^ (1 / 5 : ℝ))
    (W_X : ℕ → ℝ)
    (hW01 : ∀ n : ℕ, 0 ≤ W_X n ∧ W_X n ≤ 1)
    (hW_sq : ∀ p : ℕ, Nat.Prime p → W_X (p ^ 2) ≤ 1 / 2)
    (h_mert_X : ∑ p ∈ primeSetUpTo X, (1 / (p : ℝ)) ≤ (6 / 5 : ℝ) * u)
    (h_landau : ∀ a b : ℕ, 0 < b → b < a →
      ∃ Λ_ab : ℝ, 0 ≤ Λ_ab ∧
        ∀ θ_shift : ℝ, 0 ≤ Real.cos θ_shift →
          (∑ z ∈ Γ, Real.cos (γ_of z * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
            -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((a : ℝ) / (b : ℝ))) * Real.cos θ_shift +
              C_landau * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ)) :
    ∑ z ∈ Γ, (dirichletZeroSum (truncSetUpTo L X) W_X α_im (γ_of z)) ^ (2 * R) ≤
      (Γ.card : ℝ) * (((4 : ℝ) ^ R) * ((R : ℝ) ^ R * (((6 / 5 : ℝ) * u) ^ R) + u ^ (2 * R))) +
      C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 5 : ℝ)) := by
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  let I_X := truncSetUpTo L X
  let P_X := primeSetUpTo X
  have hQ_cap : ∏ _i ∈ ({0} : Finset ℕ), X ^ (2 * R) ≤ T ^ ((Real.exp 1 + 5) / 25) := by
    rw [Finset.prod_singleton, hX_2R]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) (by linarith [Real.exp_pos 1])
  have h_mixed := (lemma_5_3_and_7_mixed_moments ({0} : Finset ℕ) P_X.nodup_toList Γ γ_of
    (Q_max := T ^ ((Real.exp 1 + 5) / 25))
    (le_of_lt hT_pos) hCL_nn
    (fun _ => I_X) (fun _ => W_X) (fun _ => X) (fun _ => 2 * R)
    (fun _ _ n hn => le_trans (by norm_num : 1 ≤ 2) (Finset.mem_Icc.mp (mem_truncSetUpTo.mp hn).1).1)
    (fun _ _ n hn => by
      intro p hp
      simp only [Finset.toList_toFinset, P_X, mem_primeSetUpTo, Finset.mem_Icc]
      rcases mem_truncSetUpTo.mp hn with ⟨hn_icc, _⟩
      have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hp_le_n : p ≤ n :=
        Nat.le_of_dvd (lt_of_lt_of_le (by norm_num : 0 < 2) (Finset.mem_Icc.mp hn_icc).1)
          (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨⟨hp_pr.two_le, le_trans hp_le_n (Finset.mem_Icc.mp hn_icc).2⟩, hp_pr⟩)
    (fun _ _ n hn =>
      le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp (mem_truncSetUpTo.mp hn).1).2)
        (Nat.floor_le (le_of_lt hX_pos)))
    (fun _ _ => le_of_lt hX_pos)
    (fun _ _ n _ => hW01 n)
    hQ_cap
    (fun a b hb hba hQ => shifted_cos_nonneg_of_le_Q hT_gt1 hα hb hba hQ)
    h_landau).1
  simp only [Finset.prod_singleton, hX_2R] at h_mixed
  let F_pr : (ℕ → ℝ) → ℝ := fun φ => ∑ p ∈ P_X, (W_X p / Real.sqrt (p : ℝ)) * Real.cos (φ p)
  have hF_pr_cont : Continuous F_pr :=
    cont_finset_sum P_X fun p _ => continuous_const.mul (Real.continuous_cos.comp (continuous_apply p))
  have h_pt_split : ∀ φ : ℕ → ℝ,
      (dirichletRandSum I_X W_X φ) ^ (2 * R) ≤
        ((2 : ℝ) ^ (2 * R)) * ((F_pr φ) ^ (2 * R) + u ^ (2 * R)) := by
    intro φ
    let P_sq := P_X.filter (fun p : ℕ => (p : ℝ) ≤ L ∧ p ^ 2 ≤ ⌊X⌋₊)
    have h_id : dirichletRandSum I_X W_X φ =
        F_pr φ + ∑ p ∈ P_sq, (W_X (p ^ 2) / (p : ℝ)) * Real.cos (2 * φ p) := by
      unfold dirichletRandSum
      dsimp [I_X]
      rw [sum_truncSetUpTo_eq_sum_primes_general]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [steinhausAngle_prime (mem_primeSetUpTo.mp hp).2]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hp_pr := (mem_primeSetUpTo.mp (Finset.mem_filter.mp hp).1).2
        have hsqrt : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
          push_cast; exact Real.sqrt_sq (Nat.cast_nonneg p)
        rw [hsqrt, steinhausAngle_prime_sq hp_pr]
    set S_sq := ∑ p ∈ P_sq, (W_X (p ^ 2) / (p : ℝ)) * Real.cos (2 * φ p)
    have habs_sq : |S_sq| ≤ u := by
      calc
        |S_sq| ≤ ∑ p ∈ P_sq, |(W_X (p ^ 2) / (p : ℝ)) * Real.cos (2 * φ p)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ P_sq, ((1 / 2 : ℝ) * (1 / (p : ℝ))) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_pr := (mem_primeSetUpTo.mp (Finset.mem_filter.mp hp).1).2
            have hW_nn := (hW01 (p ^ 2)).1
            have hW_half := hW_sq p hp_pr
            rw [abs_mul, abs_of_nonneg (div_nonneg hW_nn (Nat.cast_nonneg p))]
            calc
              (W_X (p ^ 2) / (p : ℝ)) * |Real.cos (2 * φ p)|
                ≤ ((1 / 2 : ℝ) / (p : ℝ)) * 1 :=
                  mul_le_mul (div_le_div_of_nonneg_right hW_half (Nat.cast_nonneg p))
                    (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
              _ = (1 / 2 : ℝ) * (1 / (p : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * ∑ p ∈ P_sq, (1 / (p : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 2 : ℝ) * ((6 / 5 : ℝ) * u) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ P_X)
              fun _ _ _ => by positivity) h_mert_X
        _ ≤ u := by linarith
    have hsq_pow : S_sq ^ (2 * R) ≤ u ^ (2 * R) := by
      have hrw : S_sq ^ (2 * R) = |S_sq| ^ (2 * R) := by rw [pow_mul, pow_mul, sq_abs]
      rw [hrw]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_sq (2 * R)
    rw [h_id]
    exact le_trans (even_pow_add_le (F_pr φ) S_sq R)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq_pow) (by positivity))
  have h_st_mono := steinhausExp_mono P_X.toList
    (show Continuous (fun φ => (dirichletRandSum I_X W_X φ) ^ (2 * R)) from
      (continuous_dirichletRandSum I_X W_X).pow (2 * R))
    (show Continuous (fun φ => ((2 : ℝ) ^ (2 * R)) * ((F_pr φ) ^ (2 * R) + u ^ (2 * R))) from
      continuous_const.mul ((hF_pr_cont.pow (2 * R)).add continuous_const))
    h_pt_split
  have h_st_eval : steinhausExp P_X.toList
      (fun φ => ((2 : ℝ) ^ (2 * R)) * ((F_pr φ) ^ (2 * R) + u ^ (2 * R))) ≤
      ((4 : ℝ) ^ R) * ((R : ℝ) ^ R * (((6 / 5 : ℝ) * u) ^ R) + u ^ (2 * R)) := by
    rw [steinhausExp_mul_const_left]
    unfold steinhausExp
    rw [steinhausExpAt_add P_X.toList _
      (show Continuous (fun φ => (F_pr φ) ^ (2 * R)) from hF_pr_cont.pow (2 * R))
      (show Continuous (fun _ => u ^ (2 * R)) from continuous_const),
      steinhausExpAt_const]
    have h2_4 : (2 : ℝ) ^ (2 * R) = (4 : ℝ) ^ R := by rw [pow_mul]; norm_num
    rw [h2_4]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine add_le_add ?_ le_rfl
    have h_mom := steinhausExpAt_even_moment_primes P_X (fun p => W_X p / Real.sqrt (p : ℝ)) R (fun _ => 0)
    refine le_trans h_mom (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ R) (by positivity))
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) h_mert_X
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (mem_primeSetUpTo.mp hp).2.pos
    have hWp := hW01 p
    rw [div_pow, Real.sq_sqrt (le_of_lt hp_pos)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hWp.1 hWp.2) (le_of_lt hp_pos)
  refine le_trans h_mixed (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left (le_trans h_st_mono h_st_eval) (Nat.cast_nonneg _)

/-- **Unified Soundararajan Level-Set Moment Engine (`soundararajan_level_set_moment_engine`)**:
Proves `∑_{z ∈ Γ} (A z)^{2m} ≤ C_mil(m) * |Γ| * (log T)^{milinovichExp m}` for **all** `T ≥ T_lit`
from the family of Dirichlet-polynomial upper bounds (`x ∈ [2, T^2]`), Gonek–Landau Lemma 5.1,
Riemann–von Mangoldt dyadic lower bound, and Mertens' second theorem. -/
theorem soundararajan_level_set_moment_engine {ι_z : Type*} (Γ : Finset ι_z) (γ_of : ι_z → ℝ)
    {T_lit T α_im B₀ C_landau M₀ C_M c_rvM : ℝ} (m : ℕ) (_hm : 1 ≤ m)
    (hT_lit_gt : Real.exp (Real.exp 1) < T_lit) (hT_ge_lit : T_lit ≤ T)
    (hB₀ : 1 ≤ B₀) (hCL_nn : 0 ≤ C_landau) (hCM_nn : 0 ≤ C_M) (hcrvM_pos : 0 < c_rvM)
    (hα : |α_im| ≤ (Real.log T)⁻¹)
    (h_rvm_low : c_rvM * T * Real.log T ≤ (Γ.card : ℝ))
    (A : ι_z → ℝ) (hA_nn : ∀ z ∈ Γ, 0 ≤ A z)
    (W : ℝ → ℕ → ℝ)
    (hW01 : ∀ x : ℝ, 2 ≤ x → ∀ n : ℕ, 0 ≤ W x n ∧ W x n ≤ 1)
    (hW_sq : ∀ x : ℝ, 2 ≤ x → ∀ p : ℕ, Nat.Prime p → W x (p ^ 2) ≤ 1 / 2)
    (h_pt : ∀ x : ℝ, 2 ≤ x → x ≤ T ^ (2 : ℕ) → ∀ z ∈ Γ,
      A z ≤ B₀ * Real.log T * Real.exp (Real.log T / Real.log x) *
        Real.exp (dirichletZeroSum (truncSetUpTo x x) (W x) α_im (γ_of z)))
    (hmert : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ primeSetUpTo x, (1 / (p : ℝ))) - (Real.log (Real.log x) + M₀)| ≤ C_M / Real.log x)
    (h_landau : ∀ a b : ℕ, 0 < b → b < a →
      ∃ Λ_ab : ℝ, 0 ≤ Λ_ab ∧
        ∀ θ_shift : ℝ, 0 ≤ Real.cos θ_shift →
          (∑ z ∈ Γ, Real.cos (γ_of z * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
            -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((a : ℝ) / (b : ℝ))) * Real.cos θ_shift +
              C_landau * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ)) :
    ∑ z ∈ Γ, (A z) ^ (2 * (m : ℝ)) ≤
      milinovichEngineConst T_lit M₀ C_M C_landau c_rvM B₀ m *
        (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m)) := by
  have he2_lt_lit : Real.exp 2 < T_lit :=
    lt_trans (Real.exp_lt_exp.mpr Real.exp_one_gt_two) hT_lit_gt
  have h4_lt_e2 : (4 : ℝ) < Real.exp 2 := by
    have h := pow_lt_pow_left₀ Real.exp_one_gt_two zero_le_two (by decide : 2 ≠ 0)
    have hrw : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hrw] at h; norm_num at h; exact h
  have hT_gt4 : 4 < T := lt_of_lt_of_le (lt_trans h4_lt_e2 he2_lt_lit) hT_ge_lit
  have hT_gt1 : 1 < T := by linarith
  have hT_pos : 0 < T := by linarith
  have hlogT_gt2 : 2 < Real.log T := by
    have := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le he2_lt_lit hT_ge_lit)
    rwa [Real.log_exp] at this
  have hlogT_gt1 : 1 < Real.log T := by linarith
  have hlogT_pos : 0 < Real.log T := by linarith
  have hBscale_pos : 0 < B₀ * Real.log T := mul_pos (by linarith) hlogT_pos
  have h_rpow_2m : ∀ x : ℝ, 0 ≤ x → x ^ (2 * (m : ℝ)) = x ^ (2 * m) := by
    intro x _
    rw [show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  -- Normalize `Y z := A z / (B₀ * log T)`
  let Y : ι_z → ℝ := fun z => A z / (B₀ * Real.log T)
  have hY_nn : ∀ z ∈ Γ, 0 ≤ Y z := fun z hz => div_nonneg (hA_nn z hz) (le_of_lt hBscale_pos)
  have hA_eq : ∀ z : ι_z, A z = B₀ * Real.log T * Y z := fun z => by
    dsimp [Y]; field_simp [ne_of_gt hBscale_pos]
  have hY_pt : ∀ x : ℝ, 2 ≤ x → x ≤ T ^ (2 : ℕ) → ∀ z ∈ Γ,
      Y z ≤ Real.exp (Real.log T / Real.log x +
        dirichletZeroSum (truncSetUpTo x x) (W x) α_im (γ_of z)) := by
    intro x hx2 hxT2 z hz
    rw [Real.exp_add]
    have h := h_pt x hx2 hxT2 z hz
    dsimp [Y]
    rw [div_le_iff₀ hBscale_pos]
    linarith
  -- Step A: Universal deterministic cap `Y z ≤ exp(2 * log T + 1)` at `x = 2`!
  have hY_cap : ∀ z ∈ Γ, Y z ≤ Real.exp (2 * Real.log T + 1) := by
    intro z hz
    have h2_T2 : (2 : ℝ) ≤ T ^ (2 : ℕ) := by nlinarith
    have h_at2 := hY_pt 2 le_rfl h2_T2 z hz
    refine le_trans h_at2 (Real.exp_le_exp.mpr (add_le_add ?_ ?_))
    · rw [div_le_iff₀ (Real.log_pos one_lt_two)]
      have h12 := one_le_two_mul_log_two
      nlinarith
    · unfold dirichletZeroSum
      have h_sub : truncSetUpTo 2 2 ⊆ ({2} : Finset ℕ) := by
        intro n hn
        have hn_icc := (mem_truncSetUpTo.mp hn).1
        have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
        rw [hfl, Finset.mem_Icc] at hn_icc
        exact Finset.mem_singleton.mpr (by omega)
      have h_term_le1 : ∀ n ∈ truncSetUpTo 2 2,
          (W 2 n / Real.sqrt (n : ℝ)) * Real.cos ((γ_of z + α_im) * Real.log (n : ℝ)) ≤ 1 := by
        intro n hn
        have hn2 : n = 2 := Finset.mem_singleton.mp (h_sub hn)
        subst hn2
        have hW := hW01 2 le_rfl 2
        have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hdiv_le1 : W 2 2 / Real.sqrt (2 : ℝ) ≤ 1 :=
          le_trans (div_le_self hW.1 hsq_ge1) hW.2
        have hdiv_nn : 0 ≤ W 2 2 / Real.sqrt (2 : ℝ) := div_nonneg hW.1 (Real.sqrt_nonneg _)
        exact le_trans (mul_le_of_le_one_right hdiv_nn (Real.cos_le_one _)) hdiv_le1
      calc
        ∑ n ∈ truncSetUpTo 2 2,
            (W 2 n / Real.sqrt (n : ℝ)) * Real.cos ((γ_of z + α_im) * Real.log (n : ℝ))
          ≤ ∑ _n ∈ truncSetUpTo 2 2, (1 : ℝ) := Finset.sum_le_sum h_term_le1
        _ = ((truncSetUpTo 2 2).card : ℝ) := by simp
        _ ≤ (({2} : Finset ℕ).card : ℝ) := by exact_mod_cast Finset.card_le_card h_sub
        _ = 1 := by simp
  set U_m := milinovichLogLogThreshold M₀ C_M C_landau c_rvM
  set T_m := max T_lit (Real.exp (Real.exp U_m))
  have hLE_ge1 : 1 ≤ (Real.log T) ^ (milinovichExp m) :=
    Real.one_le_rpow (le_of_lt hlogT_gt1) (milinovichExp_nonneg m)
  -- Split into Case 1 (`T < T_m`, bounded `T`) vs Case 2 (`T_m ≤ T`, large `T`)!
  by_cases hT_large : T_m ≤ T
  · -- Case 2: Large `T ≥ T_m` (`u := log(log T) ≥ U_m`)!
    have hT_expU : Real.exp (Real.exp U_m) ≤ T := le_trans (le_max_right _ _) hT_large
    set u := Real.log (Real.log T)
    have hu_ge_Um : U_m ≤ u := by
      have h1 := Real.log_le_log (Real.exp_pos _) hT_expU
      rw [Real.log_exp] at h1
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hu_ge1000 : 1000 ≤ u := le_trans (le_max_left _ _) hu_ge_Um
    have hr1 := le_trans (le_max_right _ _) hu_ge_Um
    have hu_mert : 10 * (|M₀| + C_M + 2) ≤ u := le_trans (le_max_left _ _) hr1
    have hu_landau : Real.log ((C_landau + 1) / c_rvM + 2) + 20 ≤ u := le_trans (le_max_right _ _) hr1
    have hu_pos : 0 < u := by linarith
    have hlogT_eq_exp : Real.log T = Real.exp u := (Real.exp_log hlogT_pos).symm
    set K_m : ℝ := Real.exp (300 * (m : ℝ) + 20)
    have hKm_ge1000 : 1000 ≤ K_m := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : Real.exp 10 ≤ K_m := Real.exp_le_exp.mpr (by linarith)
      have h2 : (2 : ℝ) ^ (10 : ℕ) < (Real.exp 1) ^ (10 : ℕ) :=
        pow_lt_pow_left₀ Real.exp_one_gt_two zero_le_two (by decide)
      have hrw : (Real.exp 1) ^ (10 : ℕ) = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hrw] at h2
      linarith [show (1000 : ℝ) < (2 : ℝ) ^ (10 : ℕ) by norm_num]
    set V_min : ℕ := ⌊K_m * u⌋₊ + 1
    set V_max : ℕ := ⌊2 * Real.log T + 1⌋₊ + 1
    let Γ_low := Γ.filter (fun z => Y z ≤ Real.exp (V_min : ℝ))
    let L_set : ℕ → Finset ι_z := fun v =>
      Γ.filter (fun z => Real.exp (V_min : ℝ) < Y z ∧ ⌊Real.log (Y z)⌋₊ = v)
    -- 2a. Exhaustive cover `Γ ⊆ Γ_low ∪ (Finset.Ico V_min V_max).biUnion L_set`
    have h_cov : Γ ⊆ Γ_low ∪ (Finset.Ico V_min V_max).biUnion L_set := by
      intro z hz
      by_cases hlo : Y z ≤ Real.exp (V_min : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hlo⟩)
      · have hgt : Real.exp (V_min : ℝ) < Y z := lt_of_not_ge hlo
        have hYz_pos : 0 < Y z := lt_trans (Real.exp_pos _) hgt
        have hlog_gt : (V_min : ℝ) < Real.log (Y z) := by
          have := Real.log_lt_log (Real.exp_pos _) hgt
          rwa [Real.log_exp] at this
        have hlog_le : Real.log (Y z) ≤ 2 * Real.log T + 1 := by
          have := Real.log_le_log hYz_pos (hY_cap z hz)
          rwa [Real.log_exp] at this
        have hv_ge : V_min ≤ ⌊Real.log (Y z)⌋₊ := Nat.le_floor (le_of_lt hlog_gt)
        have hv_lt : ⌊Real.log (Y z)⌋₊ < V_max := by
          dsimp [V_max]
          exact Nat.lt_succ_of_le (Nat.floor_mono hlog_le)
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⌊Real.log (Y z)⌋₊, ?_, ?_⟩)
        · exact Finset.mem_Ico.mpr ⟨hv_ge, hv_lt⟩
        · exact Finset.mem_filter.mpr ⟨hz, hgt, rfl⟩
    -- 2b. Bound on `Γ_low`: `∑_{z ∈ Γ_low} (A z)^{2m} ≤ B₀^{2m} * |Γ| * (log T)^{milinovichExp m}`
    have h_low_sum : ∑ z ∈ Γ_low, (A z) ^ (2 * (m : ℝ)) ≤
        (B₀ ^ (2 * m)) * (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m)) := by
      have h_pt_low : ∀ z ∈ Γ_low, (A z) ^ (2 * (m : ℝ)) ≤
          (B₀ ^ (2 * m)) * ((Real.log T) ^ (milinovichExp m)) := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzΓ, hY_le⟩
        have hVmin_le : (V_min : ℝ) ≤ (K_m + 1) * u := by
          dsimp [V_min]; push_cast
          have hf : (⌊K_m * u⌋₊ : ℝ) ≤ K_m * u := Nat.floor_le (by positivity)
          linarith
        have hY_pow : Y z ≤ (Real.log T) ^ (K_m + 1) := by
          calc
            Y z ≤ Real.exp (V_min : ℝ) := hY_le
            _ ≤ Real.exp ((K_m + 1) * u) := Real.exp_le_exp.mpr hVmin_le
            _ = (Real.log T) ^ (K_m + 1) := by
                rw [hlogT_eq_exp, Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp]; ring_nf
        have hAz_le : A z ≤ B₀ * ((Real.log T) ^ (K_m + 2)) := by
          rw [hA_eq z]
          calc
            B₀ * Real.log T * Y z
              ≤ B₀ * Real.log T * ((Real.log T) ^ (K_m + 1)) :=
                mul_le_mul_of_nonneg_left hY_pow (le_of_lt hBscale_pos)
            _ = B₀ * ((Real.log T) ^ (K_m + 2)) := by
                have hrpow_step : Real.log T * ((Real.log T) ^ (K_m + 1)) =
                    (Real.log T) ^ (K_m + 2) := by
                  conv_rhs => rw [show K_m + 2 = 1 + (K_m + 1) by ring,
                    Real.rpow_add hlogT_pos, Real.rpow_one]
                rw [mul_assoc, hrpow_step]
        rw [h_rpow_2m (A z) (hA_nn z hzΓ)]
        calc
          (A z) ^ (2 * m)
            ≤ (B₀ * ((Real.log T) ^ (K_m + 2))) ^ (2 * m) :=
              pow_le_pow_left₀ (hA_nn z hzΓ) hAz_le (2 * m)
          _ = (B₀ ^ (2 * m)) * (((Real.log T) ^ (K_m + 2)) ^ (2 * m)) := mul_pow _ _ _
          _ = (B₀ ^ (2 * m)) * ((Real.log T) ^ (milinovichExp m)) := by
              rw [← Real.rpow_natCast ((Real.log T) ^ (K_m + 2)),
                ← Real.rpow_mul (le_of_lt hlogT_pos)]
              refine congrArg ((B₀ ^ (2 * m)) * ·) (congrArg ((Real.log T) ^ ·) ?_)
              unfold milinovichExp; push_cast; ring
      calc
        ∑ z ∈ Γ_low, (A z) ^ (2 * (m : ℝ))
          ≤ ∑ _z ∈ Γ_low, (B₀ ^ (2 * m)) * ((Real.log T) ^ (milinovichExp m)) :=
            Finset.sum_le_sum h_pt_low
        _ = (Γ_low.card : ℝ) * ((B₀ ^ (2 * m)) * ((Real.log T) ^ (milinovichExp m))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Γ.card : ℝ) * ((B₀ ^ (2 * m)) * ((Real.log T) ^ (milinovichExp m))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ Γ)
        _ = (B₀ ^ (2 * m)) * (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m)) := by ring
    -- 2c. Landau dominance over `T^{1/5}`: `C_landau * (log T)^2 * T^{1/5} ≤ |Γ|`
    have h_landau_le_card : C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 5 : ℝ)) ≤ (Γ.card : ℝ) := by
      have hexp_ge_10u : 10 * u ≤ Real.exp u := by
        have hq := Real.sum_le_exp_of_nonneg (le_of_lt hu_pos) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hq
        have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
        rw [hf2] at hq
        nlinarith [hu_ge1000]
      have hT45_ge : Real.log T * ((C_landau + 1) / c_rvM) ≤ T ^ (4 / 5 : ℝ) := by
        have h_log_T45 : u + Real.log ((C_landau + 1) / c_rvM + 2) ≤ Real.log (T ^ (4 / 5 : ℝ)) := by
          rw [Real.log_rpow hT_pos, hlogT_eq_exp]
          linarith
        have hexp := Real.exp_le_exp.mpr h_log_T45
        rw [Real.exp_add, ← hlogT_eq_exp, Real.exp_log (by positivity),
          Real.exp_log (by positivity)] at hexp
        calc
          Real.log T * ((C_landau + 1) / c_rvM)
            ≤ Real.log T * ((C_landau + 1) / c_rvM + 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hlogT_pos)
          _ ≤ T ^ (4 / 5 : ℝ) := hexp
      have h_mul := mul_le_mul_of_nonneg_left hT45_ge
        (by positivity : 0 ≤ c_rvM * Real.log T * (T ^ (1 / 5 : ℝ)))
      have hT_split : (T ^ (1 / 5 : ℝ)) * (T ^ (4 / 5 : ℝ)) = T := by
        rw [← Real.rpow_add hT_pos]
        norm_num
      have h_lhs_simp : c_rvM * Real.log T * (T ^ (1 / 5 : ℝ)) *
          (Real.log T * ((C_landau + 1) / c_rvM)) =
          (C_landau + 1) * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 5 : ℝ)) := by
        field_simp [ne_of_gt hcrvM_pos]
      have h_rhs_simp : c_rvM * Real.log T * (T ^ (1 / 5 : ℝ)) * (T ^ (4 / 5 : ℝ)) =
          c_rvM * T * Real.log T := by
        calc
          c_rvM * Real.log T * (T ^ (1 / 5 : ℝ)) * (T ^ (4 / 5 : ℝ))
            = c_rvM * Real.log T * ((T ^ (1 / 5 : ℝ)) * (T ^ (4 / 5 : ℝ))) := by ring
          _ = c_rvM * T * Real.log T := by rw [hT_split]; ring
      rw [h_lhs_simp, h_rhs_simp] at h_mul
      have h_extra : 0 ≤ 1 * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 5 : ℝ)) := by positivity
      linarith [h_rvm_low]
    -- 2d. Bound each high level set `L_set v` for `v ∈ Finset.Ico V_min V_max`!
    have h_each_v : ∀ v ∈ Finset.Ico V_min V_max,
        ∑ z ∈ L_set v, (Y z) ^ (2 * m) ≤
          3 * (Γ.card : ℝ) * (((Real.log T) ^ (2 : ℕ))⁻¹) := by
      intro v hv
      rcases Finset.mem_Ico.mp hv with ⟨hv_ge, hv_lt⟩
      let R : ℕ := v / 100
      have hv_ge_real : K_m * u < (v : ℝ) := by
        have h1 : K_m * u < (V_min : ℝ) := by
          dsimp [V_min]; push_cast; exact Nat.lt_floor_add_one (K_m * u)
        have h2 : (V_min : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr hv_ge
        clear * - h1 h2; linarith
      have h100R_le_v : 100 * (R : ℝ) ≤ (v : ℝ) := by
        have h := Nat.mul_div_le v 100
        exact_mod_cast h
      have hv_lt_100R_add : (v : ℝ) < 100 * (R : ℝ) + 100 := by
        have hdiv : 100 * R + v % 100 = v := Nat.div_add_mod v 100
        have hmod : v % 100 < 100 := Nat.mod_lt v (by norm_num)
        have hnat : v < 100 * R + 100 := by clear * - hdiv hmod; omega
        exact_mod_cast hnat
      have hR_ge100 : (100 : ℝ) ≤ (R : ℝ) := by
        clear * - hv_ge_real hv_lt_100R_add hKm_ge1000 hu_ge1000
        nlinarith
      have hR_pos : 0 < (R : ℝ) := by clear * - hR_ge100; linarith
      have hv_le_101R : (v : ℝ) ≤ 101 * (R : ℝ) := by
        clear * - hv_lt_100R_add hR_ge100; linarith
      have hR_ge_exp_u : Real.exp (300 * (m : ℝ) + 13) * u ≤ (R : ℝ) := by
        have h101 := hundred_one_le_exp_seven
        have h_prod : Real.exp (300 * (m : ℝ) + 13) * 101 ≤ K_m := by
          calc
            Real.exp (300 * (m : ℝ) + 13) * 101
              ≤ Real.exp (300 * (m : ℝ) + 13) * Real.exp 7 :=
                mul_le_mul_of_nonneg_left h101 (le_of_lt (Real.exp_pos _))
            _ = K_m := by
                rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
        have h_u := mul_le_mul_of_nonneg_right h_prod (le_of_lt hu_pos)
        clear * - h_u hv_ge_real hv_le_101R; linarith
      have hu_le_R : u ≤ (R : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.exp (300 * (m : ℝ) + 13) :=
          Real.one_le_exp (by positivity)
        clear * - h1 hR_ge_exp_u hu_pos; nlinarith
      -- Choose `x_v := T ^ (1 / (10 * R))` and verify `2 ≤ x_v ≤ T^2` and `3 ≤ log x_v`
      let x_v : ℝ := T ^ (1 / (10 * (R : ℝ)))
      have hv_le_2logT : (v : ℝ) ≤ 2 * Real.log T + 1 := by
        have hv_le_fl : v ≤ ⌊2 * Real.log T + 1⌋₊ := Nat.lt_succ_iff.mp hv_lt
        exact le_trans (Nat.cast_le.mpr hv_le_fl) (Nat.floor_le (by positivity))
      have h10R_le : 10 * (R : ℝ) ≤ (1 / 3 : ℝ) * Real.log T := by
        have hexp_ge10 : (10 : ℝ) ≤ Real.log T := by
          rw [hlogT_eq_exp]
          have ha := Real.add_one_le_exp u
          clear * - ha hu_ge1000; linarith
        clear * - hexp_ge10 h100R_le_v hv_le_2logT; linarith
      have hx_v_pos : 0 < x_v := Real.rpow_pos_of_pos hT_pos _
      have hlog_xv_eq : Real.log x_v = Real.log T / (10 * (R : ℝ)) := by
        dsimp [x_v]; rw [Real.log_rpow hT_pos]; ring
      have hlog_xv_ge3 : 3 ≤ Real.log x_v := by
        rw [hlog_xv_eq, le_div_iff₀ (by positivity)]
        clear * - h10R_le; linarith
      have hxv_ge2 : 2 ≤ x_v := by
        have he3 : (2 : ℝ) ≤ Real.exp 3 := by
          have ha := Real.add_one_le_exp (3 : ℝ)
          clear * - ha; linarith
        have hexp := Real.exp_le_exp.mpr hlog_xv_ge3
        rw [Real.exp_log hx_v_pos] at hexp
        clear * - he3 hexp; linarith
      have hxv_le_T : x_v ≤ T := by
        dsimp [x_v]
        have hexp_le1 : 1 / (10 * (R : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; clear * - hR_ge100; linarith
        simpa using Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) hexp_le1
      have hxv_le_T2 : x_v ≤ T ^ (2 : ℕ) := by
        clear * - hxv_le_T hT_gt1; nlinarith
      -- Pointwise lower bound `90 * R ≤ G_v z` on `L_set v`
      let I_v := truncSetUpTo x_v x_v
      let W_v := W x_v
      have h_card_amp : ((L_set v).card : ℝ) * ((90 * (R : ℝ)) ^ (2 * R)) ≤
          ∑ z ∈ Γ, (dirichletZeroSum I_v W_v α_im (γ_of z)) ^ (2 * R) := by
        have h_pt_Lv : ∀ z ∈ L_set v,
            (90 * (R : ℝ)) ^ (2 * R) ≤ (dirichletZeroSum I_v W_v α_im (γ_of z)) ^ (2 * R) := by
          intro z hz
          rcases Finset.mem_filter.mp hz with ⟨hzΓ, hgt, hfl⟩
          have hYz_pos : 0 < Y z := lt_trans (Real.exp_pos _) hgt
          have hv_le_logY : (v : ℝ) ≤ Real.log (Y z) := by
            have hlog_gt : (V_min : ℝ) < Real.log (Y z) := by
              have := Real.log_lt_log (Real.exp_pos _) hgt
              rwa [Real.log_exp] at this
            have hlog_nn : 0 ≤ Real.log (Y z) :=
              le_of_lt (lt_of_le_of_lt (Nat.cast_nonneg V_min) hlog_gt)
            rw [← hfl]
            exact Nat.floor_le hlog_nn
          have h_yv := hY_pt x_v hxv_ge2 hxv_le_T2 z hzΓ
          have hlog_yv : Real.log (Y z) ≤ Real.log T / Real.log x_v +
              dirichletZeroSum I_v W_v α_im (γ_of z) := by
            have := Real.log_le_log hYz_pos h_yv
            rwa [Real.log_exp] at this
          have h_div_eq : Real.log T / Real.log x_v = 10 * (R : ℝ) := by
            rw [hlog_xv_eq, div_div_cancel₀ (ne_of_gt hlogT_pos)]
          have h90 : 90 * (R : ℝ) ≤ dirichletZeroSum I_v W_v α_im (γ_of z) := by
            linarith [h100R_le_v, hv_le_logY, hlog_yv, h_div_eq]
          exact pow_le_pow_left₀ (by positivity) h90 (2 * R)
        calc
          ((L_set v).card : ℝ) * ((90 * (R : ℝ)) ^ (2 * R))
            = ∑ _z ∈ L_set v, ((90 * (R : ℝ)) ^ (2 * R)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ z ∈ L_set v, (dirichletZeroSum I_v W_v α_im (γ_of z)) ^ (2 * R) :=
              Finset.sum_le_sum h_pt_Lv
          _ ≤ ∑ z ∈ Γ, (dirichletZeroSum I_v W_v α_im (γ_of z)) ^ (2 * R) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Γ) fun _ _ _ => by
                rw [pow_mul]; exact pow_nonneg (sq_nonneg _) R
      -- Apply `single_trunc_even_moment_le` at `X = x_v` and `2 * R`!
      have h_xv_2R : x_v ^ (2 * R) = T ^ (1 / 5 : ℝ) := by
        dsimp [x_v]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hT_pos)]
        refine congrArg (T ^ ·) ?_
        push_cast; field_simp [ne_of_gt hR_pos]; ring
      have h_pv_mert : ∑ p ∈ primeSetUpTo x_v, (1 / (p : ℝ)) ≤ (6 / 5 : ℝ) * u := by
        have hm := (abs_le.mp (hmert x_v hxv_ge2)).2
        have hlogx_pos : 0 < Real.log x_v := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hlog_xv_ge3
        have hloglog_le : Real.log (Real.log x_v) ≤ u :=
          Real.log_le_log hlogx_pos (Real.log_le_log hx_v_pos hxv_le_T)
        have herr : C_M / Real.log x_v ≤ C_M :=
          div_le_self hCM_nn (le_trans (by norm_num : (1 : ℝ) ≤ 3) hlog_xv_ge3)
        have hM0 : M₀ ≤ |M₀| := le_abs_self M₀
        have hM0_nn : 0 ≤ |M₀| := abs_nonneg M₀
        clear * - hm hloglog_le herr hM0 hM0_nn hu_mert hCM_nn; linarith
      have h_mom_tot := single_trunc_even_moment_le (L := x_v) Γ γ_of R hT_gt1 hx_v_pos (le_of_lt hu_pos)
        hCL_nn hα h_xv_2R W_v (hW01 x_v hxv_ge2) (hW_sq x_v hxv_ge2) h_pv_mert h_landau
      -- Divide by `(90 * R)^{2R}`: all three pieces bounded by `|Γ| * exp(-(300m + 13) * R)`!
      let E_decay := Real.exp (-(300 * (m : ℝ) + 13) * (R : ℝ))
      have hE_eq_pow : E_decay = (Real.exp (-(300 * (m : ℝ) + 13))) ^ R := by
        dsimp [E_decay]
        rw [← Real.exp_nat_mul]
        exact congrArg Real.exp (by ring)
      have hu_div_R : u / (R : ℝ) ≤ Real.exp (-(300 * (m : ℝ) + 13)) := by
        rw [div_le_iff₀ hR_pos, Real.exp_neg]
        exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr (by clear * - hR_ge_exp_u; linarith)
      have h90R_pos : 0 < (90 * (R : ℝ)) ^ (2 * R) := by positivity
      have h_piece1 : ((4 : ℝ) ^ R * ((R : ℝ) ^ R * (((6 / 5 : ℝ) * u) ^ R))) /
          ((90 * (R : ℝ)) ^ (2 * R)) ≤ E_decay := by
        rw [hE_eq_pow, pow_mul (90 * (R : ℝ)) 2 R, ← mul_pow, ← mul_pow, ← div_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ R
        have hrw : (4 * ((R : ℝ) * ((6 / 5 : ℝ) * u))) / ((90 * (R : ℝ)) ^ (2 : ℕ)) =
            (24 / 40500 : ℝ) * (u / (R : ℝ)) := by
          field_simp [ne_of_gt hR_pos]; ring
        rw [hrw]
        calc
          (24 / 40500 : ℝ) * (u / (R : ℝ)) ≤ 1 * (u / (R : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ ≤ Real.exp (-(300 * (m : ℝ) + 13)) := by rw [one_mul]; exact hu_div_R
      have h_piece2 : ((4 : ℝ) ^ R * (u ^ (2 * R))) / ((90 * (R : ℝ)) ^ (2 * R)) ≤ E_decay := by
        rw [hE_eq_pow, pow_mul u 2 R, pow_mul (90 * (R : ℝ)) 2 R, ← mul_pow, ← div_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ R
        have hrw : (4 * u ^ (2 : ℕ)) / ((90 * (R : ℝ)) ^ (2 : ℕ)) =
            (4 / 8100 : ℝ) * ((u / (R : ℝ)) ^ (2 : ℕ)) := by
          field_simp [ne_of_gt hR_pos]; ring
        have h_uR_le1 : u / (R : ℝ) ≤ 1 := (div_le_one hR_pos).mpr hu_le_R
        rw [hrw]
        calc
          (4 / 8100 : ℝ) * ((u / (R : ℝ)) ^ (2 : ℕ)) ≤ 1 * (u / (R : ℝ)) := by
            have hd_nn : 0 ≤ u / (R : ℝ) := div_nonneg (le_of_lt hu_pos) (le_of_lt hR_pos)
            clear * - h_uR_le1 hd_nn; nlinarith
          _ ≤ Real.exp (-(300 * (m : ℝ) + 13)) := by rw [one_mul]; exact hu_div_R
      have h_inv_90R : ((90 * (R : ℝ)) ^ (2 * R))⁻¹ ≤ E_decay := by
        rw [hE_eq_pow]
        have h_base : Real.exp (300 * (m : ℝ) + 13) ≤ (90 * (R : ℝ)) ^ (2 : ℕ) := by
          have he_pos : 0 < Real.exp (300 * (m : ℝ) + 13) := Real.exp_pos _
          clear * - hR_ge_exp_u hu_ge1000 hR_ge100 he_pos; nlinarith
        have h_pow : (Real.exp (300 * (m : ℝ) + 13)) ^ R ≤ (90 * (R : ℝ)) ^ (2 * R) := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h_base R
        have h_inv := inv_anti₀ (by positivity) h_pow
        have hrhs : ((Real.exp (300 * (m : ℝ) + 13)) ^ R)⁻¹ =
            (Real.exp (-(300 * (m : ℝ) + 13))) ^ R := by
          rw [← inv_pow, ← Real.exp_neg]
        rwa [hrhs] at h_inv
      have hLv_card : ((L_set v).card : ℝ) ≤ 3 * (Γ.card : ℝ) * E_decay := by
        have h_tot : ((L_set v).card : ℝ) * ((90 * (R : ℝ)) ^ (2 * R)) ≤
            (Γ.card : ℝ) * (((4 : ℝ) ^ R) * ((R : ℝ) ^ R * (((6 / 5 : ℝ) * u) ^ R) + u ^ (2 * R))) +
            (Γ.card : ℝ) :=
          le_trans h_card_amp (le_trans h_mom_tot (add_le_add le_rfl h_landau_le_card))
        have h_div := (le_div_iff₀ h90R_pos).mpr h_tot
        calc
          ((L_set v).card : ℝ)
            ≤ ((Γ.card : ℝ) * (((4 : ℝ) ^ R) * ((R : ℝ) ^ R * (((6 / 5 : ℝ) * u) ^ R) + u ^ (2 * R))) +
                (Γ.card : ℝ)) / ((90 * (R : ℝ)) ^ (2 * R)) := h_div
          _ = (Γ.card : ℝ) *
                ((((4 : ℝ) ^ R * ((R : ℝ) ^ R * (((6 / 5 : ℝ) * u) ^ R))) / ((90 * (R : ℝ)) ^ (2 * R))) +
                 (((4 : ℝ) ^ R * (u ^ (2 * R))) / ((90 * (R : ℝ)) ^ (2 * R))) +
                 ((90 * (R : ℝ)) ^ (2 * R))⁻¹) := by ring
          _ ≤ (Γ.card : ℝ) * (E_decay + E_decay + E_decay) :=
              mul_le_mul_of_nonneg_left (add_le_add (add_le_add h_piece1 h_piece2) h_inv_90R)
                (Nat.cast_nonneg _)
          _ = 3 * (Γ.card : ℝ) * E_decay := by ring
      -- Multiply by `exp(2m * (v + 1))` and use `2m(v+1) - (300m+13)R ≤ -13R ≤ -2u`!
      have hY_on_Lv : ∀ z ∈ L_set v, (Y z) ^ (2 * m) ≤ Real.exp (2 * (m : ℝ) * ((v : ℝ) + 1)) := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzΓ, hgt, hfl⟩
        have hYz_pos : 0 < Y z := lt_trans (Real.exp_pos _) hgt
        have hlog_lt : Real.log (Y z) < (v : ℝ) + 1 := by
          rw [← hfl]; exact Nat.lt_floor_add_one (Real.log (Y z))
        have hY_le_ev : Y z ≤ Real.exp ((v : ℝ) + 1) := by
          rw [← Real.exp_log hYz_pos]
          exact Real.exp_le_exp.mpr (le_of_lt hlog_lt)
        calc
          (Y z) ^ (2 * m) ≤ (Real.exp ((v : ℝ) + 1)) ^ (2 * m) :=
            pow_le_pow_left₀ (hY_nn z hzΓ) hY_le_ev (2 * m)
          _ = Real.exp (2 * (m : ℝ) * ((v : ℝ) + 1)) := by
              rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by push_cast; ring)
      have hexp_prod : E_decay * Real.exp (2 * (m : ℝ) * ((v : ℝ) + 1)) ≤
          ((Real.log T) ^ (2 : ℕ))⁻¹ := by
        dsimp [E_decay]
        rw [← Real.exp_add]
        have h_exp_le : -(300 * (m : ℝ) + 13) * (R : ℝ) + 2 * (m : ℝ) * ((v : ℝ) + 1) ≤ -2 * u := by
          have hv1 : (v : ℝ) + 1 ≤ 102 * (R : ℝ) := by
            clear * - hv_le_101R hR_ge100; linarith
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          clear * - hv1 hm_nn hu_le_R; nlinarith
        calc
          Real.exp (-(300 * (m : ℝ) + 13) * (R : ℝ) + 2 * (m : ℝ) * ((v : ℝ) + 1))
            ≤ Real.exp (-2 * u) := Real.exp_le_exp.mpr h_exp_le
          _ = ((Real.log T) ^ (2 : ℕ))⁻¹ := by
              rw [hlogT_eq_exp, ← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_neg]
              exact congrArg Real.exp (by ring)
      calc
        ∑ z ∈ L_set v, (Y z) ^ (2 * m)
          ≤ ∑ _z ∈ L_set v, Real.exp (2 * (m : ℝ) * ((v : ℝ) + 1)) := Finset.sum_le_sum hY_on_Lv
        _ = ((L_set v).card : ℝ) * Real.exp (2 * (m : ℝ) * ((v : ℝ) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * (Γ.card : ℝ) * E_decay) * Real.exp (2 * (m : ℝ) * ((v : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hLv_card (le_of_lt (Real.exp_pos _))
        _ = 3 * (Γ.card : ℝ) * (E_decay * Real.exp (2 * (m : ℝ) * ((v : ℝ) + 1))) := by ring
        _ ≤ 3 * (Γ.card : ℝ) * (((Real.log T) ^ (2 : ℕ))⁻¹) :=
            mul_le_mul_of_nonneg_left hexp_prod (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    -- 2e. Sum over `v ∈ Finset.Ico V_min V_max` and combine with `Γ_low`!
    have h_high_sum : ∑ z ∈ (Finset.Ico V_min V_max).biUnion L_set, (A z) ^ (2 * (m : ℝ)) ≤
        9 * (B₀ ^ (2 * m)) * (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m)) := by
      have h_Vmax_le : ((Finset.Ico V_min V_max).card : ℝ) ≤ 3 * Real.log T := by
        have hc : (Finset.Ico V_min V_max).card ≤ V_max := by
          rw [Nat.card_Ico]; exact Nat.sub_le V_max V_min
        have hVm_real : (V_max : ℝ) ≤ 2 * Real.log T + 2 := by
          dsimp [V_max]; push_cast
          linarith [Nat.floor_le (by positivity : 0 ≤ 2 * Real.log T + 1)]
        calc
          ((Finset.Ico V_min V_max).card : ℝ) ≤ (V_max : ℝ) := Nat.cast_le.mpr hc
          _ ≤ 2 * Real.log T + 2 := hVm_real
          _ ≤ 3 * Real.log T := by linarith [hlogT_gt2]
      have h_Y_high : ∑ z ∈ (Finset.Ico V_min V_max).biUnion L_set, (Y z) ^ (2 * m) ≤
          9 * (Γ.card : ℝ) := by
        calc
          ∑ z ∈ (Finset.Ico V_min V_max).biUnion L_set, (Y z) ^ (2 * m)
            ≤ ∑ v ∈ Finset.Ico V_min V_max, ∑ z ∈ L_set v, (Y z) ^ (2 * m) :=
              sum_biUnion_le_of_nonneg (fun _ _ z hz =>
                pow_nonneg (hY_nn z (Finset.mem_filter.mp hz).1) _)
          _ ≤ ∑ _v ∈ Finset.Ico V_min V_max, 3 * (Γ.card : ℝ) * (((Real.log T) ^ (2 : ℕ))⁻¹) :=
              Finset.sum_le_sum h_each_v
          _ = ((Finset.Ico V_min V_max).card : ℝ) *
                (3 * (Γ.card : ℝ) * (((Real.log T) ^ (2 : ℕ))⁻¹)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (3 * Real.log T) * (3 * (Γ.card : ℝ) * (((Real.log T) ^ (2 : ℕ))⁻¹)) :=
              mul_le_mul_of_nonneg_right h_Vmax_le
                (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
                  (inv_nonneg.mpr (sq_nonneg _)))
          _ = (9 * (Γ.card : ℝ)) * (Real.log T / ((Real.log T) ^ (2 : ℕ))) := by ring
          _ ≤ (9 * (Γ.card : ℝ)) * 1 := by
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
              rw [div_le_one (sq_pos_of_pos hlogT_pos)]
              clear * - hlogT_gt1; nlinarith
          _ = 9 * (Γ.card : ℝ) := mul_one _
      have h_pt_A : ∀ z ∈ (Finset.Ico V_min V_max).biUnion L_set,
          (A z) ^ (2 * (m : ℝ)) =
            (B₀ ^ (2 * m)) * ((Real.log T) ^ (2 * m)) * ((Y z) ^ (2 * m)) := by
        intro z hz
        rcases Finset.mem_biUnion.mp hz with ⟨v, _, hzv⟩
        have hzΓ := (Finset.mem_filter.mp hzv).1
        rw [h_rpow_2m (A z) (hA_nn z hzΓ), hA_eq z, mul_pow, mul_pow]
      have h_exp_le : (Real.log T) ^ (2 * m) ≤ (Real.log T) ^ (milinovichExp m) := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (le_of_lt hlogT_gt1)
        unfold milinovichExp; push_cast
        have : (0 : ℝ) ≤ 2 * (m : ℝ) * (Real.exp (300 * (m : ℝ) + 20) + 1) := by positivity
        linarith
      rw [Finset.sum_congr rfl h_pt_A, ← Finset.mul_sum]
      calc
        (B₀ ^ (2 * m)) * ((Real.log T) ^ (2 * m)) *
            ∑ z ∈ (Finset.Ico V_min V_max).biUnion L_set, (Y z) ^ (2 * m)
          ≤ (B₀ ^ (2 * m)) * ((Real.log T) ^ (milinovichExp m)) * (9 * (Γ.card : ℝ)) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left h_exp_le (by positivity)
            · exact h_Y_high
            · exact Finset.sum_nonneg fun z hz => by
                rcases Finset.mem_biUnion.mp hz with ⟨v, _, hzv⟩
                exact pow_nonneg (hY_nn z (Finset.mem_filter.mp hzv).1) _
            · positivity
        _ = 9 * (B₀ ^ (2 * m)) * (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m)) := by ring
    have h_C_ge : 10 * (B₀ ^ (2 * m)) ≤ milinovichEngineConst T_lit M₀ C_M C_landau c_rvM B₀ m := by
      unfold milinovichEngineConst
      exact le_trans (by linarith) (le_max_right _ _)
    have h_nn_union : ∀ z ∈ Γ_low ∪ (Finset.Ico V_min V_max).biUnion L_set,
        0 ≤ (A z) ^ (2 * (m : ℝ)) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hlo | hhi
      · exact Real.rpow_nonneg (hA_nn z (Finset.mem_filter.mp hlo).1) _
      · rcases Finset.mem_biUnion.mp hhi with ⟨_, _, hzv⟩
        exact Real.rpow_nonneg (hA_nn z (Finset.mem_filter.mp hzv).1) _
    calc
      ∑ z ∈ Γ, (A z) ^ (2 * (m : ℝ))
        ≤ ∑ z ∈ Γ_low ∪ (Finset.Ico V_min V_max).biUnion L_set, (A z) ^ (2 * (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg h_cov fun z hz _ => h_nn_union z hz
      _ ≤ (∑ z ∈ Γ_low, (A z) ^ (2 * (m : ℝ))) +
            ∑ z ∈ (Finset.Ico V_min V_max).biUnion L_set, (A z) ^ (2 * (m : ℝ)) :=
          sum_union_le_of_nonneg
            (fun z hz => h_nn_union z (Finset.mem_union_left _ hz))
            (fun z hz => h_nn_union z (Finset.mem_union_right _ hz))
      _ ≤ 10 * (B₀ ^ (2 * m)) * (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m)) := by
          linarith [h_low_sum, h_high_sum]
      _ ≤ milinovichEngineConst T_lit M₀ C_M C_landau c_rvM B₀ m *
            (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (le_of_lt hlogT_pos) _)
          exact mul_le_mul_of_nonneg_right h_C_ge (Nat.cast_nonneg _)
  · -- Case 1: Bounded `T` (`T_lit ≤ T < T_m`)!
    have hT_le_Tm : T ≤ T_m := le_of_not_ge hT_large
    have hlogT_le_Tm : Real.log T ≤ Real.log T_m := Real.log_le_log hT_pos hT_le_Tm
    have hlogTm_pos : 0 < Real.log T_m := lt_of_lt_of_le hlogT_pos hlogT_le_Tm
    have h_pt_small : ∀ z ∈ Γ, (A z) ^ (2 * (m : ℝ)) ≤
        (B₀ * Real.log T_m * Real.exp (2 * Real.log T_m + 1)) ^ (2 * m) := by
      intro z hz
      rw [h_rpow_2m (A z) (hA_nn z hz)]
      refine pow_le_pow_left₀ (hA_nn z hz) ?_ (2 * m)
      rw [hA_eq z]
      have h1 : B₀ * Real.log T ≤ B₀ * Real.log T_m :=
        mul_le_mul_of_nonneg_left hlogT_le_Tm (by linarith)
      have h2 : Y z ≤ Real.exp (2 * Real.log T_m + 1) :=
        le_trans (hY_cap z hz) (Real.exp_le_exp.mpr (by linarith))
      exact mul_le_mul h1 h2 (hY_nn z hz) (mul_nonneg (by linarith) (le_of_lt hlogTm_pos))
    have h_C_ge : (B₀ * Real.log T_m * Real.exp (2 * Real.log T_m + 1)) ^ (2 * m) ≤
        milinovichEngineConst T_lit M₀ C_M C_landau c_rvM B₀ m := by
      unfold milinovichEngineConst
      exact le_trans (by linarith) (le_max_left _ _)
    calc
      ∑ z ∈ Γ, (A z) ^ (2 * (m : ℝ))
        ≤ ∑ _z ∈ Γ, (B₀ * Real.log T_m * Real.exp (2 * Real.log T_m + 1)) ^ (2 * m) :=
          Finset.sum_le_sum h_pt_small
      _ = ((B₀ * Real.log T_m * Real.exp (2 * Real.log T_m + 1)) ^ (2 * m)) * (Γ.card : ℝ) * 1 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ milinovichEngineConst T_lit M₀ C_M C_landau c_rvM B₀ m *
            (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right h_C_ge (Nat.cast_nonneg _))
            hLE_ge1 zero_le_one ?_
          exact mul_nonneg
            (le_trans zero_le_one (one_le_milinovichEngineConst T_lit M₀ C_M C_landau c_rvM hB₀ m))
            (Nat.cast_nonneg _)

lemma sqTail_filter_self_empty {x : ℝ} (hx2 : 2 ≤ x) (f : ℕ → ℝ) :
    |(∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter
        (fun n : ℕ => ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ x < (p : ℝ)), f n)| ≤ 0 := by
  have hempty : (Finset.Icc 2 ⌊x⌋₊).filter
      (fun n : ℕ => ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ x < (p : ℝ)) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun n hn => ?_
    rintro ⟨p, hp, rfl, hpgt⟩
    have hnx : ((p ^ 2 : ℕ) : ℝ) ≤ x :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le (by linarith))
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_le_p2 : (p : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
    linarith
  rw [hempty, Finset.sum_empty, abs_zero]

/-- Common implied constant `milinovichConst` serving **both** `milinovich_deriv_nat` and
`milinovich_shifted_nat` across all `α` with `‖α‖ ≤ (log T)⁻¹`. -/
def milinovichConst (T_lit M₀ C_M C_landau c_rvM C_had C_lem1 C_harper C_chi : ℝ)
    (m : ℕ) : ℝ :=
  let B₀ := Real.exp (C_had + C_lem1 + C_harper + 3 + Real.log 2)
  (C_chi ^ (2 * (m : ℝ))) * milinovichEngineConst T_lit M₀ C_M C_landau c_rvM B₀ m

theorem one_le_milinovichConst
    (T_lit M₀ C_M C_landau c_rvM : ℝ)
    {C_had C_lem1 C_harper C_chi : ℝ}
    (hChad : 0 ≤ C_had) (hClem1 : 0 ≤ C_lem1) (hCharp : 0 ≤ C_harper)
    (hCchi : 1 ≤ C_chi) (m : ℕ) :
    1 ≤ milinovichConst T_lit M₀ C_M C_landau c_rvM C_had C_lem1 C_harper C_chi m := by
  unfold milinovichConst
  have hB₀ : 1 ≤ Real.exp (C_had + C_lem1 + C_harper + 3 + Real.log 2) :=
    Real.one_le_exp (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
  have h1 : 1 ≤ C_chi ^ (2 * (m : ℝ)) := Real.one_le_rpow hCchi (by positivity)
  have h2 := one_le_milinovichEngineConst T_lit M₀ C_M C_landau c_rvM hB₀ m
  nlinarith

/-- **Elimination of `milinovich_deriv_nat` via Soundararajan's Level-Set Method**:
Proves the positive-integer (`m : ℕ`, `1 ≤ m`) discrete derivative moment bound directly from
Soundararajan's log-derivative inputs, Gonek–Landau, Riemann–von Mangoldt, and Mertens. -/
theorem milinovich_deriv_from_soundararajan
    {zeroAt : ℕ → ℂ} {countUpTo : ℝ → ℕ}
    {T_lit c_rvM M₀ C_M C_landau C_had C_lem1 C_harper C_chi : ℝ}
    (hT_lit : Real.exp (Real.exp 1) < T_lit)
    (hc_rvM : 0 < c_rvM) (hC_M : 0 ≤ C_M) (hC_landau : 0 ≤ C_landau)
    (hC_had : 0 ≤ C_had) (hC_lem1 : 0 ≤ C_lem1) (hC_harper : 0 ≤ C_harper)
    (hC_chi : 1 ≤ C_chi)
    (h_spec : ∀ idx : ℕ, IsNontrivialZetaZero (zeroAt idx))
    (h_rvm_dyad : ∀ T : ℝ, T_lit ≤ T →
      c_rvM * T * Real.log T ≤ ((countUpTo (2 * T) - countUpTo T : ℕ) : ℝ))
    (hmert : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ primeSetUpTo x, (1 / (p : ℝ))) - (Real.log (Real.log x) + M₀)| ≤ C_M / Real.log x)
    (h_landau : RiemannZetaZerosOnLine → ∀ T : ℝ, T_lit ≤ T →
      ∀ a b : ℕ, 0 < b → b < a →
        ∃ Λ_ab : ℝ, 0 ≤ Λ_ab ∧
          ∀ θ_shift : ℝ, 0 ≤ Real.cos θ_shift →
            (∑ idx ∈ Finset.Ico (countUpTo T) (countUpTo (2 * T)),
              Real.cos ((zeroAt idx).im * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
              -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((a : ℝ) / (b : ℝ))) * Real.cos θ_shift +
                C_landau * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ))
    (h_sound : RiemannZetaZerosOnLine → ∀ T : ℝ, T_lit ≤ T →
      ∀ idx ∈ Finset.Ico (countUpTo T) (countUpTo (2 * T)),
      ∀ x : ℝ, 2 ≤ x → x ≤ T ^ (2 : ℕ) →
        ∃ F_tilde : ℝ, 0 ≤ F_tilde ∧
          (∀ (_ : deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * ((zeroAt idx).im : ℂ)) ≠ 0),
            Real.log ‖deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * ((zeroAt idx).im : ℂ))‖ ≤
              Real.log ‖riemannZeta (((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + Complex.I * ((zeroAt idx).im : ℂ))‖ +
              Real.log (Real.log x) - (1 / 2 : ℝ) * (Real.log x)⁻¹ * F_tilde +
              (1 / 2 : ℝ) * (Real.log T / Real.log x) + C_had) ∧
          (∀ (_ : deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * ((zeroAt idx).im : ℂ)) ≠ 0),
            Real.log ‖riemannZeta (((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + Complex.I * ((zeroAt idx).im : ℂ))‖ ≤
              (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
                ((ArithmeticFunction.vonMangoldt n : ℝ) /
                  (((n : ℝ) ^ ((1 / 2 : ℝ) + (Real.log x)⁻¹)) * Real.log (n : ℝ))) *
                  (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos ((zeroAt idx).im * Real.log (n : ℝ))) +
              (Real.exp (-1 : ℝ) - 1) * (F_tilde / Real.log x) +
              (1 / 2 : ℝ) * (Real.log T / Real.log x) + C_lem1)) :
    RiemannZetaZerosOnLine → ∀ m : ℕ, 1 ≤ m → ∀ T : ℝ, T_lit ≤ T →
      ∑ idx ∈ Finset.Ico (countUpTo T) (countUpTo (2 * T)),
        ‖deriv riemannZeta (zeroAt idx)‖ ^ (2 * (m : ℝ)) ≤
        milinovichConst T_lit M₀ C_M C_landau c_rvM C_had C_lem1 C_harper C_chi m *
          (((Finset.Ico (countUpTo T) (countUpTo (2 * T))).card : ℝ)) *
          ((Real.log T) ^ (milinovichExp m)) := by
  intro h_rh m hm T hT
  have h_crit : ∀ idx : ℕ, (zeroAt idx).re = 1 / 2 := fun idx => by
    rcases h_spec idx with ⟨hz, htriv, h1⟩
    exact h_rh _ hz htriv h1
  let Γ := Finset.Ico (countUpTo T) (countUpTo (2 * T))
  let B₀ := Real.exp (C_had + C_lem1 + C_harper + 3 + Real.log 2)
  have hB₀ : 1 ≤ B₀ :=
    Real.one_le_exp (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
  have hT_gt_e : Real.exp 1 < T := lt_of_lt_of_le
    (lt_trans (Real.exp_lt_exp.mpr (by linarith [Real.exp_one_gt_two])) hT_lit) hT
  have hT_gt1 : 1 < T := lt_trans (by linarith [Real.exp_one_gt_two]) hT_gt_e
  have h_card : (Γ.card : ℝ) = ((countUpTo (2 * T) - countUpTo T : ℕ) : ℝ) := by
    simp [Γ, Nat.card_Ico]
  have h_rvm : c_rvM * T * Real.log T ≤ (Γ.card : ℝ) := by rw [h_card]; exact h_rvm_dyad T hT
  have h_eng := soundararajan_level_set_moment_engine Γ (fun idx => (zeroAt idx).im)
    (α_im := 0) (B₀ := B₀) m hm hT_lit hT hB₀ hC_landau hC_M hc_rvM
    (by simp [inv_nonneg.mpr (le_of_lt (Real.log_pos hT_gt1))]) h_rvm
    (fun idx => ‖deriv riemannZeta (zeroAt idx)‖) (fun _ _ => norm_nonneg _)
    (fun x n => dirichletWeight x x n)
    (fun x hx2 n => dirichletWeight_bounds (by linarith) n)
    (fun x hx2 p hp => dirichletWeight_prime_sq_le_half (by linarith) hp)
    (fun x hx2 hxT2 idx hidx => by
      have h_re_im : zeroAt idx = (1 / 2 : ℂ) + Complex.I * ((zeroAt idx).im : ℂ) :=
        complex_eq_half_add_I_im (h_crit idx)
      obtain ⟨F_t, hF_nn, h35, h37⟩ := h_sound h_rh T hT idx hidx x hx2 hxT2
      have hp31 := proposition_3_1_from_soundararajan (L := x) (C_harperSq := 0)
        hT_gt_e hx2 hxT2 hF_nn h35 h37 (sqTail_filter_self_empty hx2 _)
        (k := (1 / 2 : ℝ)) (by norm_num)
      rw [← h_re_im] at hp31
      have h2k : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h2k, Real.rpow_one, Real.rpow_one, one_mul, one_mul, one_mul] at hp31
      have h_trunc_eq : (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (dirichletWeight x x n / Real.sqrt (n : ℝ)) *
            Real.cos ((zeroAt idx).im * Real.log (n : ℝ))) =
          dirichletZeroSum (truncSetUpTo x x) (dirichletWeight x x) 0
            ((zeroAt idx).im) := by
        unfold dirichletZeroSum truncSetUpTo
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hsup : IsTruncSupport x n
        · simp [hsup]
        · have hw0 : dirichletWeight x x n = 0 := by
            unfold dirichletWeight vonMangoldtTrunc; simp [hsup]
          simp [hsup, hw0]
      rw [h_trunc_eq] at hp31
      have hB_le : Real.exp (C_had + C_lem1 + 0 + 3 + Real.log 2) ≤ B₀ :=
        Real.exp_le_exp.mpr (by linarith)
      exact le_trans hp31 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB_le (le_of_lt (Real.log_pos hT_gt1)))
          (le_of_lt (Real.exp_pos _)))
        (le_of_lt (Real.exp_pos _))))
    hmert
    (h_landau h_rh T hT)
  have hchi_ge1 : 1 ≤ C_chi ^ (2 * (m : ℝ)) := Real.one_le_rpow hC_chi (by positivity)
  have hEm_nn := milinovichExp_nonneg m
  have hLE_nn : 0 ≤ (Real.log T) ^ (milinovichExp m) :=
    Real.rpow_nonneg (le_of_lt (Real.log_pos hT_gt1)) _
  have hEng_nn : 0 ≤ milinovichEngineConst T_lit M₀ C_M C_landau c_rvM B₀ m :=
    le_trans zero_le_one (one_le_milinovichEngineConst T_lit M₀ C_M C_landau c_rvM hB₀ m)
  calc
    ∑ idx ∈ Γ, ‖deriv riemannZeta (zeroAt idx)‖ ^ (2 * (m : ℝ))
      ≤ 1 * (milinovichEngineConst T_lit M₀ C_M C_landau c_rvM B₀ m *
          (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m))) := by
        rw [one_mul]; exact h_eng
    _ ≤ (C_chi ^ (2 * (m : ℝ))) * (milinovichEngineConst T_lit M₀ C_M C_landau c_rvM B₀ m *
          (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m))) :=
        mul_le_mul_of_nonneg_right hchi_ge1 (by positivity)
    _ = milinovichConst T_lit M₀ C_M C_landau c_rvM C_had C_lem1 C_harper C_chi m *
          (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m)) := by
        unfold milinovichConst; dsimp only [B₀]; ring

/-- **Elimination of `milinovich_shifted_nat` via Soundararajan's Level-Set Method & `χ`-Symmetry**:
Proves the shifted positive-integer (`m : ℕ`, `1 ≤ m`) discrete moment bound uniformly across
`‖α‖ ≤ (log T)⁻¹` directly from Harper's shifted-log inputs (`0 ≤ α.re`), functional-equation
`χ`-reflection (`α.re < 0`), Gonek–Landau, Riemann–von Mangoldt, and Mertens. -/
theorem milinovich_shifted_from_harper
    {zeroAt : ℕ → ℂ} {countUpTo : ℝ → ℕ}
    {T_lit c_rvM M₀ C_M C_landau C_had C_lem1 C_harper C_chi : ℝ}
    (hT_lit : Real.exp (Real.exp 1) < T_lit)
    (hc_rvM : 0 < c_rvM) (hC_M : 0 ≤ C_M) (hC_landau : 0 ≤ C_landau)
    (hC_had : 0 ≤ C_had) (hC_lem1 : 0 ≤ C_lem1) (hC_harper : 0 ≤ C_harper)
    (hC_chi : 1 ≤ C_chi)
    (h_spec : ∀ idx : ℕ, IsNontrivialZetaZero (zeroAt idx))
    (h_count_iff : ∀ T : ℝ, 0 < T → ∀ idx : ℕ, idx < countUpTo T ↔ (zeroAt idx).im ≤ T)
    (h_rvm_dyad : ∀ T : ℝ, T_lit ≤ T →
      c_rvM * T * Real.log T ≤ ((countUpTo (2 * T) - countUpTo T : ℕ) : ℝ))
    (hmert : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ primeSetUpTo x, (1 / (p : ℝ))) - (Real.log (Real.log x) + M₀)| ≤ C_M / Real.log x)
    (h_landau : RiemannZetaZerosOnLine → ∀ T : ℝ, T_lit ≤ T →
      ∀ a b : ℕ, 0 < b → b < a →
        ∃ Λ_ab : ℝ, 0 ≤ Λ_ab ∧
          ∀ θ_shift : ℝ, 0 ≤ Real.cos θ_shift →
            (∑ idx ∈ Finset.Ico (countUpTo T) (countUpTo (2 * T)),
              Real.cos ((zeroAt idx).im * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
              -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((a : ℝ) / (b : ℝ))) * Real.cos θ_shift +
                C_landau * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ))
    (h_harper : RiemannZetaZerosOnLine → ∀ T : ℝ, T_lit ≤ T →
      ∀ idx ∈ Finset.Ico (countUpTo T) (countUpTo (2 * T)),
      ∀ x : ℝ, 2 ≤ x → x ≤ T ^ (2 : ℕ) →
      ∀ α : ℂ, 0 ≤ α.re → ‖α‖ ≤ (Real.log T)⁻¹ →
        ∀ (_ : riemannZeta (((1 / 2 : ℂ) + Complex.I * ((zeroAt idx).im : ℂ)) + α) ≠ 0),
          Real.log ‖riemannZeta (((1 / 2 : ℂ) + Complex.I * ((zeroAt idx).im : ℂ)) + α)‖ ≤
            (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
              ((ArithmeticFunction.vonMangoldt n : ℝ) /
                (((n : ℝ) ^ ((1 / 2 : ℝ) + (Real.log x)⁻¹ + α.re)) * Real.log (n : ℝ))) *
                (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (((zeroAt idx).im + α.im) * Real.log (n : ℝ))) +
            (Real.log T / Real.log x) + C_harper)
    (h_chi_symm : ∀ T : ℝ, T_lit ≤ T →
      ∀ γ : ℝ, T < γ → γ ≤ 2 * T →
      ∀ α : ℂ, ‖α‖ ≤ (Real.log T)⁻¹ → α.re < 0 →
        ‖riemannZeta (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) + α)‖ ≤
          C_chi * ‖riemannZeta (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) - starRingEnd ℂ α)‖) :
    RiemannZetaZerosOnLine → ∀ m : ℕ, 1 ≤ m → ∀ T : ℝ, T_lit ≤ T →
      ∀ α : ℂ, ‖α‖ ≤ (Real.log T)⁻¹ →
        ∑ idx ∈ Finset.Ico (countUpTo T) (countUpTo (2 * T)),
          ‖riemannZeta (zeroAt idx + α)‖ ^ (2 * (m : ℝ)) ≤
          milinovichConst T_lit M₀ C_M C_landau c_rvM C_had C_lem1 C_harper C_chi m *
            (((Finset.Ico (countUpTo T) (countUpTo (2 * T))).card : ℝ)) *
            ((Real.log T) ^ (milinovichExp m)) := by
  intro h_rh m hm T hT
  have h_crit : ∀ idx : ℕ, (zeroAt idx).re = 1 / 2 := fun idx => by
    rcases h_spec idx with ⟨hz, htriv, h1⟩
    exact h_rh _ hz htriv h1
  let Γ := Finset.Ico (countUpTo T) (countUpTo (2 * T))
  let B₀ := Real.exp (C_had + C_lem1 + C_harper + 3 + Real.log 2)
  have hB₀ : 1 ≤ B₀ :=
    Real.one_le_exp (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
  have hT_gt_e : Real.exp 1 < T := lt_of_lt_of_le
    (lt_trans (Real.exp_lt_exp.mpr (by linarith [Real.exp_one_gt_two])) hT_lit) hT
  have hT_gt1 : 1 < T := lt_trans (by linarith [Real.exp_one_gt_two]) hT_gt_e
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  have hlogT_gt1 : 1 < Real.log T := (Real.lt_log_iff_exp_lt hT_pos).mpr hT_gt_e
  have h_card : (Γ.card : ℝ) = ((countUpTo (2 * T) - countUpTo T : ℕ) : ℝ) := by
    simp [Γ, Nat.card_Ico]
  have h_rvm : c_rvM * T * Real.log T ≤ (Γ.card : ℝ) := by rw [h_card]; exact h_rvm_dyad T hT
  -- First prove the bound for `0 ≤ α.re` via `soundararajan_level_set_moment_engine`!
  have h_nonneg_re : ∀ α : ℂ, 0 ≤ α.re → ‖α‖ ≤ (Real.log T)⁻¹ →
      ∑ idx ∈ Γ, ‖riemannZeta (zeroAt idx + α)‖ ^ (2 * (m : ℝ)) ≤
        milinovichEngineConst T_lit M₀ C_M C_landau c_rvM B₀ m *
          (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m)) := by
    intro α hα_re hα_norm
    have hα_im : |α.im| ≤ (Real.log T)⁻¹ := le_trans (Complex.abs_im_le_norm α) hα_norm
    exact soundararajan_level_set_moment_engine Γ (fun idx => (zeroAt idx).im)
      (α_im := α.im) (B₀ := B₀) m hm hT_lit hT hB₀ hC_landau hC_M hc_rvM hα_im h_rvm
      (fun idx => ‖riemannZeta (zeroAt idx + α)‖) (fun _ _ => norm_nonneg _)
      (fun x n => shiftedDirichletWeight x x α.re n)
      (fun x hx2 n => ⟨(shiftedDirichletWeight_bounds (by linarith) hα_re n).1,
        (shiftedDirichletWeight_bounds (by linarith) hα_re n).2.2⟩)
      (fun x hx2 p hp => shiftedDirichletWeight_prime_sq_le_half (by linarith) hα_re hp)
      (fun x hx2 hxT2 idx hidx => by
        have h_re_im : zeroAt idx = (1 / 2 : ℂ) + Complex.I * ((zeroAt idx).im : ℂ) :=
          complex_eq_half_add_I_im (h_crit idx)
        have hh1 := h_harper h_rh T hT idx hidx x hx2 hxT2 α hα_re hα_norm
        have h71 := harper_shifted_zeta_rpow_bound (L := x) (C_harperSq := 0)
          hx2 hα_re hh1 (sqTail_filter_self_empty hx2 _) (k := (1 / 2 : ℝ)) (by norm_num)
        rw [← h_re_im] at h71
        have h2k : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [h2k, Real.rpow_one, one_mul, one_mul, one_mul] at h71
        have h_trunc_eq : (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
            (shiftedDirichletWeight x x α.re n / Real.sqrt (n : ℝ)) *
              Real.cos (((zeroAt idx).im + α.im) * Real.log (n : ℝ))) =
            dirichletZeroSum (truncSetUpTo x x)
              (shiftedDirichletWeight x x α.re) α.im ((zeroAt idx).im) := by
          unfold dirichletZeroSum truncSetUpTo
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hsup : IsTruncSupport x n
          · simp [hsup]
          · have hw0 : shiftedDirichletWeight x x α.re n = 0 := by
              unfold shiftedDirichletWeight dirichletWeight vonMangoldtTrunc; simp [hsup]
            simp [hsup, hw0]
        rw [h_trunc_eq] at h71
        have hB_le : Real.exp (C_harper + 0 + 3) * 1 ≤ B₀ * Real.log T := by
          have h1 : Real.exp (C_harper + 0 + 3) ≤ B₀ :=
            Real.exp_le_exp.mpr (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
          exact mul_le_mul h1 (le_of_lt hlogT_gt1) zero_le_one (by linarith)
        calc
          ‖riemannZeta (zeroAt idx + α)‖
            ≤ (Real.exp (C_harper + 0 + 3) * 1) *
                Real.exp (Real.log T / Real.log x) *
                Real.exp (dirichletZeroSum (truncSetUpTo x x)
                  (shiftedDirichletWeight x x α.re) α.im ((zeroAt idx).im)) := by
              simpa using h71
          _ ≤ (B₀ * Real.log T) *
                Real.exp (Real.log T / Real.log x) *
                Real.exp (dirichletZeroSum (truncSetUpTo x x)
                  (shiftedDirichletWeight x x α.re) α.im ((zeroAt idx).im)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hB_le (le_of_lt (Real.exp_pos _)))
                (le_of_lt (Real.exp_pos _)))
      hmert
      (h_landau h_rh T hT)
  -- Extend to arbitrary `α` (`α.re < 0` via `α' = -starRingEnd ℂ α`)!
  intro α hα_norm
  have hchi_ge1 : 1 ≤ C_chi ^ (2 * (m : ℝ)) := Real.one_le_rpow hC_chi (by positivity)
  have hEng_nn : 0 ≤ milinovichEngineConst T_lit M₀ C_M C_landau c_rvM B₀ m :=
    le_trans zero_le_one (one_le_milinovichEngineConst T_lit M₀ C_M C_landau c_rvM hB₀ m)
  have hLE_nn : 0 ≤ (Real.log T) ^ (milinovichExp m) :=
    Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one hlogT_gt1)) _
  by_cases hα_re : 0 ≤ α.re
  · calc
      ∑ idx ∈ Γ, ‖riemannZeta (zeroAt idx + α)‖ ^ (2 * (m : ℝ))
        ≤ 1 * (milinovichEngineConst T_lit M₀ C_M C_landau c_rvM B₀ m *
            (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m))) := by
          rw [one_mul]; exact h_nonneg_re α hα_re hα_norm
      _ ≤ (C_chi ^ (2 * (m : ℝ))) * (milinovichEngineConst T_lit M₀ C_M C_landau c_rvM B₀ m *
            (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m))) :=
          mul_le_mul_of_nonneg_right hchi_ge1 (by positivity)
      _ = milinovichConst T_lit M₀ C_M C_landau c_rvM C_had C_lem1 C_harper C_chi m *
            (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m)) := by
          unfold milinovichConst; dsimp only [B₀]; ring
  · have hα_neg : α.re < 0 := lt_of_not_ge hα_re
    let α' : ℂ := -starRingEnd ℂ α
    have hα'_re : 0 ≤ α'.re := by simp [α']; linarith
    have hα'_norm : ‖α'‖ ≤ (Real.log T)⁻¹ := by simpa [α'] using hα_norm
    have h_pt_chi : ∀ idx ∈ Γ,
        ‖riemannZeta (zeroAt idx + α)‖ ^ (2 * (m : ℝ)) ≤
          (C_chi ^ (2 * (m : ℝ))) * (‖riemannZeta (zeroAt idx + α')‖ ^ (2 * (m : ℝ))) := by
      intro idx hidx
      rcases Finset.mem_Ico.mp hidx with ⟨hge, hlt⟩
      have hgt_T : T < (zeroAt idx).im := by
        by_contra hle
        exact absurd ((h_count_iff T hT_pos idx).mpr (le_of_not_gt hle)) (not_lt_of_ge hge)
      have hle_2T : (zeroAt idx).im ≤ 2 * T := (h_count_iff (2 * T) (by positivity) idx).mp hlt
      have h_re_im := complex_eq_half_add_I_im (h_crit idx)
      have h_fe := h_chi_symm T hT (zeroAt idx).im hgt_T hle_2T α hα_norm hα_neg
      rw [← h_re_im, sub_eq_add_neg] at h_fe
      calc
        ‖riemannZeta (zeroAt idx + α)‖ ^ (2 * (m : ℝ))
          ≤ (C_chi * ‖riemannZeta (zeroAt idx + α')‖) ^ (2 * (m : ℝ)) :=
            Real.rpow_le_rpow (norm_nonneg _) h_fe (by positivity)
        _ = (C_chi ^ (2 * (m : ℝ))) * (‖riemannZeta (zeroAt idx + α')‖ ^ (2 * (m : ℝ))) :=
            Real.mul_rpow (by linarith) (norm_nonneg _)
    calc
      ∑ idx ∈ Γ, ‖riemannZeta (zeroAt idx + α)‖ ^ (2 * (m : ℝ))
        ≤ (C_chi ^ (2 * (m : ℝ))) *
            ∑ idx ∈ Γ, ‖riemannZeta (zeroAt idx + α')‖ ^ (2 * (m : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum h_pt_chi
      _ ≤ (C_chi ^ (2 * (m : ℝ))) *
            (milinovichEngineConst T_lit M₀ C_M C_landau c_rvM B₀ m *
              (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m))) :=
          mul_le_mul_of_nonneg_left (h_nonneg_re α' hα'_re hα'_norm) (by positivity)
      _ = milinovichConst T_lit M₀ C_M C_landau c_rvM C_had C_lem1 C_harper C_chi m *
            (Γ.card : ℝ) * ((Real.log T) ^ (milinovichExp m)) := by
          unfold milinovichConst; dsimp only [B₀]; ring

end MilinovichLevelSetEngine

end Kirila2020DiscreteMoments
