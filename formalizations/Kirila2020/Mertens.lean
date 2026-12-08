/-
Copyright (c) 2026 Scott Kirila. All rights reserved.
Released under Apache 2.0 license.

# Mertens' First and Second Theorems (`Kirila2020.Mertens`)

Proves Mertens' First Theorem (`∑_{p ≤ x} (log p)/p = log x + O(1)`) and Mertens' Second Theorem
(`|∑_{p ≤ x} 1/p - (log log x + M₀)| ≤ C_M / log x` for all `x ≥ 2`) directly from Mathlib's
Chebyshev bounds, Stirling's inequality, and Abel summation (`0 sorry`).
-/

import Kirila2020.DiscreteMomentsCore
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev

noncomputable section
open scoped Classical
open Finset Real MeasureTheory Filter Topology

namespace Kirila2020DiscreteMoments

/-! ## Step 1: Mangoldt–Factorial Decomposition & Mertens' First Theorem -/

lemma log_factorial_eq_sum_Icc (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ m ∈ Finset.Icc 1 n, Real.log (m : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), ih]
    ring

lemma card_Icc_filter_dvd (n d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 n).filter (fun m => d ∣ m)).card = n / d := by
  have hd_pos : 0 < d := by omega
  have hcard_id : n / d = (Finset.Icc 1 (n / d)).card := by simp
  rw [hcard_id]
  symm
  refine Finset.card_bij (fun k _ => d * k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
    refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
    · exact le_trans hd (Nat.le_mul_of_pos_right d (by omega))
    · exact le_trans (Nat.mul_le_mul_left d hk.2) (Nat.mul_div_le n d)
  · intro k₁ _ k₂ _ hmul
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hmn⟩, ⟨k, rfl⟩⟩
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this; simp at hm1
    have hk_le : k ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith [mul_comm k d])
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, rfl⟩

lemma log_factorial_eq_sum_vonMangoldt_div (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := by
  rw [log_factorial_eq_sum_Icc]
  have hdiv_eq : ∀ m ∈ Finset.Icc 1 n,
      Real.log (m : ℝ) =
        ∑ d ∈ Finset.Icc 1 n, (if d ∣ m then ArithmeticFunction.vonMangoldt d else 0) := by
    intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmn := (Finset.mem_Icc.mp hm).2
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hd, hm0⟩ => ?_, fun ⟨⟨_, _⟩, hd⟩ => ⟨hd, by omega⟩⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), le_trans (Nat.le_of_dvd (by omega) hd) hmn⟩, hd⟩
  rw [Finset.sum_congr rfl hdiv_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_Icc_filter_dvd n d hd1]
  ring

lemma abs_log_factorial_sub_mul_log_le (n : ℕ) :
    |Real.log (n.factorial : ℝ) - (n : ℝ) * Real.log (n : ℝ)| ≤ (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have h_upper : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have hpow : (n.factorial : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow n
    have hlog := Real.log_le_log (by positivity) hpow
    rwa [Nat.cast_pow, Real.log_pow] at hlog
  have h_lower : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    have hst := Stirling.le_factorial_stirling n
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      nlinarith
    have hpow_le : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
      calc
        ((n : ℝ) / Real.exp 1) ^ n = 1 * ((n : ℝ) / Real.exp 1) ^ n := (one_mul _).symm
        _ ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n :=
            mul_le_mul_of_nonneg_right hsqrt_ge1 (by positivity)
        _ ≤ (n.factorial : ℝ) := hst
    have hlog := Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow, Real.log_div (by positivity) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at hlog
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma mertens_first_vonMangoldt_nat {n : ℕ} (hn : 1 ≤ n) :
    |(∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) - Real.log (n : ℝ)| ≤
      Real.log 4 + 5 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set S : ℝ := ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)
  have hdiff_eq : (n : ℝ) * S - Real.log (n.factorial : ℝ) =
      ∑ d ∈ Finset.Icc 1 n,
        ArithmeticFunction.vonMangoldt d * ((n : ℝ) / (d : ℝ) - ((n / d : ℕ) : ℝ)) := by
    rw [log_factorial_eq_sum_vonMangoldt_div n, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have h_frac : ∀ d ∈ Finset.Icc 1 n,
      0 ≤ (n : ℝ) / (d : ℝ) - ((n / d : ℕ) : ℝ) ∧
        (n : ℝ) / (d : ℝ) - ((n / d : ℕ) : ℝ) ≤ 1 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have h1 : (d : ℝ) * ((n / d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n d
    have h2 : (n : ℝ) ≤ (d : ℝ) * (((n / d : ℕ) : ℝ) + 1) := by
      exact_mod_cast le_of_lt (Nat.lt_mul_div_succ n (by omega))
    constructor
    · rw [sub_nonneg, le_div_iff₀ hd_pos]
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
      linarith
  have h_rem_nn : 0 ≤ (n : ℝ) * S - Real.log (n.factorial : ℝ) := by
    rw [hdiff_eq]
    exact Finset.sum_nonneg fun d hd =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (h_frac d hd).1
  have h_rem_le : (n : ℝ) * S - Real.log (n.factorial : ℝ) ≤ (Real.log 4 + 4) * (n : ℝ) := by
    rw [hdiff_eq]
    have hle_psi : ∑ d ∈ Finset.Icc 1 n,
        ArithmeticFunction.vonMangoldt d * ((n : ℝ) / (d : ℝ) - ((n / d : ℕ) : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d := by
      refine Finset.sum_le_sum fun d hd => ?_
      calc
        ArithmeticFunction.vonMangoldt d * ((n : ℝ) / (d : ℝ) - ((n / d : ℕ) : ℝ))
          ≤ ArithmeticFunction.vonMangoldt d * 1 :=
            mul_le_mul_of_nonneg_left (h_frac d hd).2 ArithmeticFunction.vonMangoldt_nonneg
        _ = ArithmeticFunction.vonMangoldt d := mul_one _
    have hpsi_eq : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d = Chebyshev.psi (n : ℝ) := by
      simp [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc]
    exact le_trans hle_psi (hpsi_eq ▸ Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n))
  have hst := abs_log_factorial_sub_mul_log_le n
  have habs_mul : |(n : ℝ) * (S - Real.log (n : ℝ))| ≤ (Real.log 4 + 5) * (n : ℝ) := by
    have hsplit : (n : ℝ) * (S - Real.log (n : ℝ)) =
        ((n : ℝ) * S - Real.log (n.factorial : ℝ)) +
          (Real.log (n.factorial : ℝ) - (n : ℝ) * Real.log (n : ℝ)) := by ring
    rw [hsplit]
    have h1 : |(n : ℝ) * S - Real.log (n.factorial : ℝ)| ≤ (Real.log 4 + 4) * (n : ℝ) := by
      rw [abs_of_nonneg h_rem_nn]; exact h_rem_le
    exact le_trans (abs_add_le _ _) (by linarith)
  rw [abs_mul, abs_of_pos hn_pos, mul_comm (n : ℝ)] at habs_mul
  exact le_of_mul_le_mul_right habs_mul hn_pos

lemma geom_tail_Icc_two_le {n : ℕ} (hn : 2 ≤ n) (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, (1 / (n : ℝ)) ^ k ≤ 2 / ((n : ℝ) ^ (2 : ℕ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hK : K < 2
  · have : Finset.Icc 2 K = ∅ := by ext k; simp; omega
    rw [this]; simp; positivity
  · set r : ℝ := 1 / (n : ℝ)
    have hr_nn : 0 ≤ r := by positivity
    have hr_le_half : r ≤ 1 / 2 := by
      dsimp [r]; rw [div_le_div_iff₀ hn_pos two_pos]; linarith
    have h1mr_ge_half : (1 / 2 : ℝ) ≤ 1 - r := by linarith
    have hexact : ∀ m : ℕ, 2 ≤ m →
        (1 - r) * (∑ k ∈ Finset.Icc 2 m, r ^ k) = r ^ (2 : ℕ) - r ^ (m + 1) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases hm1 : m < 2
        · have hm_eq1 : m = 1 := by omega
          subst hm_eq1; simp; ring
        · rw [Finset.sum_Icc_succ_top (by omega), mul_add, ihm (by omega)]
          ring
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 2 K, r ^ k :=
      Finset.sum_nonneg fun k _ => pow_nonneg hr_nn k
    have hhalf_mul : (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 2 K, r ^ k) ≤ r ^ (2 : ℕ) := by
      calc
        (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 2 K, r ^ k)
          ≤ (1 - r) * (∑ k ∈ Finset.Icc 2 K, r ^ k) :=
            mul_le_mul_of_nonneg_right h1mr_ge_half hsum_nn
        _ = r ^ (2 : ℕ) - r ^ (K + 1) := hexact K (by omega)
        _ ≤ r ^ (2 : ℕ) := by linarith [pow_nonneg hr_nn (K + 1)]
    have hr2 : 2 * r ^ (2 : ℕ) = 2 / ((n : ℝ) ^ (2 : ℕ)) := by dsimp [r]; ring
    linarith

lemma log_mul_geom_tail_le_inv_sqrt_diff {n : ℕ} (hn : 2 ≤ n) (K : ℕ) :
    Real.log (n : ℝ) * (∑ k ∈ Finset.Icc 2 K, (1 / (n : ℝ)) ^ k) ≤
      8 * (1 / Real.sqrt (((n - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hsq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      rw [Real.log_sqrt (le_of_lt hn_pos)]; ring
    have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
    linarith
  have hgeom := geom_tail_Icc_two_le hn K
  have hprod1 : Real.log (n : ℝ) * (∑ k ∈ Finset.Icc 2 K, (1 / (n : ℝ)) ^ k) ≤
      4 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 2 K, (1 / (n : ℝ)) ^ k :=
      Finset.sum_nonneg fun k _ => by positivity
    calc
      Real.log (n : ℝ) * (∑ k ∈ Finset.Icc 2 K, (1 / (n : ℝ)) ^ k)
        ≤ (2 * Real.sqrt (n : ℝ)) * (2 / ((n : ℝ) ^ (2 : ℕ))) :=
          mul_le_mul hlog_le hgeom hsum_nn (by positivity)
      _ = 4 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt (le_of_lt hn_pos)
          field_simp [ne_of_gt hn_pos, ne_of_gt (Real.sqrt_pos.mpr hn_pos)]
          nlinarith
  refine le_trans hprod1 ?_
  have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  set a := Real.sqrt (((n - 1 : ℕ) : ℝ))
  set b := Real.sqrt (n : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hn1_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hn_pos
  have ha_le_b : a ≤ b := Real.sqrt_le_sqrt (by rw [hcast_n1]; linarith)
  have hb2_sub_a2 : b ^ (2 : ℕ) - a ^ (2 : ℕ) = 1 := by
    dsimp [a, b]
    rw [Real.sq_sqrt (le_of_lt hn_pos), Real.sq_sqrt (le_of_lt hn1_pos), hcast_n1]
    ring
  have hdiff_id : 1 / a - 1 / b = 1 / (a * b * (b + a)) := by
    field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos, ne_of_gt (add_pos hb_pos ha_pos)]
    nlinarith [hb2_sub_a2]
  rw [hdiff_id]
  have hdenom_le : a * b * (b + a) ≤ 2 * ((n : ℝ) * b) := by
    have hb2 : b * b = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
    have hab : a * b ≤ b * b := mul_le_mul_of_nonneg_right ha_le_b (le_of_lt hb_pos)
    have hsum_ab : b + a ≤ 2 * b := by linarith
    calc
      a * b * (b + a) ≤ (b * b) * (2 * b) :=
        mul_le_mul hab hsum_ab (by positivity) (by positivity)
      _ = 2 * ((n : ℝ) * b) := by rw [hb2]; ring
  calc
    4 / ((n : ℝ) * b) = 8 / (2 * ((n : ℝ) * b)) := by ring
    _ ≤ 8 * (1 / (a * b * (b + a))) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenom_le

lemma sum_inv_sqrt_diff_le_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 / Real.sqrt (((n - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (n : ℝ)) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    clear ih
    have hexact : ∀ M : ℕ, 1 ≤ M →
        ∑ n ∈ Finset.Icc 2 M, (1 / Real.sqrt (((n - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (n : ℝ)) =
          1 - 1 / Real.sqrt (M : ℝ) := by
      intro M hM
      induction M with
      | zero => omega
      | succ M ihM =>
        by_cases hM0 : M = 0
        · subst hM0; simp
        · have hM1 : 1 ≤ M := by omega
          rw [Finset.sum_Icc_succ_top (by omega), ihM hM1]
          simp only [Nat.add_sub_cancel]
          ring
    rw [hexact (N + 1) (by omega)]
    have : 0 ≤ 1 / Real.sqrt ((N + 1 : ℕ) : ℝ) := by positivity
    linarith

lemma sum_primePow_ge_two_vonMangoldt_div_le {x : ℝ} (hx : 2 ≤ x) :
    (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
      (∑ p ∈ primeSetUpTo x, Real.log (p : ℝ) / (p : ℝ)) ≤ 8 := by
  have hx_nn : 0 ≤ x := by linarith
  have h1_sum : ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ) =
      ∑ d ∈ (Finset.Ioc 0 ⌊x⌋₊).filter IsPrimePow, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hpp : IsPrimePow d
    · simp [hpp]
    · simp [hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  rw [h1_sum, Chebyshev.sum_PrimePow_eq_sum_sum
    (fun d => ArithmeticFunction.vonMangoldt d / (d : ℝ)) hx_nn]
  set K := ⌊Real.log x / Real.log 2⌋₊
  have hK_ge1 : 1 ≤ K := by
    dsimp [K]
    rw [Nat.one_le_floor_iff, one_le_div (Real.log_pos one_lt_two)]
    exact Real.log_le_log zero_lt_two hx
  rw [← Finset.add_sum_Ioc_eq_sum_Icc hK_ge1]
  have hk1_eq : (∑ p ∈ (Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / (1 : ℕ))⌋₊).filter Nat.Prime,
      ArithmeticFunction.vonMangoldt (p ^ 1) / (((p ^ 1 : ℕ) : ℝ))) =
      ∑ p ∈ primeSetUpTo x, Real.log (p : ℝ) / (p : ℝ) := by
    simp only [Nat.cast_one, div_one, Real.rpow_one, pow_one]
    refine Finset.sum_congr ?_ (fun p hp => ?_)
    · ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, mem_primeSetUpTo, Finset.mem_Icc]
      refine ⟨fun ⟨⟨_, hp2⟩, hpr⟩ => ⟨⟨hpr.two_le, hp2⟩, hpr⟩,
        fun ⟨⟨_, hp2⟩, hpr⟩ => ⟨⟨hpr.pos, hp2⟩, hpr⟩⟩
    · have hpr := (mem_primeSetUpTo.mp hp).2
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
  rw [hk1_eq, add_sub_cancel_left]
  have hIoc_eq : Finset.Ioc 1 K = Finset.Icc 2 K := by ext k; simp; omega
  rw [hIoc_eq]
  have hinner_le : ∀ k ∈ Finset.Icc 2 K,
      (∑ p ∈ (Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt (p ^ k) / (((p ^ k : ℕ) : ℝ))) ≤
      ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Real.log (n : ℝ) * ((1 / (n : ℝ)) ^ k) := by
    intro k hk
    have hk_ne0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by have := (Finset.mem_Icc.mp hk).1; exact_mod_cast (by omega : 1 ≤ k)
    have hsub : (Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime ⊆ Finset.Icc 2 ⌊x⌋₊ := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
      refine ⟨hp.2.two_le, le_trans hp.1.2 (Nat.floor_le_floor ?_)⟩
      calc
        x ^ ((1 : ℝ) / (k : ℝ)) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (div_le_one_of_le₀ hk_ge1 (by positivity))
        _ = x := Real.rpow_one x
    have hrew : ∀ p ∈ (Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt (p ^ k) / (((p ^ k : ℕ) : ℝ)) =
          Real.log (p : ℝ) * ((1 / (p : ℝ)) ^ k) := by
      intro p hp
      have hpr := (Finset.mem_filter.mp hp).2
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk_ne0,
        ArithmeticFunction.vonMangoldt_apply_prime hpr, Nat.cast_pow, one_div_pow]
      ring
    rw [Finset.sum_congr rfl hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 1 ≤ n)
      exact mul_nonneg (Real.log_nonneg hn1) (by positivity)
  calc
    (∑ k ∈ Finset.Icc 2 K,
      ∑ p ∈ (Finset.Ioc 0 ⌊x ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt (p ^ k) / (((p ^ k : ℕ) : ℝ)))
      ≤ ∑ k ∈ Finset.Icc 2 K, ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Real.log (n : ℝ) * ((1 / (n : ℝ)) ^ k) :=
        Finset.sum_le_sum hinner_le
    _ = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Real.log (n : ℝ) * (∑ k ∈ Finset.Icc 2 K, (1 / (n : ℝ)) ^ k) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          8 * (1 / Real.sqrt (((n - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (n : ℝ)) :=
        Finset.sum_le_sum fun n hn => log_mul_geom_tail_le_inv_sqrt_diff (Finset.mem_Icc.mp hn).1 K
    _ = 8 * ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (1 / Real.sqrt (((n - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (n : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left (sum_inv_sqrt_diff_le_one ⌊x⌋₊) (by norm_num)
    _ = 8 := mul_one 8

/-- **Mertens' First Theorem**: `|(∑_{p ≤ x} (log p) / p) - log x| ≤ log 4 + 14` for all `x ≥ 2`. -/
theorem mertens_first_theorem {x : ℝ} (hx : 2 ≤ x) :
    |(∑ p ∈ primeSetUpTo x, Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤ Real.log 4 + 14 := by
  have hx_nn : 0 ≤ x := by linarith
  have hfl_ge2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hfl_ge1 : 1 ≤ ⌊x⌋₊ := by omega
  have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by positivity
  have hlog_gap : |Real.log (⌊x⌋₊ : ℝ) - Real.log x| ≤ 1 := by
    have hle1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_nn
    have hlt2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hle2 : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
      have : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfl_ge2
      linarith
    have hlog1 : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hfl_pos hle1
    have hlog2 : Real.log x ≤ Real.log (⌊x⌋₊ : ℝ) + Real.log 2 := by
      have h := Real.log_le_log (by linarith) hle2
      rwa [Real.log_mul two_ne_zero (ne_of_gt hfl_pos), add_comm] at h
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hm1 := mertens_first_vonMangoldt_nat hfl_ge1
  have hpp_ge : ∑ p ∈ primeSetUpTo x, Real.log (p : ℝ) / (p : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    have hsub : primeSetUpTo x ⊆ Finset.Icc 1 ⌊x⌋₊ := by
      intro p hp
      have hp1 := (Finset.mem_Icc.mp (mem_primeSetUpTo.mp hp).1)
      exact Finset.mem_Icc.mpr ⟨by omega, hp1.2⟩
    have hrew : ∀ p ∈ primeSetUpTo x,
        Real.log (p : ℝ) / (p : ℝ) = ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
      intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_primeSetUpTo.mp hp).2]
    rw [Finset.sum_congr rfl hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  have hpp_le := sum_primePow_ge_two_vonMangoldt_div_le hx
  have habs_pp : |(∑ p ∈ primeSetUpTo x, Real.log (p : ℝ) / (p : ℝ)) -
      (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ))| ≤ 8 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  set P := ∑ p ∈ primeSetUpTo x, Real.log (p : ℝ) / (p : ℝ)
  set V := ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d / (d : ℝ)
  have hsplit : P - Real.log x =
      (P - V) + (V - Real.log (⌊x⌋₊ : ℝ)) + (Real.log (⌊x⌋₊ : ℝ) - Real.log x) := by ring
  rw [hsplit]
  refine le_trans (abs_add_le _ _) ?_
  refine le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_
  linarith

/-! ## Step 2: Abel Summation & Mertens' Second Theorem -/

/-- Prime log-reciprocal partial sum `A(t) = ∑_{p ≤ t} (log p) / p`. -/
def mertensFirstSum (t : ℝ) : ℝ :=
  ∑ p ∈ primeSetUpTo t, Real.log (p : ℝ) / (p : ℝ)

/-- Remainder in Mertens' First Theorem: `R(t) = A(t) - log t`. -/
def mertensFirstRem (t : ℝ) : ℝ :=
  mertensFirstSum t - Real.log t

lemma monotone_mertensFirstSum : Monotone mertensFirstSum := by
  intro x y hxy
  unfold mertensFirstSum
  by_cases hy0 : y < 0
  · have hx0 : x < 0 := lt_of_le_of_lt hxy hy0
    have hfx : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt hx0)
    have hfy : ⌊y⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt hy0)
    simp [primeSetUpTo, hfx, hfy]
  · have hy0' : 0 ≤ y := le_of_not_gt hy0
    have hsub : primeSetUpTo x ⊆ primeSetUpTo y := by
      intro p hp
      simp only [mem_primeSetUpTo, Finset.mem_Icc] at hp ⊢
      refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
      by_cases hx0 : x < 0
      · have hfx : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt hx0)
        omega
      · exact le_trans hp.1.2 (Nat.floor_le_floor hxy)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (mem_primeSetUpTo.mp hp).2.one_le
      exact div_nonneg (Real.log_nonneg hp1) (Nat.cast_nonneg p)

lemma hasDerivAt_neg_inv_log {u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun t => -(Real.log t)⁻¹) (1 / (u * (Real.log u) ^ (2 : ℕ))) u := by
  have hu_pos : 0 < u := lt_trans zero_lt_one hu
  have hlog_pos : 0 < Real.log u := Real.log_pos hu
  have hd := ((Real.hasDerivAt_log (ne_of_gt hu_pos)).inv (ne_of_gt hlog_pos)).neg
  refine hd.congr_deriv ?_
  field_simp [ne_of_gt hu_pos, ne_of_gt hlog_pos]

lemma integrableOn_inv_mul_log_sq_Ioi {y : ℝ} (hy : 2 ≤ y) :
    IntegrableOn (fun t => 1 / (t * (Real.log t) ^ (2 : ℕ))) (Set.Ioi y) ∧
      ∫ t in Set.Ioi y, (1 / (t * (Real.log t) ^ (2 : ℕ))) = 1 / Real.log y := by
  have hderiv : ∀ t ∈ Set.Ici y,
      HasDerivAt (fun u => -(Real.log u)⁻¹) (1 / (t * (Real.log t) ^ (2 : ℕ))) t :=
    fun t ht => hasDerivAt_neg_inv_log (by linarith [Set.mem_Ici.mp ht])
  have hpos : ∀ t ∈ Set.Ioi y, 0 ≤ 1 / (t * (Real.log t) ^ (2 : ℕ)) := by
    intro t ht
    have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    positivity
  have htend : Tendsto (fun u => -(Real.log u)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend]
  ring

lemma integrableOn_mertensRem_div_Ioi {y : ℝ} (hy : 2 ≤ y) :
    IntegrableOn (fun t => mertensFirstRem t / (t * (Real.log t) ^ (2 : ℕ))) (Set.Ioi y) ∧
      ‖∫ t in Set.Ioi y, mertensFirstRem t / (t * (Real.log t) ^ (2 : ℕ))‖ ≤
        (Real.log 4 + 14) / Real.log y := by
  set C₁ : ℝ := Real.log 4 + 14
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  obtain ⟨hint_base, hval_base⟩ := integrableOn_inv_mul_log_sq_Ioi hy
  have hint_dom : IntegrableOn (fun t => C₁ * (1 / (t * (Real.log t) ^ (2 : ℕ)))) (Set.Ioi y) :=
    hint_base.const_mul C₁
  have hmeas_rem : Measurable mertensFirstRem :=
    monotone_mertensFirstSum.measurable.sub Real.measurable_log
  have hmeas_denom : Measurable (fun t : ℝ => t * (Real.log t) ^ (2 : ℕ)) :=
    measurable_id.mul (Real.measurable_log.pow_const 2)
  have hmeas : AEStronglyMeasurable
      (fun t => mertensFirstRem t / (t * (Real.log t) ^ (2 : ℕ)))
      (volume.restrict (Set.Ioi y)) :=
    (hmeas_rem.div hmeas_denom).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi y)),
      ‖mertensFirstRem t / (t * (Real.log t) ^ (2 : ℕ))‖ ≤
        C₁ * (1 / (t * (Real.log t) ^ (2 : ℕ))) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t (ht : y < t)
    have ht2 : 2 ≤ t := le_of_lt (lt_of_le_of_lt hy ht)
    have ht1 : 1 < t := by linarith
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hden_pos : 0 < t * (Real.log t) ^ (2 : ℕ) := mul_pos ht_pos (sq_pos_of_pos hlog_pos)
    have hrem : |mertensFirstRem t| ≤ C₁ := mertens_first_theorem ht2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    calc
      |mertensFirstRem t| / (t * (Real.log t) ^ (2 : ℕ))
        ≤ C₁ / (t * (Real.log t) ^ (2 : ℕ)) :=
          div_le_div_of_nonneg_right hrem (by positivity)
      _ = C₁ * (1 / (t * (Real.log t) ^ (2 : ℕ))) := by ring
  have hint : IntegrableOn (fun t => mertensFirstRem t / (t * (Real.log t) ^ (2 : ℕ))) (Set.Ioi y) :=
    Integrable.mono' hint_dom hmeas hbound
  refine ⟨hint, ?_⟩
  calc
    ‖∫ t in Set.Ioi y, mertensFirstRem t / (t * (Real.log t) ^ (2 : ℕ))‖
      ≤ ∫ t in Set.Ioi y, ‖mertensFirstRem t / (t * (Real.log t) ^ (2 : ℕ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi y, C₁ * (1 / (t * (Real.log t) ^ (2 : ℕ))) :=
        integral_mono_ae hint.norm hint_dom hbound
    _ = C₁ * ∫ t in Set.Ioi y, (1 / (t * (Real.log t) ^ (2 : ℕ))) :=
        integral_const_mul C₁ _
    _ = C₁ / Real.log y := by rw [hval_base]; ring

lemma abel_prime_reciprocal_eq {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ primeSetUpTo x, (1 / (p : ℝ))) =
      1 + mertensFirstRem x / Real.log x + (Real.log (Real.log x) - Real.log (Real.log 2)) +
        ∫ t in (2 : ℝ)..x, mertensFirstRem t / (t * (Real.log t) ^ (2 : ℕ)) := by
  let a : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) / (n : ℝ) else 0
  have ha0 : a 0 = 0 := by simp [a, Nat.not_prime_zero]
  have ha1 : a 1 = 0 := by simp [a, Nat.not_prime_one]
  have hsum_A : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k = mertensFirstSum t := by
    intro t
    unfold mertensFirstSum primeSetUpTo
    rw [Finset.sum_filter]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 0 ⌊t⌋₊) (fun k => k < 2)]
    have hzero_low : ∑ k ∈ (Finset.Icc 0 ⌊t⌋₊).filter (fun k => k < 2), a k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk2 : k < 2 := (Finset.mem_filter.mp hk).2
      interval_cases k <;> simp [ha0, ha1]
    rw [hzero_low, zero_add]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hsum_lhs : (∑ p ∈ primeSetUpTo x, (1 / (p : ℝ))) =
      ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (k : ℝ))⁻¹ * a k := by
    unfold primeSetUpTo
    rw [Finset.sum_filter]
    have hsplit : Finset.Icc 0 ⌊x⌋₊ =
        (Finset.Icc 0 ⌊x⌋₊).filter (fun k => k < 2) ∪ Finset.Icc 2 ⌊x⌋₊ := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2; omega)]
    have hzero_low : ∑ k ∈ (Finset.Icc 0 ⌊x⌋₊).filter (fun k => k < 2),
        (Real.log (k : ℝ))⁻¹ * a k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk2 : k < 2 := (Finset.mem_filter.mp hk).2
      interval_cases k <;> simp [ha0, ha1]
    rw [hzero_low, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hpr : Nat.Prime k
    · have hlog_ne : Real.log (k : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast hpr.one_lt))
      simp [a, hpr]
      field_simp [hlog_ne]
    · simp [a, hpr]
  have hf_diff : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ (fun u => (Real.log u)⁻¹) t := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    exact (Real.differentiableAt_log (by linarith)).inv (ne_of_gt (Real.log_pos ht1))
  have hf_deriv_eq : ∀ t : ℝ, 1 < t →
      deriv (fun u => (Real.log u)⁻¹) t = -(1 / (t * (Real.log t) ^ (2 : ℕ))) := by
    intro t ht1
    have hd := (hasDerivAt_neg_inv_log ht1).neg.deriv
    have hfn : (-fun u => -(Real.log u)⁻¹) = (fun u => (Real.log u)⁻¹) := by ext u; simp
    rwa [hfn] at hd
  have hf_int : IntegrableOn (deriv (fun u => (Real.log u)⁻¹)) (Set.Icc 2 x) := by
    refine ContinuousOn.integrableOn_Icc ?_
    refine ContinuousOn.congr (f := fun t => -(1 / (t * (Real.log t) ^ (2 : ℕ)))) ?_ ?_
    · intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      have ht_ne : t ≠ 0 := by linarith
      have hlog_ne : (Real.log t) ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 (ne_of_gt (Real.log_pos ht1))
      exact (continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log ht_ne).pow 2))
        (mul_ne_zero ht_ne hlog_ne)).neg.continuousWithinAt
    · intro t ht; exact hf_deriv_eq t (by linarith [ht.1])
  rw [hsum_lhs, sum_mul_eq_sub_integral_mul₁ a ha0 ha1 x hf_diff hf_int, hsum_A x,
    ← intervalIntegral.integral_of_le hx]
  have hint_congr : (∫ t in (2 : ℝ)..x,
      deriv (fun u => (Real.log u)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k) =
      -(∫ t in (2 : ℝ)..x,
        (1 / (t * Real.log t) + mertensFirstRem t / (t * (Real.log t) ^ (2 : ℕ)))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    rw [hf_deriv_eq t ht1, hsum_A t]
    have hA : mertensFirstSum t = Real.log t + mertensFirstRem t := by
      unfold mertensFirstRem; ring
    rw [hA]
    field_simp [ne_of_gt ht_pos, ne_of_gt hlog_pos]
  have hint1 : IntervalIntegrable (fun t => 1 / (t * Real.log t)) volume 2 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx]
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht_ne : t ≠ 0 := by linarith
    exact (continuousAt_const.div (continuousAt_id.mul (Real.continuousAt_log ht_ne))
      (mul_ne_zero ht_ne (ne_of_gt (Real.log_pos ht1)))).continuousWithinAt
  have hint2 : IntervalIntegrable
      (fun t => mertensFirstRem t / (t * (Real.log t) ^ (2 : ℕ))) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact (integrableOn_mertensRem_div_Ioi (le_rfl : (2 : ℝ) ≤ 2)).1.mono_set
      Set.Ioc_subset_Ioi_self
  have hloglog : ∫ t in (2 : ℝ)..x, (1 / (t * Real.log t)) =
      Real.log (Real.log x) - Real.log (Real.log 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => Real.log (Real.log u)) (fun t ht => ?_) hint1
    rw [Set.uIcc_of_le hx] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hd := (Real.hasDerivAt_log (ne_of_gt hlog_pos)).comp t
      (Real.hasDerivAt_log (ne_of_gt ht_pos))
    refine hd.congr_deriv ?_
    field_simp [ne_of_gt ht_pos, ne_of_gt hlog_pos]
  rw [hint_congr, sub_neg_eq_add, intervalIntegral.integral_add hint1 hint2, hloglog]
  have hx1 : 1 < x := by linarith
  have hlogx_ne : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
  have hAx : mertensFirstSum x = Real.log x + mertensFirstRem x := by
    unfold mertensFirstRem; ring
  rw [hAx]
  field_simp [hlogx_ne]
  ring

/-- **Mertens' Second Theorem** (`mertens_second_theorem`):
There exist constants `M₀` (the Meissel–Mertens constant) and `C_M ≥ 0` such that for all `x ≥ 2`,
`|(∑_{p ≤ x} 1 / p) - (log(log x) + M₀)| ≤ C_M / log x`. -/
theorem mertens_second_theorem :
    ∃ M₀ C_M : ℝ, 0 ≤ C_M ∧
      ∀ x : ℝ, 2 ≤ x →
        |(∑ p ∈ primeSetUpTo x, (1 / (p : ℝ))) - (Real.log (Real.log x) + M₀)| ≤
          C_M / Real.log x := by
  let g : ℝ → ℝ := fun t => mertensFirstRem t / (t * (Real.log t) ^ (2 : ℕ))
  let M₀ : ℝ := 1 - Real.log (Real.log 2) + ∫ t in Set.Ioi (2 : ℝ), g t
  let C_M : ℝ := 2 * (Real.log 4 + 14)
  refine ⟨M₀, C_M, by dsimp [C_M]; positivity, fun x hx => ?_⟩
  have hx1 : 1 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  obtain ⟨hint_2, _⟩ := integrableOn_mertensRem_div_Ioi (le_rfl : (2 : ℝ) ≤ 2)
  obtain ⟨hint_x, htail_x⟩ := integrableOn_mertensRem_div_Ioi hx
  have h_split_Ioi : ∫ t in Set.Ioi (2 : ℝ), g t =
      (∫ t in (2 : ℝ)..x, g t) + ∫ t in Set.Ioi x, g t := by
    have hu : Set.Ioi (2 : ℝ) = Set.Ioc 2 x ∪ Set.Ioi x :=
      (Set.Ioc_union_Ioi_eq_Ioi hx).symm
    have hdisj : Disjoint (Set.Ioc (2 : ℝ) x) (Set.Ioi x) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => by
        simp only [Set.mem_Ioc, Set.mem_Ioi] at ht1 ht2; linarith
    rw [intervalIntegral.integral_of_le hx, hu,
      setIntegral_union hdisj measurableSet_Ioi (hint_2.mono_set Set.Ioc_subset_Ioi_self) hint_x]
  have h_abel := abel_prime_reciprocal_eq hx
  have h_err_eq : (∑ p ∈ primeSetUpTo x, (1 / (p : ℝ))) - (Real.log (Real.log x) + M₀) =
      mertensFirstRem x / Real.log x - ∫ t in Set.Ioi x, g t := by
    dsimp [M₀, g] at h_split_Ioi ⊢
    linarith
  rw [h_err_eq]
  have hrem_x : |mertensFirstRem x / Real.log x| ≤ (Real.log 4 + 14) / Real.log x := by
    rw [abs_div, abs_of_pos hlogx_pos]
    exact div_le_div_of_nonneg_right (mertens_first_theorem hx) (le_of_lt hlogx_pos)
  have htail_abs : |∫ t in Set.Ioi x, g t| ≤ (Real.log 4 + 14) / Real.log x := by
    simpa [Real.norm_eq_abs, g] using htail_x
  calc
    |mertensFirstRem x / Real.log x - ∫ t in Set.Ioi x, g t|
      ≤ |mertensFirstRem x / Real.log x| + |∫ t in Set.Ioi x, g t| := abs_sub _ _
    _ ≤ (Real.log 4 + 14) / Real.log x + (Real.log 4 + 14) / Real.log x :=
        add_le_add hrem_x htail_abs
    _ = C_M / Real.log x := by dsimp [C_M]; ring

end Kirila2020DiscreteMoments
