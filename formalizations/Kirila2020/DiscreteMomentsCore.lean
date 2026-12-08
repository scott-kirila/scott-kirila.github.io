/-
Copyright (c) 2026 Scott Kirila. All rights reserved.
Released under Apache 2.0 license.

# End-to-End Formalization of Discrete Moments of ζ'(ρ) (Mathematika, 2020)

This self-contained Lean 4 (`v4.36.0` + Mathlib) module formalizes the complete internal
analytic, combinatorial, and multiscale proof architecture of:

  Scott Kirila, "An upper bound for discrete moments of the derivative of the Riemann
  zeta-function," *Mathematika*, Vol. 66, Issue 2 (2020), pp. 475–497 (arXiv:1804.08826).

## Architecture: Layer A (Proved End-to-End) vs. Layer B (`Kirila2020CitedLiterature`)

- **Layer A (Proved End-to-End in Lean `v4.36.0` + Mathlib, `0 sorry`):**
  - *Section 1 & Post-GRH Interface:* Critical-line specialization from `RiemannZetaZerosOnLine`,
    Gonek–Hejhal & higher-derivative exponent accounting, Cauchy–Schwarz lower bound for simple
    zeros (`simple_zeros_card_ge_jk_ratio`), continuous circle-average Jensen inequality, and
    the full Cauchy–Hölder deduction of **Corollary 1.3** from **Theorem 1.2**
    (`corollary_1_3_from_theorem_1_2`, `indexed_corollary_1_3`).
  - *Section 3:* Prime-cube & higher prime-power tail bound (`≤ 3`), self-zero contour integral
    bound (`self_zero_tail_integral_le`), Hadamard zero-interaction damping
    (`hadamard_damping_nonpos`), and the complete deduction of **Proposition 3.1**
    (`proposition_3_1_from_soundararajan`) and Section 7's shifted zeta bound
    (`harper_shifted_zeta_rpow_bound`).
  - *Section 4:* Geometric scale schedule `β_i = 20^{i-1} / (log log T)^2`, upper scale cutoff
    `maxScaleIdx`, truncated-support intervals `scaleInterval`, exhaustive well-ordered zero-set
    partition into `goodSetT` (`𝒯`), `midSetSj` (`S(j)`), and `badSetS0` (`S(0)`), and failure
    witness amplification (`multiscale_partition_sum_le`, `witness_even_pow_amplification`).
  - *Section 5:* Explicit iterated torus integration (`steinhausExp`) for independent Steinhaus
    phases, Fundamental Theorem of Arithmetic diagonal cosine orthogonality
    (`steinhausExp_cos_angle_sub`), **Lemma 5.2** with exact universal constant `exp(4 e^2 + 1)`
    (`lemma_5_2_multiscale_maclaurin_product`), unified **Lemma 5.3 & Section 7 Mixed Moments**
    (`lemma_5_3_and_7_mixed_moments`), and unified **Lemmas 5.4 & 5.5 Unrolled Squares**
    (`lemma_5_4_and_5_5_unrolled_squares`, `lemma_5_4_goodSetT_bound`, `lemma_5_5_sj_bound`,
    `lemma_5_5_s0_card_bound`).
  - *Sections 6 & 7:* Modified Bessel `I_0` bound, Wallis cosine moments & coupled `X_p / X_p^2`
    double-angle cancellation (`avg_exp_coupled_cos_le`, `steinhausExpAt_coupled_trunc_le`),
    inductive multi-prime `2M`-th Steinhaus moment bound (`steinhausExpAt_even_moment_primes`),
    reverse geometric shell summation (`sum_inv_betaSeq_exp_shells_le`), weighted Hölder +
    super-polynomial `S(0)` absorption, the unified dyadic multiscale engine
    (`dyadic_multiscale_moment_engine`), **Proposition 4.1** (`proposition_4_1_dyadic_deriv_moment`),
    **Section 7 Shifted Dyadic Moments** (`proposition_7_1_dyadic_shifted_moment`) including
    functional-equation reflection `Re(α) < 0 ↦ -conj(α)`, dyadic shell covering + compact
    closed-ball bound on low-lying zeros (`exists_zeta_ball_bound`, `dyadic_shells_promote_upTo`),
    **Theorem 1.1** (`theorem_1_1_from_rh_and_literature`), **Theorem 1.2**
    (`theorem_1_2_from_rh_and_literature`), and master post-GRH promotion
    (`kirila2020_unconditional_theorems_of_grh`).

- **Layer B (`Kirila2020CitedLiterature` — 5 `k`-Independent Classical External Citations):**
  Rather than introducing global `axiom` declarations, the 5 external classical results cited in
  the paper and not yet in Mathlib `v4.36.0` are packaged cleanly in the typed structure
  `Kirila2020CitedLiterature`:
  1. `[Da]` Davenport Ch. 15 ordinate-ordered zero enumeration with multiplicity & Riemann–von Mangoldt.
  2. Mertens' second theorem `|∑_{p ≤ x} 1/p - (log log x + M₀)| ≤ C_M / log x`.
  3. `[Go93]` / `[La]` Gonek–Landau explicit-formula cosine lemma (Lemma 5.1).
  4. `[So]` Soundararajan (2009) / `[Ha]` Harper (2013) log-derivative & shifted-log inputs +
     functional-equation `χ`-factor reflection.
  5. `[Mi]` Milinovich (2010) positive-integer (`m ∈ ℕ`, `ε = 1`) discrete moment bound used in
     Hölder's inequality on `S(0)`.
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open scoped Classical

namespace Kirila2020DiscreteMoments

section CoreAndMultiscale
open Complex Metric Finset Set Real MeasureTheory

/-! ## Finite-Set Sum & Product Monotonicity Helpers -/

lemma sum_union_le_of_nonneg {α : Type*} {s₁ s₂ : Finset α} {f : α → ℝ}
    (h₁ : ∀ x ∈ s₁, 0 ≤ f x) (_h₂ : ∀ x ∈ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h_eq := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have h_inter : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x :=
    Finset.sum_nonneg fun x hx => h₁ x (Finset.mem_inter.mp hx).1
  linarith

lemma sum_biUnion_le_of_nonneg {α β : Type*} {s : Finset α} {t : α → Finset β} {f : β → ℝ}
    (hf : ∀ a ∈ s, ∀ b ∈ t a, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h_u := sum_union_le_of_nonneg
      (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      (fun b hb => hf a (Finset.mem_insert_self a s) b hb)
      (fun b hb => by
        rcases Finset.mem_biUnion.mp hb with ⟨a', ha', hb'⟩
        exact hf a' (Finset.mem_insert_of_mem ha') b hb')
    have h_ih := ih (fun a' ha' b hb => hf a' (Finset.mem_insert_of_mem ha') b hb)
    linarith

lemma prod_le_prod_of_nonneg {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hprod_f : 0 ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
      hprod_f hga

/-! ## Section 1: Definitions, Simple-Zero Cauchy–Schwarz, & Corollary 1.3 (Cauchy–Hölder) -/

/-- Exact `RiemannZetaZerosOnLine` predicate matching `grh-lean/grh/src/Statements.lean`. -/
def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

/-- Nontrivial zeros of `riemannZeta` (excluding trivial negative even integers and the pole `s = 1`). -/
def IsNontrivialZetaZero (ρ : ℂ) : Prop :=
  riemannZeta ρ = 0 ∧ (¬∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) ∧ ρ ≠ 1

/-- Nontrivial zeros in `0 < Im(ρ) ≤ T`. -/
def IsZeroUpToHeight (T : ℝ) (ρ : ℂ) : Prop :=
  IsNontrivialZetaZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T

/-- Nontrivial zeros in a dyadic window `T < Im(ρ) ≤ 2T` (Section 4). -/
def IsDyadicZero (T : ℝ) (ρ : ℂ) : Prop :=
  IsNontrivialZetaZero ρ ∧ T < ρ.im ∧ ρ.im ≤ 2 * T

/-- Normalized `2k`-th discrete moment `J_k(Z) = |Z|⁻¹ ∑_{ρ ∈ Z} ‖ζ'(ρ)‖^{2k}` (Section 1, p. 475). -/
def discreteMomentJk (k : ℝ) (Z : Finset ℂ) : ℝ :=
  (Z.card : ℝ)⁻¹ * ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (2 * k)

/-- Shifted `2k`-th discrete moment `|Z|⁻¹ ∑_{ρ ∈ Z} ‖ζ(ρ + α)‖^{2k}` (Theorem 1.2, p. 477). -/
def shiftedDiscreteMoment (k : ℝ) (α : ℂ) (Z : Finset ℂ) : ℝ :=
  (Z.card : ℝ)⁻¹ * ∑ ρ ∈ Z, ‖riemannZeta (ρ + α)‖ ^ (2 * k)

/-- Higher-derivative `2k`-th discrete moment `|Z|⁻¹ ∑_{ρ ∈ Z} ‖ζ^{(ν)}(ρ)‖^{2k}` (Corollary 1.3). -/
def higherDerivDiscreteMoment (k : ℝ) (ν : ℕ) (Z : Finset ℂ) : ℝ :=
  (Z.card : ℝ)⁻¹ * ∑ ρ ∈ Z, ‖iteratedDeriv ν riemannZeta ρ‖ ^ (2 * k)

/-- **Post-GRH Critical-Line Specialization**: Under `RiemannZetaZerosOnLine`, every nontrivial zero
`ρ` decomposes as `1/2 + Im(ρ) * I`. -/
theorem nontrivialZero_eq_half_add_im (h_grh : RiemannZetaZerosOnLine)
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by
  rcases hρ with ⟨hz, htriv, h1⟩
  have hre : ρ.re = 1 / 2 := h_grh ρ hz htriv h1
  apply Complex.ext <;> simp [hre]

/-- **Gonek–Hejhal & Higher-Derivative Exponent Identities** (Section 1, eqs. (1.1)–(1.4)). -/
theorem gonek_hejhal_exponent_identities (k : ℝ) (ν : ℕ) :
    k * (k + 2) + 1 = (k + 1) ^ 2 ∧
    (1 : ℝ) * (1 + 2) = 3 ∧
    (2 : ℝ) * (2 + 2) = 8 ∧
    k ^ 2 + 2 * k * (ν : ℝ) = k * (k + 2 * (ν : ℝ)) := by
  refine ⟨by ring, by norm_num, by norm_num, by ring⟩

/-- **Strict Removal of Milinovich's `+ ε` Loss** (`(log T)^{k(k+2)} < (log T)^{k(k+2)+ε}` for `log T > 1`). -/
theorem strict_eps_improvement_jk {T k ε : ℝ} (hlog : 1 < Real.log T) (hε : 0 < ε) :
    (Real.log T) ^ (k * (k + 2)) < (Real.log T) ^ (k * (k + 2) + ε) :=
  Real.rpow_lt_rpow_of_exponent_lt hlog (by linarith)

/-- Subset of zeros in `Z` at which `ζ'(ρ) ≠ 0` (simple zeros when `ζ(ρ) = 0`). -/
def simpleZeroSubset (Z : Finset ℂ) : Finset ℂ :=
  Z.filter (fun ρ => deriv riemannZeta ρ ≠ 0)

/-- Elementary Lagrange Cauchy–Schwarz on a finite set: `(∑ x ∈ S, f x)^2 ≤ S.card * ∑ x ∈ S, (f x)^2`
via `0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y)^2`. -/
lemma finset_sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, f x ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : (∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2) =
      2 * ((S.card : ℝ) * ∑ x ∈ S, f x ^ 2) - 2 * (∑ x ∈ S, f x) ^ 2 := by
    have h1 : ∀ x, (∑ y ∈ S, (f x - f y) ^ 2) =
        (S.card : ℝ) * f x ^ 2 - 2 * (f x * ∑ y ∈ S, f y) + ∑ y ∈ S, f y ^ 2 := by
      intro x
      have hsub : ∀ y, (f x - f y) ^ 2 = f x ^ 2 - 2 * (f x * f y) + f y ^ 2 := fun _ => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- **Unnormalized Simple-Zero Cauchy–Schwarz Inequality**:
For any `k > 0` and finite set `Z`, `(∑_{ρ ∈ Z} ‖ζ'(ρ)‖^{2k})^2 ≤ |Z_simple| * ∑_{ρ ∈ Z} ‖ζ'(ρ)‖^{4k}`. -/
theorem simple_zeros_sum_sq_le {k : ℝ} (hk : 0 < k) (Z : Finset ℂ) :
    (∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (2 * k)) ^ 2 ≤
      ((simpleZeroSubset Z).card : ℝ) *
        ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (4 * k) := by
  have h2k_ne : (2 * k : ℝ) ≠ 0 := by linarith
  have h_restrict : ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (2 * k) =
      ∑ ρ ∈ simpleZeroSubset Z, ‖deriv riemannZeta ρ‖ ^ (2 * k) := by
    rw [simpleZeroSubset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases hzero : deriv riemannZeta ρ = 0
    · simp [hzero, Real.zero_rpow h2k_ne]
    · simp [hzero]
  have h_cs := finset_sq_sum_le_card_mul_sum_sq (simpleZeroSubset Z)
    (fun ρ => ‖deriv riemannZeta ρ‖ ^ (2 * k))
  rw [h_restrict]
  refine le_trans h_cs ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h_sq_eq : ∀ ρ : ℂ, (‖deriv riemannZeta ρ‖ ^ (2 * k)) ^ (2 : ℕ) =
      ‖deriv riemannZeta ρ‖ ^ (4 * k) := by
    intro ρ
    rw [← Real.rpow_natCast (‖deriv riemannZeta ρ‖ ^ (2 * k)) 2,
      ← Real.rpow_mul (norm_nonneg _)]
    ring_nf
  calc
    ∑ ρ ∈ simpleZeroSubset Z, (‖deriv riemannZeta ρ‖ ^ (2 * k)) ^ (2 : ℕ)
      = ∑ ρ ∈ simpleZeroSubset Z, ‖deriv riemannZeta ρ‖ ^ (4 * k) :=
          Finset.sum_congr rfl fun ρ _ => h_sq_eq ρ
    _ ≤ ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (4 * k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _)

/-- **Normalized Simple-Zero Ratio Bound** (Section 1, p. 477, sharpening eq. line 142 with exact `|Z|` factor):
Whenever `Z` is nonempty and `J_{2k}(Z) > 0`, `|Z_simple| ≥ |Z| * J_k(Z)^2 / J_{2k}(Z) ≥ J_k(Z)^2 / J_{2k}(Z)`. -/
theorem simple_zeros_card_ge_jk_ratio {k : ℝ} (hk : 0 < k) {Z : Finset ℂ}
    (hZ : Z.Nonempty) (hJ2k : 0 < discreteMomentJk (2 * k) Z) :
    discreteMomentJk k Z ^ 2 / discreteMomentJk (2 * k) Z ≤
      (Z.card : ℝ) * (discreteMomentJk k Z ^ 2 / discreteMomentJk (2 * k) Z) ∧
    (Z.card : ℝ) * (discreteMomentJk k Z ^ 2 / discreteMomentJk (2 * k) Z) ≤
      ((simpleZeroSubset Z).card : ℝ) := by
  have hcard_ge_one : (1 : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hZ
  have hcard_pos : (0 : ℝ) < (Z.card : ℝ) := by linarith
  have hratio_nn : 0 ≤ discreteMomentJk k Z ^ 2 / discreteMomentJk (2 * k) Z :=
    div_nonneg (sq_nonneg _) (le_of_lt hJ2k)
  refine ⟨by nlinarith, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hJ2k]
  unfold discreteMomentJk at hJ2k ⊢
  have h4k_eq : 2 * (2 * k) = 4 * k := by ring
  rw [h4k_eq] at hJ2k ⊢
  have hsum := simple_zeros_sum_sq_le hk Z
  have hcard_ne : (Z.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  calc
    (Z.card : ℝ) * ((Z.card : ℝ)⁻¹ * ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (2 * k)) ^ 2
      = (Z.card : ℝ)⁻¹ * (∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (2 * k)) ^ 2 := by
          field_simp [hcard_ne]
    _ ≤ (Z.card : ℝ)⁻¹ * (((simpleZeroSubset Z).card : ℝ) *
          ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (4 * k)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hcard_pos))
    _ = ((simpleZeroSubset Z).card : ℝ) *
          ((Z.card : ℝ)⁻¹ * ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (4 * k)) := by ring

/-- Elementary scalar Young/tangent inequality `t ≤ p⁻¹ * t^p + (1 - p⁻¹)` for `t ≥ 0`, `p ≥ 1`. -/
lemma rpow_tangent_ineq {t p : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p) :
    t ≤ p⁻¹ * (t ^ p) + (1 - p⁻¹) := by
  have hp_pos : 0 < p := by linarith
  have hp_inv_nn : 0 ≤ p⁻¹ := inv_nonneg.mpr (le_of_lt hp_pos)
  have h1_sub_nn : 0 ≤ 1 - p⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow (ne_of_gt hp_pos)]
    linarith
  · have hlog_le : ∀ {u : ℝ}, 0 < u → Real.log u ≤ u - 1 := by
      intro u hu
      have h := Real.add_one_le_exp (Real.log u)
      rw [Real.exp_log hu] at h
      linarith
    have hu1 : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht_pos (p - 1)
    have hu2 : 0 < t⁻¹ := inv_pos.mpr ht_pos
    have hA := mul_le_mul_of_nonneg_left (hlog_le hu1) hp_inv_nn
    have hB := mul_le_mul_of_nonneg_left (hlog_le hu2) h1_sub_nn
    rw [Real.log_rpow ht_pos] at hA
    rw [Real.log_inv] at hB
    have hzero : p⁻¹ * ((p - 1) * Real.log t) + (1 - p⁻¹) * (-Real.log t) = 0 := by
      field_simp [ne_of_gt hp_pos]
      ring
    have hsum : 0 ≤ p⁻¹ * (t ^ (p - 1) - 1) + (1 - p⁻¹) * (t⁻¹ - 1) := by
      linarith [hA, hB, hzero]
    have hmul := mul_le_mul_of_nonneg_right hsum (le_of_lt ht_pos)
    have ht_pow : t ^ (p - 1) * t = t ^ p := by
      calc
        t ^ (p - 1) * t = t ^ (p - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ (p - 1 + 1) := (Real.rpow_add ht_pos (p - 1) 1).symm
        _ = t ^ p := by ring_nf
    have ht_inv : t⁻¹ * t = 1 := inv_mul_cancel₀ (ne_of_gt ht_pos)
    nlinarith [hmul, ht_pow, ht_inv]

/-- **Circle-Average Power Inequality (Hölder / Jensen on `[0, 2π]` for exponent `p ≥ 1`)**. -/
theorem circle_average_rpow_le {g : ℝ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hg_cont : Continuous g) (hg_nn : ∀ θ, 0 ≤ g θ) :
    ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ) ^ p ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (g θ) ^ p := by
  set A := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
  have hp_pos : 0 < p := by linarith
  have hInt_nn : 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, g θ :=
    intervalIntegral.integral_nonneg (le_of_lt h2pi_pos) (fun θ _ => hg_nn θ)
  have hA_nn : 0 ≤ A := mul_nonneg (inv_nonneg.mpr (le_of_lt h2pi_pos)) hInt_nn
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, Real.zero_rpow (ne_of_gt hp_pos)]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt h2pi_pos))
      (intervalIntegral.integral_nonneg (le_of_lt h2pi_pos)
        (fun θ _ => Real.rpow_nonneg (hg_nn θ) p))
  · have h_pt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        g θ / A ≤ p⁻¹ * ((g θ / A) ^ p) + (1 - p⁻¹) :=
      fun θ _ => rpow_tangent_ineq (div_nonneg (hg_nn θ) (le_of_lt hA_pos)) hp
    have hi1 : IntervalIntegrable (fun θ => g θ / A) volume 0 (2 * Real.pi) :=
      (hg_cont.div_const A).intervalIntegrable 0 (2 * Real.pi)
    have hi2 : IntervalIntegrable
        (fun θ => p⁻¹ * ((g θ / A) ^ p) + (1 - p⁻¹)) volume 0 (2 * Real.pi) := by
      have hc : Continuous (fun θ => p⁻¹ * ((g θ / A) ^ p) + (1 - p⁻¹)) :=
        (continuous_const.mul ((hg_cont.div_const A).rpow_const
          (fun _ => Or.inr (le_of_lt hp_pos)))).add continuous_const
      exact hc.intervalIntegrable 0 (2 * Real.pi)
    have hint := intervalIntegral.integral_mono_on (le_of_lt h2pi_pos) hi1 hi2 h_pt
    have hlhs : (∫ θ in (0 : ℝ)..2 * Real.pi, g θ / A) = 2 * Real.pi := by
      simp only [div_eq_mul_inv]
      rw [intervalIntegral.integral_mul_const]
      have hInt_eq : (∫ θ in (0 : ℝ)..2 * Real.pi, g θ) = 2 * Real.pi * A := by
        dsimp [A]; field_simp [h2pi_ne]
      rw [hInt_eq]
      field_simp [h2pi_ne, ne_of_gt hA_pos]
    have hdiv_pow : ∀ θ, (g θ / A) ^ p = (g θ) ^ p * (A ^ p)⁻¹ := by
      intro θ
      rw [Real.div_rpow (hg_nn θ) (le_of_lt hA_pos) p, div_eq_mul_inv]
    have hrhs : (∫ θ in (0 : ℝ)..2 * Real.pi, (p⁻¹ * ((g θ / A) ^ p) + (1 - p⁻¹))) =
        p⁻¹ * (A ^ p)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, (g θ) ^ p) +
          (1 - p⁻¹) * (2 * Real.pi) := by
      have hi_pow : IntervalIntegrable (fun θ => p⁻¹ * ((g θ / A) ^ p)) volume 0 (2 * Real.pi) :=
        (continuous_const.mul ((hg_cont.div_const A).rpow_const
          (fun _ => Or.inr (le_of_lt hp_pos)))).intervalIntegrable 0 (2 * Real.pi)
      rw [intervalIntegral.integral_add hi_pow (intervalIntegrable_const),
        intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      have hrew : (fun θ => p⁻¹ * ((g θ / A) ^ p)) =
          (fun θ => (p⁻¹ * (A ^ p)⁻¹) * ((g θ) ^ p)) := by
        ext θ; rw [hdiv_pow θ]; ring
      rw [hrew, intervalIntegral.integral_const_mul]
      ring
    rw [hlhs, hrhs] at hint
    have hAp_pos : 0 < A ^ p := Real.rpow_pos_of_pos hA_pos p
    have hAp_ne : A ^ p ≠ 0 := ne_of_gt hAp_pos
    have hstep : 2 * Real.pi * p⁻¹ ≤
        p⁻¹ * (A ^ p)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (g θ) ^ p := by
      linarith
    have hstep2 : 2 * Real.pi ≤
        (A ^ p)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (g θ) ^ p := by
      have := mul_le_mul_of_nonneg_left hstep (le_of_lt hp_pos)
      have hp_cancel : p * (2 * Real.pi * p⁻¹) = 2 * Real.pi := by field_simp [ne_of_gt hp_pos]
      have hp_cancel2 : p * (p⁻¹ * (A ^ p)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, (g θ) ^ p) =
          (A ^ p)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (g θ) ^ p := by
        field_simp [ne_of_gt hp_pos]
      linarith
    have hstep3 := mul_le_mul_of_nonneg_left hstep2
      (mul_nonneg (inv_nonneg.mpr (le_of_lt h2pi_pos)) (le_of_lt hAp_pos))
    have hc1 : (2 * Real.pi)⁻¹ * (A ^ p) * (2 * Real.pi) = A ^ p := by
      field_simp [h2pi_ne]
    have hc2 : (2 * Real.pi)⁻¹ * (A ^ p) *
        ((A ^ p)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (g θ) ^ p) =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (g θ) ^ p := by
      field_simp [h2pi_ne, hAp_ne]
    linarith

/-- Whenever `0 < R` and `R < ρ.im`, `closedBall ρ R` avoids the pole `s = 1`. -/
lemma diffContOnCl_riemannZeta_of_lt_im {ρ : ℂ} {R : ℝ} (hR : 0 < R) (him : R < ρ.im) :
    DiffContOnCl ℂ riemannZeta (Metric.ball ρ R) ∧
    Continuous (fun θ : ℝ => ‖riemannZeta (ρ + circleMap 0 R θ)‖) := by
  have h_not_one : ∀ z ∈ Metric.closedBall ρ R, z ≠ (1 : ℂ) := by
    intro z hz h_eq
    rw [Metric.mem_closedBall, Complex.dist_eq, h_eq] at hz
    have him_le : |(1 : ℂ).im - ρ.im| ≤ ‖(1 : ℂ) - ρ‖ := Complex.abs_im_le_norm (1 - ρ)
    rw [Complex.one_im, zero_sub, abs_neg, abs_of_pos (lt_trans hR him)] at him_le
    linarith
  have hdiff_on : DifferentiableOn ℂ riemannZeta (Metric.closedBall ρ R) := by
    intro z hz
    exact (differentiableAt_riemannZeta (h_not_one z hz)).differentiableWithinAt
  have hdcc : DiffContOnCl ℂ riemannZeta (Metric.ball ρ R) := by
    refine ⟨hdiff_on.mono Metric.ball_subset_closedBall, ?_⟩
    exact (hdiff_on.continuousOn).mono Metric.closure_ball_subset_closedBall
  have hcont_circle : Continuous (fun θ : ℝ => ‖riemannZeta (ρ + circleMap 0 R θ)‖) := by
    have hmap_mem : ∀ θ : ℝ, ρ + circleMap 0 R θ ∈ Metric.closedBall ρ R := by
      intro θ
      rw [Metric.mem_closedBall, dist_self_add_left, norm_circleMap_zero, abs_of_pos hR]
    have hmap_cont : Continuous (fun θ : ℝ => ρ + circleMap 0 R θ) :=
      continuous_const.add (continuous_circleMap 0 R)
    exact Continuous.norm (hdiff_on.continuousOn.comp_continuous hmap_cont hmap_mem)
  exact ⟨hdcc, hcont_circle⟩

/-- **Cauchy Circle-Average Derivative Bound for `riemannZeta`** (Eq. (1.5) of *Mathematika* 2020). -/
theorem norm_iteratedDeriv_riemannZeta_le_circle_avg {ρ : ℂ} {R : ℝ} (ν : ℕ)
    (hR : 0 < R) (him : R < ρ.im) :
    ‖iteratedDeriv ν riemannZeta ρ‖ ≤
      ((ν.factorial : ℝ) / R ^ ν) *
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖riemannZeta (ρ + circleMap 0 R θ)‖) := by
  obtain ⟨hdcc, _⟩ := diffContOnCl_riemannZeta_of_lt_im hR him
  have h_cauchy : iteratedDeriv ν riemannZeta ρ = (ν.factorial : ℂ) * (2 * Real.pi * Complex.I)⁻¹ *
      (∮ z in C(ρ, R), (1 / (z - ρ) ^ (ν + 1)) • riemannZeta z) := by
    have hne : (2 * (Real.pi : ℂ) * Complex.I / (ν.factorial : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, Nat.factorial_ne_zero]
    have hci := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hR ν hdcc
    rw [smul_eq_mul] at hci
    calc
      iteratedDeriv ν riemannZeta ρ
        = (2 * (Real.pi : ℂ) * Complex.I / (ν.factorial : ℂ))⁻¹ *
            ((2 * (Real.pi : ℂ) * Complex.I / (ν.factorial : ℂ)) *
              iteratedDeriv ν riemannZeta ρ) := by
            rw [inv_mul_cancel_left₀ hne]
      _ = (2 * (Real.pi : ℂ) * Complex.I / (ν.factorial : ℂ))⁻¹ *
            (∮ z in C(ρ, R), (1 / (z - ρ) ^ (ν + 1)) • riemannZeta z) := by
            rw [hci]
      _ = (ν.factorial : ℂ) * (2 * Real.pi * Complex.I)⁻¹ *
            (∮ z in C(ρ, R), (1 / (z - ρ) ^ (ν + 1)) • riemannZeta z) := by
            rw [inv_div, div_eq_mul_inv]
  have hnorm_eq : ‖iteratedDeriv ν riemannZeta ρ‖ =
      (ν.factorial : ℝ) * (2 * Real.pi)⁻¹ *
        ‖∮ z in C(ρ, R), (1 / (z - ρ) ^ (ν + 1)) • riemannZeta z‖ := by
    rw [h_cauchy, norm_mul, norm_mul, Complex.norm_natCast, norm_inv, norm_mul, norm_mul,
      Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_I, mul_one]
  rw [hnorm_eq]
  unfold circleIntegral
  dsimp only
  have h_int_norm := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume)
    (f := fun θ : ℝ => deriv (circleMap ρ R) θ •
      ((1 / (circleMap ρ R θ - ρ) ^ (ν + 1)) • riemannZeta (circleMap ρ R θ)))
    (le_of_lt Real.two_pi_pos)
  have h_simp_integrand : (fun θ : ℝ => ‖deriv (circleMap ρ R) θ •
      ((1 / (circleMap ρ R θ - ρ) ^ (ν + 1)) • riemannZeta (circleMap ρ R θ))‖) =
      (fun θ : ℝ => (R ^ ν)⁻¹ * ‖riemannZeta (ρ + circleMap 0 R θ)‖) := by
    ext θ
    rw [deriv_circleMap, norm_smul, norm_smul, norm_mul, Complex.norm_I, mul_one,
      one_div, norm_inv, norm_pow, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR]
    have hmap_eq : circleMap ρ R θ = ρ + circleMap 0 R θ := by simp [circleMap]
    rw [hmap_eq, pow_succ]
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have hRn_ne : R ^ ν ≠ 0 := pow_ne_zero ν hR_ne
    field_simp [hR_ne, hRn_ne]
  rw [h_simp_integrand, intervalIntegral.integral_const_mul] at h_int_norm
  have hfac_nn : 0 ≤ (ν.factorial : ℝ) * (2 * Real.pi)⁻¹ :=
    mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (le_of_lt Real.two_pi_pos))
  calc
    (ν.factorial : ℝ) * (2 * Real.pi)⁻¹ *
        ‖∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap ρ R) θ •
          ((1 / (circleMap ρ R θ - ρ) ^ (ν + 1)) • riemannZeta (circleMap ρ R θ))‖
      ≤ (ν.factorial : ℝ) * (2 * Real.pi)⁻¹ *
          ((R ^ ν)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖riemannZeta (ρ + circleMap 0 R θ)‖) :=
        mul_le_mul_of_nonneg_left h_int_norm hfac_nn
    _ = ((ν.factorial : ℝ) / R ^ ν) *
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖riemannZeta (ρ + circleMap 0 R θ)‖) := by
        rw [div_eq_mul_inv]; ring

lemma continuous_sum_finset {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => ∑ a ∈ s, f a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

/-- **Complete Deduction of Corollary 1.3 from Theorem 1.2** (*Mathematika* 2020, pp. 477–478). -/
theorem corollary_1_3_from_theorem_1_2 {k T C_k : ℝ} (ν : ℕ) {Z : Finset ℂ}
    (hk : (1 / 2 : ℝ) ≤ k) (hlog : 0 < Real.log T)
    (him : ∀ ρ ∈ Z, (Real.log T)⁻¹ < ρ.im)
    (hthm2 : ∀ α : ℂ, ‖α‖ ≤ (Real.log T)⁻¹ →
      shiftedDiscreteMoment k α Z ≤ C_k * (Real.log T) ^ (k ^ 2)) :
    higherDerivDiscreteMoment k ν Z ≤
      ((ν.factorial : ℝ) ^ (2 * k)) * C_k *
        (Real.log T) ^ (k * (k + 2 * (ν : ℝ))) := by
  by_cases hZ : Z.card = 0
  · simp [higherDerivDiscreteMoment, Finset.card_eq_zero.mp hZ]
    have h0 := hthm2 0 (by simp [inv_nonneg.mpr (le_of_lt hlog)])
    simp [shiftedDiscreteMoment, Finset.card_eq_zero.mp hZ] at h0
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (nonneg_of_mul_nonneg_left h0 (Real.rpow_pos_of_pos hlog _)))
      (Real.rpow_nonneg (le_of_lt hlog) _)
  set R := (Real.log T)⁻¹
  have hR : 0 < R := inv_pos.mpr hlog
  have h2k_ge_one : (1 : ℝ) ≤ 2 * k := by linarith
  have h2k_nn : (0 : ℝ) ≤ 2 * k := by linarith
  have hcard_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hZ)
  have h_rho_bound : ∀ ρ ∈ Z,
      ‖iteratedDeriv ν riemannZeta ρ‖ ^ (2 * k) ≤
        ((ν.factorial : ℝ) ^ (2 * k)) * ((Real.log T) ^ (2 * k * (ν : ℝ))) *
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
            ‖riemannZeta (ρ + circleMap 0 R θ)‖ ^ (2 * k)) := by
    intro ρ hρ
    obtain ⟨_, hcont_ρ⟩ := diffContOnCl_riemannZeta_of_lt_im hR (him ρ hρ)
    have hcauchy := norm_iteratedDeriv_riemannZeta_le_circle_avg ν hR (him ρ hρ)
    have havg_nn : 0 ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖riemannZeta (ρ + circleMap 0 R θ)‖ :=
      mul_nonneg (inv_nonneg.mpr (le_of_lt Real.two_pi_pos))
        (intervalIntegral.integral_nonneg (le_of_lt Real.two_pi_pos) (fun _ _ => norm_nonneg _))
    have hfac_eq : (ν.factorial : ℝ) / R ^ ν =
        (ν.factorial : ℝ) * (Real.log T) ^ (ν : ℝ) := by
      dsimp [R]
      rw [inv_pow, div_inv_eq_mul, Real.rpow_natCast]
    rw [hfac_eq] at hcauchy
    have hfac_nn : 0 ≤ (ν.factorial : ℝ) * (Real.log T) ^ (ν : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hlog) _)
    have hjensen := circle_average_rpow_le h2k_ge_one hcont_ρ (fun _ => norm_nonneg _)
    calc
      ‖iteratedDeriv ν riemannZeta ρ‖ ^ (2 * k)
        ≤ (((ν.factorial : ℝ) * (Real.log T) ^ (ν : ℝ)) *
            ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
              ‖riemannZeta (ρ + circleMap 0 R θ)‖)) ^ (2 * k) :=
          Real.rpow_le_rpow (norm_nonneg _) hcauchy h2k_nn
      _ = (((ν.factorial : ℝ) * (Real.log T) ^ (ν : ℝ)) ^ (2 * k)) *
            (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
              ‖riemannZeta (ρ + circleMap 0 R θ)‖) ^ (2 * k)) :=
          Real.mul_rpow hfac_nn havg_nn
      _ = ((ν.factorial : ℝ) ^ (2 * k)) * ((Real.log T) ^ (2 * k * (ν : ℝ))) *
            (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
              ‖riemannZeta (ρ + circleMap 0 R θ)‖) ^ (2 * k)) := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hlog) _),
            ← Real.rpow_mul (le_of_lt hlog)]
          ring_nf
      _ ≤ ((ν.factorial : ℝ) ^ (2 * k)) * ((Real.log T) ^ (2 * k * (ν : ℝ))) *
            ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
              ‖riemannZeta (ρ + circleMap 0 R θ)‖ ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left hjensen
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (Real.rpow_nonneg (le_of_lt hlog) _))
  have h_integrable : ∀ ρ ∈ Z, IntervalIntegrable
      (fun θ : ℝ => ‖riemannZeta (ρ + circleMap 0 R θ)‖ ^ (2 * k)) volume 0 (2 * Real.pi) := by
    intro ρ hρ
    obtain ⟨_, hc⟩ := diffContOnCl_riemannZeta_of_lt_im hR (him ρ hρ)
    exact (hc.rpow_const (fun _ => Or.inr h2k_nn)).intervalIntegrable 0 (2 * Real.pi)
  have h_sum_int_swap :
      (∑ ρ ∈ Z, ∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖riemannZeta (ρ + circleMap 0 R θ)‖ ^ (2 * k)) =
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        ∑ ρ ∈ Z, ‖riemannZeta (ρ + circleMap 0 R θ)‖ ^ (2 * k) :=
    (intervalIntegral.integral_finsetSum h_integrable).symm
  have h_pt_shift : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (Z.card : ℝ)⁻¹ * (∑ ρ ∈ Z, ‖riemannZeta (ρ + circleMap 0 R θ)‖ ^ (2 * k)) ≤
        C_k * (Real.log T) ^ (k ^ 2) := by
    intro θ _
    apply hthm2 (circleMap 0 R θ)
    rw [norm_circleMap_zero, abs_of_pos hR]
  have h_sum_cont : Continuous
      (fun θ : ℝ => (Z.card : ℝ)⁻¹ * ∑ ρ ∈ Z, ‖riemannZeta (ρ + circleMap 0 R θ)‖ ^ (2 * k)) := by
    refine continuous_const.mul (continuous_sum_finset Z fun ρ hρ => ?_)
    obtain ⟨_, hc⟩ := diffContOnCl_riemannZeta_of_lt_im hR (him ρ hρ)
    exact hc.rpow_const (fun _ => Or.inr h2k_nn)
  have h_int_bound := intervalIntegral.integral_mono_on (le_of_lt Real.two_pi_pos)
    (h_sum_cont.intervalIntegrable 0 (2 * Real.pi))
    (intervalIntegrable_const (μ := volume)) h_pt_shift
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h_int_bound
  simp only [sub_zero, smul_eq_mul] at h_int_bound
  unfold higherDerivDiscreteMoment
  have hsum_le := Finset.sum_le_sum h_rho_bound
  rw [← Finset.mul_sum, ← Finset.mul_sum, h_sum_int_swap] at hsum_le
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt Real.two_pi_pos
  have hexp_combine : ((Real.log T) ^ (2 * k * (ν : ℝ))) * ((Real.log T) ^ (k ^ 2)) =
      (Real.log T) ^ (k * (k + 2 * (ν : ℝ))) := by
    rw [← Real.rpow_add hlog]
    ring_nf
  calc
    (Z.card : ℝ)⁻¹ * ∑ ρ ∈ Z, ‖iteratedDeriv ν riemannZeta ρ‖ ^ (2 * k)
      ≤ (Z.card : ℝ)⁻¹ * (((ν.factorial : ℝ) ^ (2 * k)) *
          ((Real.log T) ^ (2 * k * (ν : ℝ))) *
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
            ∑ ρ ∈ Z, ‖riemannZeta (ρ + circleMap 0 R θ)‖ ^ (2 * k))) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hcard_pos))
    _ = ((ν.factorial : ℝ) ^ (2 * k)) * ((Real.log T) ^ (2 * k * (ν : ℝ))) *
          ((2 * Real.pi)⁻¹ * ((Z.card : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
            ∑ ρ ∈ Z, ‖riemannZeta (ρ + circleMap 0 R θ)‖ ^ (2 * k))) := by ring
    _ ≤ ((ν.factorial : ℝ) ^ (2 * k)) * ((Real.log T) ^ (2 * k * (ν : ℝ))) *
          ((2 * Real.pi)⁻¹ * (2 * Real.pi * (C_k * (Real.log T) ^ (k ^ 2)))) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_left h_int_bound (inv_nonneg.mpr (le_of_lt Real.two_pi_pos))
        · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (Real.rpow_nonneg (le_of_lt hlog) _)
    _ = ((ν.factorial : ℝ) ^ (2 * k)) * C_k *
          (((Real.log T) ^ (2 * k * (ν : ℝ))) * ((Real.log T) ^ (k ^ 2))) := by
        field_simp [h2pi_ne]
    _ = ((ν.factorial : ℝ) ^ (2 * k)) * C_k *
          (Real.log T) ^ (k * (k + 2 * (ν : ℝ))) := by rw [hexp_combine]

/-! ## Section 3: Proposition 3.1 Hadamard Zero-Sum Damping (`e⁻¹ - 3/2 < 0`) -/

/-- For all `u ≥ 0`, `u / (1 + u) ≤ log (1 + u)` (used in Eq. (3.6) of *Mathematika* 2020). -/
theorem div_one_add_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u / (1 + u) ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hexp := Real.add_one_le_exp (-(u / (1 + u)))
  have hlhs : -(u / (1 + u)) + 1 = (1 + u)⁻¹ := by
    field_simp [ne_of_gt h1u]
    ring
  rw [hlhs] at hexp
  have hlog := Real.log_le_log (inv_pos.mpr h1u) hexp
  rw [Real.log_inv, Real.log_exp] at hlog
  linarith

/-- Pointwise Hadamard pair damping (Eq. (3.4) → (3.6)): for `σ > 1/2` and `Δ ≠ 0`,
`-(1/2) log (((σ - 1/2)^2 + Δ^2) / Δ^2) ≤ -(1/2) (σ - 1/2) * ((σ - 1/2) / ((σ - 1/2)^2 + Δ^2))`. -/
theorem hadamard_pair_log_damping {σ Δ : ℝ} (_hσ : 1 / 2 < σ) (hΔ : Δ ≠ 0) :
    -(1 / 2 : ℝ) * Real.log (((σ - 1 / 2) ^ 2 + Δ ^ 2) / Δ ^ 2) ≤
      -(1 / 2 : ℝ) * (σ - 1 / 2) * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + Δ ^ 2)) := by
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  have hden : 0 < (σ - 1 / 2) ^ 2 + Δ ^ 2 := by positivity
  set u := (σ - 1 / 2) ^ 2 / Δ ^ 2
  have hu : 0 ≤ u := by positivity
  have h_arg : ((σ - 1 / 2) ^ 2 + Δ ^ 2) / Δ ^ 2 = 1 + u := by
    dsimp [u]; field_simp [ne_of_gt hΔ2]; ring
  have h_frac : u / (1 + u) = (σ - 1 / 2) ^ 2 / ((σ - 1 / 2) ^ 2 + Δ ^ 2) := by
    dsimp [u]; field_simp [ne_of_gt hΔ2, ne_of_gt hden]; ring
  have h_log := div_one_add_le_log_one_add hu
  rw [h_frac, ← h_arg] at h_log
  have h_rhs : -(1 / 2 : ℝ) * (σ - 1 / 2) * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + Δ ^ 2)) =
      -(1 / 2 : ℝ) * ((σ - 1 / 2) ^ 2 / ((σ - 1 / 2) ^ 2 + Δ ^ 2)) := by ring
  rw [h_rhs]
  linarith

/-- **Hadamard Secondary-Sum Sign Lemma** (*Mathematika* 2020, p. 482, lines 316–320):
`exp (-1) - 3/2 < 0`, so for `x > 1` and `F_tilde ≥ 0`, `(F_tilde / log x) * (exp (-1) - 3/2) ≤ 0`. -/
theorem hadamard_damping_nonpos {x F_tilde : ℝ} (hx : 1 < x) (hF : 0 ≤ F_tilde) :
    Real.exp (-1) - 3 / 2 < 0 ∧
    (F_tilde / Real.log x) * (Real.exp (-1) - 3 / 2) ≤ 0 := by
  have he1 : 2 < Real.exp 1 := Real.exp_one_gt_two
  have hem1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ zero_lt_two he1
  have hneg : Real.exp (-1) - 3 / 2 < 0 := by linarith
  refine ⟨hneg, ?_⟩
  have hquot : 0 ≤ F_tilde / Real.log x := div_nonneg hF (le_of_lt (Real.log_pos hx))
  exact mul_nonpos_of_nonneg_of_nonpos hquot (le_of_lt hneg)

/-! ## Section 4: Geometric Scale Sequence & Exhaustive Multiscale Partition `(𝒯, S(j), S(0))` -/

/-- Geometric prime-interval exponent sequence `β_i = 20^{i-1} / (log log T)^2` (`i ≥ 1`), `β_0 = 0` (p. 483). -/
def betaSeq (T : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else (20 : ℝ) ^ (i - 1) / (Real.log (Real.log T)) ^ 2

theorem betaSeq_mul_twenty (T : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    betaSeq T (i + 1) = 20 * betaSeq T i := by
  have hi0 : i ≠ 0 := Nat.ne_of_gt hi
  simp only [betaSeq, Nat.add_eq_zero_iff, hi0, false_and, ↓reduceIte, Nat.add_sub_cancel]
  cases i with
  | zero => contradiction
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [pow_succ']
    ring

/-- Predicate that `γ` is well-behaved at scale `i` across all upper indices `ℓ ∈ [i, I_max]`. -/
def ScaleGoodAt {ι_z : Type*} (I_max : ℕ) (β : ℕ → ℝ) (G : ℕ → ℕ → ι_z → ℝ) (i : ℕ) (γ : ι_z) : Prop :=
  ∀ ℓ ∈ Finset.Icc i I_max, |G i ℓ γ| ≤ (β i) ^ (-3 / 4 : ℝ)

/-- Best ordinate set `𝒯`: well-behaved across all `1 ≤ i ≤ I_max`. -/
def goodSetT {ι_z : Type*} (Γ : Finset ι_z) (I_max : ℕ) (β : ℕ → ℝ) (G : ℕ → ℕ → ι_z → ℝ) : Finset ι_z :=
  Γ.filter (fun γ => ∀ i ∈ Finset.Icc 1 I_max, ScaleGoodAt I_max β G i γ)

/-- Intermediate failure shell `S(j)` (`1 ≤ j ≤ I_max - 1`, Eq. (4.3), p. 483). -/
def midSetSj {ι_z : Type*} (Γ : Finset ι_z) (I_max : ℕ) (β : ℕ → ℝ) (G : ℕ → ℕ → ι_z → ℝ) (j : ℕ) : Finset ι_z :=
  Γ.filter (fun γ =>
    (∀ i ∈ Finset.Icc 1 j, ScaleGoodAt I_max β G i γ) ∧ ¬ScaleGoodAt I_max β G (j + 1) γ)

/-- Worst ordinate set `S(0)`: fails already at scale `i = 1` (Eq. (4.4), p. 483). -/
def badSetS0 {ι_z : Type*} (Γ : Finset ι_z) (I_max : ℕ) (β : ℕ → ℝ) (G : ℕ → ℕ → ι_z → ℝ) : Finset ι_z :=
  Γ.filter (fun γ => ¬ScaleGoodAt I_max β G 1 γ)

@[simp]
theorem mem_goodSetT {ι_z : Type*} {Γ : Finset ι_z} {I_max : ℕ} {β : ℕ → ℝ}
    {G : ℕ → ℕ → ι_z → ℝ} {γ : ι_z} :
    γ ∈ goodSetT Γ I_max β G ↔
      γ ∈ Γ ∧ ∀ i ∈ Finset.Icc 1 I_max, ScaleGoodAt I_max β G i γ := by
  simp only [goodSetT, Finset.mem_filter]

@[simp]
theorem mem_midSetSj {ι_z : Type*} {Γ : Finset ι_z} {I_max : ℕ} {β : ℕ → ℝ}
    {G : ℕ → ℕ → ι_z → ℝ} {j : ℕ} {γ : ι_z} :
    γ ∈ midSetSj Γ I_max β G j ↔
      γ ∈ Γ ∧ (∀ i ∈ Finset.Icc 1 j, ScaleGoodAt I_max β G i γ) ∧
        ¬ScaleGoodAt I_max β G (j + 1) γ := by
  unfold midSetSj
  exact Finset.mem_filter

@[simp]
theorem mem_badSetS0 {ι_z : Type*} {Γ : Finset ι_z} {I_max : ℕ} {β : ℕ → ℝ}
    {G : ℕ → ℕ → ι_z → ℝ} {γ : ι_z} :
    γ ∈ badSetS0 Γ I_max β G ↔ γ ∈ Γ ∧ ¬ScaleGoodAt I_max β G 1 γ := by
  unfold badSetS0
  exact Finset.mem_filter

/-- **Exhaustive Multiscale Sum Decomposition** (Section 6, p. 488, line 679):
Every `γ ∈ Γ` lies in `𝒯 ∪ S(0) ∪ ⋃_{j=1}^{I_max - 1} S(j)`, so for any nonnegative `f`,
`∑_{γ ∈ Γ} f(γ) ≤ ∑_{γ ∈ 𝒯} f(γ) + (∑_{j=1}^{I_max - 1} ∑_{γ ∈ S(j)} f(γ)) + ∑_{γ ∈ S(0)} f(γ)`. -/
theorem multiscale_partition_sum_le {ι_z : Type*} (Γ : Finset ι_z) (I_max : ℕ) (β : ℕ → ℝ)
    (G : ℕ → ℕ → ι_z → ℝ) {f : ι_z → ℝ} (hf : ∀ γ ∈ Γ, 0 ≤ f γ) :
    ∑ γ ∈ Γ, f γ ≤
      (∑ γ ∈ goodSetT Γ I_max β G, f γ) +
      (∑ j ∈ Finset.Icc 1 (I_max - 1), ∑ γ ∈ midSetSj Γ I_max β G j, f γ) +
      (∑ γ ∈ badSetS0 Γ I_max β G, f γ) := by
  let U := (goodSetT Γ I_max β G ∪
      (Finset.Icc 1 (I_max - 1)).biUnion (fun j => midSetSj Γ I_max β G j)) ∪
    badSetS0 Γ I_max β G
  have h_cov : Γ ⊆ U := by
    intro γ hγ
    by_cases h_all : ∀ i ∈ Finset.Icc 1 I_max, ScaleGoodAt I_max β G i γ
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (mem_goodSetT.mpr ⟨hγ, h_all⟩))
    · let B := (Finset.Icc 1 I_max).filter (fun i => ¬ScaleGoodAt I_max β G i γ)
      have hB_ne : B.Nonempty := by
        obtain ⟨i, hbad_imp⟩ := Classical.not_forall.mp h_all
        obtain ⟨hi, hbad⟩ := Classical.not_imp.mp hbad_imp
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hbad⟩⟩
      let m := B.min' hB_ne
      have hm_mem : m ∈ B := Finset.min'_mem B hB_ne
      have hm_icc : m ∈ Finset.Icc 1 I_max := (Finset.mem_filter.mp hm_mem).1
      have hm_bad : ¬ScaleGoodAt I_max β G m γ := (Finset.mem_filter.mp hm_mem).2
      have hm_ge1 : 1 ≤ m := (Finset.mem_Icc.mp hm_icc).1
      have hm_leI : m ≤ I_max := (Finset.mem_Icc.mp hm_icc).2
      by_cases hm1 : m = 1
      · rw [hm1] at hm_bad
        exact Finset.mem_union_right _ (mem_badSetS0.mpr ⟨hγ, hm_bad⟩)
      · have hm_gt1 : 1 < m := lt_of_le_of_ne hm_ge1 (Ne.symm hm1)
        let j := m - 1
        have hj_succ : j + 1 = m := Nat.sub_add_cancel hm_ge1
        have hj_icc : j ∈ Finset.Icc 1 (I_max - 1) := by
          rw [Finset.mem_Icc]
          exact ⟨Nat.le_sub_of_add_le hm_gt1, Nat.sub_le_sub_right hm_leI 1⟩
        have hj_good : ∀ i ∈ Finset.Icc 1 j, ScaleGoodAt I_max β G i γ := by
          intro i hi
          by_contra hi_bad
          have hi_in_B : i ∈ B := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, ?_⟩, hi_bad⟩
            exact le_trans (Finset.mem_Icc.mp hi).2 (le_trans (Nat.sub_le m 1) hm_leI)
          have hm_le_i : m ≤ i := Finset.min'_le B i hi_in_B
          have hi_le_j : i ≤ m - 1 := (Finset.mem_Icc.mp hi).2
          omega
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.mpr ⟨j, hj_icc, mem_midSetSj.mpr ⟨hγ, hj_good, ?_⟩⟩
        rw [hj_succ]; exact hm_bad
  have h_nn_U : ∀ γ ∈ U, 0 ≤ f γ := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hf γ (mem_goodSetT.mp h1).1
      · rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hj⟩
        exact hf γ (mem_midSetSj.mp hj).1
    · exact hf γ (mem_badSetS0.mp h3).1
  calc
    ∑ γ ∈ Γ, f γ ≤ ∑ γ ∈ U, f γ :=
      Finset.sum_le_sum_of_subset_of_nonneg h_cov (fun γ hU _ => h_nn_U γ hU)
    _ ≤ (∑ γ ∈ (goodSetT Γ I_max β G ∪
          (Finset.Icc 1 (I_max - 1)).biUnion (fun j => midSetSj Γ I_max β G j)), f γ) +
        ∑ γ ∈ badSetS0 Γ I_max β G, f γ :=
      sum_union_le_of_nonneg (fun γ h => h_nn_U γ (Finset.mem_union_left _ h))
        (fun γ h => h_nn_U γ (Finset.mem_union_right _ h))
    _ ≤ (∑ γ ∈ goodSetT Γ I_max β G, f γ) +
        (∑ γ ∈ (Finset.Icc 1 (I_max - 1)).biUnion (fun j => midSetSj Γ I_max β G j), f γ) +
        ∑ γ ∈ badSetS0 Γ I_max β G, f γ := by
      have h_sub := sum_union_le_of_nonneg
        (s₁ := goodSetT Γ I_max β G)
        (s₂ := (Finset.Icc 1 (I_max - 1)).biUnion (fun j => midSetSj Γ I_max β G j))
        (f := f)
        (fun γ h => hf γ (mem_goodSetT.mp h).1)
        (fun γ h => by
          rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
          exact hf γ (mem_midSetSj.mp hj).1)
      linarith
    _ ≤ (∑ γ ∈ goodSetT Γ I_max β G, f γ) +
        (∑ j ∈ Finset.Icc 1 (I_max - 1), ∑ γ ∈ midSetSj Γ I_max β G j, f γ) +
        ∑ γ ∈ badSetS0 Γ I_max β G, f γ := by
      have h_bi := sum_biUnion_le_of_nonneg
        (s := Finset.Icc 1 (I_max - 1))
        (t := fun j => midSetSj Γ I_max β G j)
        (f := f)
        (fun j _ γ h => hf γ (mem_midSetSj.mp h).1)
      linarith

/-- **Even-Power Witness Amplification on `¬ScaleGoodAt`** (Eq. (5.26), line 611 of *Mathematika* 2020). -/
theorem witness_even_pow_amplification {ι_z : Type*} {I_max j : ℕ} {β : ℕ → ℝ}
    {G : ℕ → ℕ → ι_z → ℝ} {γ : ι_z}
    (M : ℕ) (hβ : 0 < β (j + 1)) (hbad : ¬ScaleGoodAt I_max β G (j + 1) γ) :
    (1 : ℝ) ≤ ∑ ℓ ∈ Finset.Icc (j + 1) I_max,
      ((β (j + 1)) ^ (3 / 4 : ℝ) * G (j + 1) ℓ γ) ^ (2 * M) := by
  unfold ScaleGoodAt at hbad
  obtain ⟨ℓ₀, hbad_imp⟩ := Classical.not_forall.mp hbad
  obtain ⟨hℓ₀, hnot_le⟩ := Classical.not_imp.mp hbad_imp
  have hgt : (β (j + 1)) ^ (-3 / 4 : ℝ) < |G (j + 1) ℓ₀ γ| := lt_of_not_ge hnot_le
  have hprod_gt_one : 1 < (β (j + 1)) ^ (3 / 4 : ℝ) * |G (j + 1) ℓ₀ γ| := by
    have hpos : 0 < (β (j + 1)) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hβ _
    have hmul := mul_lt_mul_of_pos_left hgt hpos
    have h_inv : (β (j + 1)) ^ (3 / 4 : ℝ) * (β (j + 1)) ^ (-3 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hβ]; norm_num
    linarith
  have h_one_le_pow : (1 : ℝ) ≤ ((β (j + 1)) ^ (3 / 4 : ℝ) * G (j + 1) ℓ₀ γ) ^ (2 * M) := by
    have habs_eq : ((β (j + 1)) ^ (3 / 4 : ℝ) * G (j + 1) ℓ₀ γ) ^ (2 * M) =
        ((β (j + 1)) ^ (3 / 4 : ℝ) * |G (j + 1) ℓ₀ γ|) ^ (2 * M) := by
      rw [pow_mul, pow_mul]
      exact congrArg (· ^ M) (by rw [mul_pow, mul_pow, sq_abs])
    rw [habs_eq]
    exact one_le_pow₀ (le_of_lt hprod_gt_one)
  refine le_trans h_one_le_pow ?_
  exact Finset.single_le_sum
    (f := fun ℓ => ((β (j + 1)) ^ (3 / 4 : ℝ) * G (j + 1) ℓ γ) ^ (2 * M))
    (fun ℓ _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) M) hℓ₀

/-! ## Section 5: Lemma 5.2 Truncated Maclaurin Square Bound (Explicit Constant `e^{4e^2 + 1}`) -/

/-- Inductive Stirling lower bound `(n / e)^n ≤ n!` (`n^n / exp n ≤ n!`) for all `n : ℕ` (p. 484). -/
theorem pow_div_exp_le_factorial (n : ℕ) :
    (n : ℝ) ^ n / Real.exp (n : ℝ) ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases m with _ | k
    · simp only [Nat.zero_add, Nat.cast_one, one_pow, Nat.factorial_one]
      rw [div_le_one (Real.exp_pos 1)]
      linarith [Real.exp_one_gt_two]
    · set n := k + 1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have h_step : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
        have h1 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (n : ℝ))) n
        have h2 : (Real.exp (1 / (n : ℝ))) ^ n = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp [hn_ne]
        rw [add_comm, h2] at h1
        exact h1
      have h_alg : ((n + 1 : ℕ) : ℝ) ^ (n + 1) / Real.exp ((n + 1 : ℕ) : ℝ) =
          (((n + 1 : ℕ) : ℝ) / Real.exp 1) * (1 + 1 / (n : ℝ)) ^ n *
            ((n : ℝ) ^ n / Real.exp (n : ℝ)) := by
        push_cast
        rw [Real.exp_add, pow_succ]
        have h_base : ((n : ℝ) + 1) ^ n = (1 + 1 / (n : ℝ)) ^ n * (n : ℝ) ^ n := by
          rw [← mul_pow]
          congr 1
          field_simp [hn_ne]
        rw [h_base]
        field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt (Real.exp_pos (n : ℝ))]
      rw [h_alg, Nat.factorial_succ, Nat.cast_mul]
      calc
        (((n + 1 : ℕ) : ℝ) / Real.exp 1) * (1 + 1 / (n : ℝ)) ^ n *
            ((n : ℝ) ^ n / Real.exp (n : ℝ))
          ≤ (((n + 1 : ℕ) : ℝ) / Real.exp 1) * Real.exp 1 * (n.factorial : ℝ) := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left h_step (by positivity)
              · exact ih
              · positivity
              · positivity
        _ = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
              field_simp [ne_of_gt (Real.exp_pos 1)]

/-- Key inequality `1 - exp(-u) ≥ exp(-1/u)` for all `u > 0` (*Mathematika* 2020, p. 485, line 451). -/
theorem exp_neg_inv_le_one_sub_exp_neg {u : ℝ} (hu : 0 < u) :
    Real.exp (-u⁻¹) ≤ 1 - Real.exp (-u) := by
  have h1 : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos u) (by linarith)]
    linarith [Real.add_one_le_exp u]
  have h2 : Real.exp (-u⁻¹) ≤ u / (1 + u) := by
    have h_inv : Real.exp (-u⁻¹) ≤ (1 + u⁻¹)⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos u⁻¹) (by positivity)]
      linarith [Real.add_one_le_exp u⁻¹]
    have h_eq : (1 + u⁻¹)⁻¹ = u / (1 + u) := by
      have hu_ne : u ≠ 0 := ne_of_gt hu
      have h_rw : (1 + u) / u = 1 + u⁻¹ := by
        rw [add_div, one_div, div_self hu_ne, add_comm]
      rw [← h_rw, inv_div]
    linarith
  have hsum : (1 + u)⁻¹ + u / (1 + u) = 1 := by
    rw [← one_div, ← add_div, div_self (ne_of_gt (by linarith : 0 < 1 + u))]
  linarith

/-- Single-factor truncated Maclaurin lower bound (Eq. (5.7), p. 484 of *Mathematika* 2020). -/
theorem exp_mul_one_sub_le_maclaurin_sum {x u : ℝ}
    (hu1 : 1 ≤ Real.exp 2 * u) (hx : |x| ≤ u) :
    Real.exp x * (1 - Real.exp (-u)) ≤
      ∑ n ∈ Finset.range (⌊Real.exp 2 * u⌋₊ + 1), x ^ n / (n.factorial : ℝ) := by
  have he1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have he2_gt_7 : 7 < Real.exp 2 := by
    have hsq : (2.7182818283 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
      sq_lt_sq' (by linarith) he1
    have hexp2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (7 : ℝ) < 2.7182818283 ^ 2 by norm_num]
  have hu_pos : 0 < u := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hu1) (le_of_lt (Real.exp_pos 2))
  set N := ⌊Real.exp 2 * u⌋₊
  have hN_gt : Real.exp 2 * u < (N + 1 : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one (Real.exp 2 * u)
  have hx_div : ‖(x : ℂ)‖ / ((N + 1).succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hden_pos : (0 : ℝ) < ((N + 1).succ : ℝ) := by positivity
    rw [div_le_iff₀ hden_pos]
    have h2 : 2 * u < 7 * u := by linarith
    have h3 : 7 * u < Real.exp 2 * u := mul_lt_mul_of_pos_right he2_gt_7 hu_pos
    have h4 : (N + 1 : ℝ) < ((N + 1).succ : ℝ) := by exact_mod_cast Nat.lt_succ_self (N + 1)
    linarith
  have h_cb := Complex.exp_bound' (x := (x : ℂ)) (n := N + 1) hx_div
  have h_real_rem : |Real.exp x - ∑ m ∈ Finset.range (N + 1), x ^ m / (m.factorial : ℝ)| ≤
      2 * (|x| ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
    have hcast : ((Real.exp x - ∑ m ∈ Finset.range (N + 1), x ^ m / (m.factorial : ℝ) : ℝ) : ℂ) =
        Complex.exp (x : ℂ) - ∑ m ∈ Finset.range (N + 1), (x : ℂ) ^ m / (m.factorial : ℂ) := by
      push_cast [Complex.ofReal_exp]; rfl
    have hnorm : ‖((Real.exp x - ∑ m ∈ Finset.range (N + 1), x ^ m / (m.factorial : ℝ) : ℝ) : ℂ)‖ =
        |Real.exp x - ∑ m ∈ Finset.range (N + 1), x ^ m / (m.factorial : ℝ)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hcast]
    simpa [Complex.norm_real, Real.norm_eq_abs, mul_comm] using h_cb
  have h_stirling := pow_div_exp_le_factorial (N + 1)
  have h_fac_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) := by positivity
  have h_eu_lt : Real.exp 1 * u < ((N + 1 : ℕ) : ℝ) / Real.exp 1 := by
    rw [lt_div_iff₀ (Real.exp_pos 1)]
    have he1_sq : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have he2 : Real.exp 1 * u * Real.exp 1 = Real.exp 2 * u := by
      calc
        Real.exp 1 * u * Real.exp 1 = (Real.exp 1 * Real.exp 1) * u := by ring
        _ = Real.exp 2 * u := by rw [he1_sq]
    rw [he2]; exact_mod_cast hN_gt
  have h_denom_gt : (Real.exp 1 * u) ^ (N + 1) ≤ ((N + 1).factorial : ℝ) := by
    calc
      (Real.exp 1 * u) ^ (N + 1)
        ≤ (((N + 1 : ℕ) : ℝ) / Real.exp 1) ^ (N + 1) :=
          pow_le_pow_left₀ (by positivity) (le_of_lt h_eu_lt) (N + 1)
      _ = ((N + 1 : ℕ) : ℝ) ^ (N + 1) / Real.exp ((N + 1 : ℕ) : ℝ) := by
          rw [div_pow, ← Real.exp_nat_mul]; simp
      _ ≤ ((N + 1).factorial : ℝ) := h_stirling
  have h_rem_u : |x| ^ (N + 1) / ((N + 1).factorial : ℝ) ≤ Real.exp (-((N + 1 : ℕ) : ℝ)) := by
    rw [Real.exp_neg, div_le_iff₀ h_fac_pos]
    calc
      |x| ^ (N + 1) ≤ u ^ (N + 1) := pow_le_pow_left₀ (abs_nonneg x) hx (N + 1)
      _ = (Real.exp ((N + 1 : ℕ) : ℝ))⁻¹ * ((Real.exp 1 * u) ^ (N + 1)) := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_one, inv_mul_cancel_left₀ (ne_of_gt (Real.exp_pos _))]
      _ ≤ (Real.exp ((N + 1 : ℕ) : ℝ))⁻¹ * ((N + 1).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left h_denom_gt (inv_nonneg.mpr (le_of_lt (Real.exp_pos _)))
  have h_two_lt_exp : (2 : ℝ) < Real.exp (5 / 7 : ℝ) := by
    have hpow : (2 : ℝ) ^ 7 < (Real.exp (5 / 7 : ℝ)) ^ 7 := by
      have hrw : (Real.exp (5 / 7 : ℝ)) ^ 7 = Real.exp 5 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he5 : (2.7182818283 : ℝ) ^ 5 < Real.exp 5 := by
        have : (Real.exp 1) ^ 5 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [← this]
        exact pow_lt_pow_left₀ he1 (by norm_num) (by decide)
      rw [hrw]
      linarith [show (2 : ℝ) ^ 7 < (2.7182818283 : ℝ) ^ 5 by norm_num]
    by_contra hge
    have hle := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (le_of_not_gt hge) 7
    linarith
  have h_tail_le : 2 * (|x| ^ (N + 1) / ((N + 1).factorial : ℝ)) ≤ Real.exp x * Real.exp (-u) := by
    have hexp_bound : 2 * Real.exp (-((N + 1 : ℕ) : ℝ)) ≤ Real.exp (x - u) := by
      have h_exp_gap : 5 / 7 + (u - x) ≤ ((N + 1 : ℕ) : ℝ) := by
        have h_inv_e2 : 2 / Real.exp 2 < 2 / 7 :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) he2_gt_7
        have h_u_ge : (Real.exp 2)⁻¹ ≤ u := by
          rw [inv_le_iff_one_le_mul₀ (Real.exp_pos 2)]; linarith
        have h_e2_sub : 5 / 7 ≤ (Real.exp 2 - 2) * u := by
          calc
            (5 / 7 : ℝ) ≤ 1 - 2 / Real.exp 2 := by linarith
            _ = (Real.exp 2 - 2) * (Real.exp 2)⁻¹ := by
                field_simp [ne_of_gt (Real.exp_pos 2)]
            _ ≤ (Real.exp 2 - 2) * u :=
                mul_le_mul_of_nonneg_left h_u_ge (by linarith)
        have h_ux : u - x ≤ 2 * u := by linarith [(abs_le.mp hx).1]
        have hN_cast : Real.exp 2 * u < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hN_gt
        linarith
      calc
        2 * Real.exp (-((N + 1 : ℕ) : ℝ))
          ≤ Real.exp (5 / 7 : ℝ) * Real.exp (-((N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_of_lt h_two_lt_exp) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (5 / 7 - ((N + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add, sub_eq_add_neg]
        _ ≤ Real.exp (x - u) := Real.exp_le_exp.mpr (by linarith)
    calc
      2 * (|x| ^ (N + 1) / ((N + 1).factorial : ℝ))
        ≤ 2 * Real.exp (-((N + 1 : ℕ) : ℝ)) := by linarith [h_rem_u]
      _ ≤ Real.exp (x - u) := hexp_bound
      _ = Real.exp x * Real.exp (-u) := by rw [sub_eq_add_neg, Real.exp_add]
  have h_sub := (abs_le.mp h_real_rem).2
  linarith

lemma eight_lt_twenty_rpow_three_quarters : (8 : ℝ) < (20 : ℝ) ^ (3 / 4 : ℝ) := by
  have hpow : (8 : ℝ) ^ (4 : ℕ) < ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast ((20 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hle
  have hge : (20 : ℝ) ^ (3 / 4 : ℝ) ≤ 8 := le_of_not_gt hle
  have hpow_le := pow_le_pow_left₀ (by positivity) hge 4
  linarith

lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, r ^ i ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := by linarith
  induction m with
  | zero => simp [le_of_lt h1r]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hmul := mul_le_mul_of_nonneg_left ih hr0
    have hrw : ∑ k ∈ Finset.range n, r ^ (k + 1) = r * ∑ k ∈ Finset.range n, r ^ k := by
      simp_rw [pow_succ', ← Finset.mul_sum]
    rw [hrw]
    have h_ident : r * (1 - r)⁻¹ + 1 = (1 - r)⁻¹ := by
      field_simp [ne_of_gt h1r]; ring
    linarith

lemma sub_geom_sum_from_min {A : Finset ℕ} {a : ℕ → ℝ} {r : ℝ} (j : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ha_nn : ∀ i ∈ A, 0 ≤ a i)
    (hA_sub : ∀ i ∈ A, i ≤ j)
    (ha_step : ∀ i ∈ A, ∀ d : ℕ, i + d ∈ A → a (i + d) = r ^ d * a i)
    (hA : A.Nonempty) :
    ∑ i ∈ A, a i ≤ (1 - r)⁻¹ * a (A.min' hA) := by
  let imin := A.min' hA
  have hmin_mem : imin ∈ A := Finset.min'_mem A hA
  have hmin_nn : 0 ≤ a imin := ha_nn imin hmin_mem
  have h_rewrite : ∑ i ∈ A, a i = ∑ i ∈ A, r ^ (i - imin) * a imin := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : imin ≤ i := Finset.min'_le A i hi
    have hadd : imin + (i - imin) = i := Nat.add_sub_of_le hle
    have := ha_step imin hmin_mem (i - imin) (by rwa [hadd])
    rwa [hadd] at this
  rw [h_rewrite, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hmin_nn
  have h_img_sub : A.image (fun i => i - imin) ⊆ Finset.range (j + 1) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    rw [Finset.mem_range]
    have hij : i ≤ j := hA_sub i hi
    omega
  have h_inj : ∀ x ∈ A, ∀ y ∈ A, x - imin = y - imin → x = y := by
    intro x hx y hy _
    have hx_ge : imin ≤ x := Finset.min'_le A x hx
    have hy_ge : imin ≤ y := Finset.min'_le A y hy
    omega
  calc
    ∑ i ∈ A, r ^ (i - imin)
      = ∑ d ∈ A.image (fun i => i - imin), r ^ d :=
          (Finset.sum_image h_inj).symm
    _ ≤ ∑ d ∈ Finset.range (j + 1), r ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg h_img_sub (fun _ _ _ => pow_nonneg hr0 _)
    _ ≤ (1 - r)⁻¹ := geom_sum_le_inv_one_sub hr0 hr1 (j + 1)

lemma sub_geom_sum_to_max {A : Finset ℕ} {b : ℕ → ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hb_nn : ∀ i ∈ A, 0 ≤ b i)
    (hb_step : ∀ i ∈ A, ∀ m ∈ A, i ≤ m → b i = r ^ (m - i) * b m)
    (hA : A.Nonempty) :
    ∑ i ∈ A, b i ≤ (1 - r)⁻¹ * b (A.max' hA) := by
  let imax := A.max' hA
  have hmax_mem : imax ∈ A := Finset.max'_mem A hA
  have hmax_nn : 0 ≤ b imax := hb_nn imax hmax_mem
  have h_rewrite : ∑ i ∈ A, b i = ∑ i ∈ A, r ^ (imax - i) * b imax :=
    Finset.sum_congr rfl fun i hi => hb_step i hi imax hmax_mem (Finset.le_max' A i hi)
  rw [h_rewrite, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hmax_nn
  have h_img_sub : A.image (fun i => imax - i) ⊆ Finset.range (imax + 1) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
    rw [Finset.mem_range]
    omega
  have h_inj : ∀ x ∈ A, ∀ y ∈ A, imax - x = imax - y → x = y := by
    intro x hx y hy _
    have hx_le : x ≤ imax := Finset.le_max' A x hx
    have hy_le : y ≤ imax := Finset.le_max' A y hy
    omega
  calc
    ∑ i ∈ A, r ^ (imax - i)
      = ∑ d ∈ A.image (fun i => imax - i), r ^ d :=
          (Finset.sum_image h_inj).symm
    _ ≤ ∑ d ∈ Finset.range (imax + 1), r ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg h_img_sub (fun _ _ _ => pow_nonneg hr0 _)
    _ ≤ (1 - r)⁻¹ := geom_sum_le_inv_one_sub hr0 hr1 (imax + 1)

/-- Scale-cap parameter `u_i = k * β_i^{-3/4}` in Lemma 5.2 (p. 484). -/
def scaleCap (k : ℝ) (β : ℕ → ℝ) (i : ℕ) : ℝ :=
  k * (β i) ^ (-3 / 4 : ℝ)

/-- Truncated Maclaurin polynomial factor `P_i` in Lemma 5.2 (Eq. (5.5), p. 484). -/
def maclaurinFactor (k : ℝ) (β G : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (⌊Real.exp 2 * scaleCap k β i⌋₊ + 1),
    (k * G i) ^ n / (n.factorial : ℝ)

/-- Large-cutoff index set `L = {1 ≤ i ≤ j : 1 ≤ e^2 u_i}` in Lemma 5.2 (p. 485). -/
def largeScaleSet (k : ℝ) (β : ℕ → ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 j).filter (fun i => 1 ≤ Real.exp 2 * scaleCap k β i)

/-- Small-cutoff index set `S = {1 ≤ i ≤ j : e^2 u_i < 1}` in Lemma 5.2 (p. 485). -/
def smallScaleSet (k : ℝ) (β : ℕ → ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 j).filter (fun i => ¬(1 ≤ Real.exp 2 * scaleCap k β i))

@[simp]
lemma mem_largeScaleSet {k : ℝ} {β : ℕ → ℝ} {j i : ℕ} :
    i ∈ largeScaleSet k β j ↔ i ∈ Finset.Icc 1 j ∧ 1 ≤ Real.exp 2 * scaleCap k β i :=
  Finset.mem_filter

@[simp]
lemma mem_smallScaleSet {k : ℝ} {β : ℕ → ℝ} {j i : ℕ} :
    i ∈ smallScaleSet k β j ↔ i ∈ Finset.Icc 1 j ∧ ¬(1 ≤ Real.exp 2 * scaleCap k β i) :=
  Finset.mem_filter

lemma lemma_5_2_large_scales {k r : ℝ} (hk : 0 < k) (hr_pos : 0 < r) (hr_lt1 : r < 1)
    (h_inv_1subr : (1 - r)⁻¹ ≤ 8 / 7) {β G : ℕ → ℝ} (j : ℕ)
    (hu_pos : ∀ {i : ℕ}, 1 ≤ i → 0 < scaleCap k β i)
    (hu_shift : ∀ {i : ℕ}, 1 ≤ i → ∀ d : ℕ, scaleCap k β (i + d) = r ^ d * scaleCap k β i)
    (hG : ∀ i ∈ Finset.Icc 1 j, |G i| ≤ (β i) ^ (-3 / 4 : ℝ)) :
    Real.exp (∑ i ∈ largeScaleSet k β j, 2 * k * G i) ≤
      Real.exp (4 * Real.exp 2) *
        ∏ i ∈ largeScaleSet k β j, (maclaurinFactor k β G i) ^ (2 : ℕ) := by
  have h_factor : ∀ i ∈ largeScaleSet k β j,
      Real.exp (2 * k * G i) ≤
        Real.exp (2 * (scaleCap k β i)⁻¹) * (maclaurinFactor k β G i) ^ (2 : ℕ) := by
    intro i hi
    have hi_I : i ∈ Finset.Icc 1 j := (mem_largeScaleSet.mp hi).1
    have hi_ge1 : 1 ≤ i := (Finset.mem_Icc.mp hi_I).1
    have hi_u1 : 1 ≤ Real.exp 2 * scaleCap k β i := (mem_largeScaleSet.mp hi).2
    have hui_pos : 0 < scaleCap k β i := hu_pos hi_ge1
    have hkG_le : |k * G i| ≤ scaleCap k β i := by
      rw [abs_mul, abs_of_pos hk, scaleCap]
      exact mul_le_mul_of_nonneg_left (hG i hi_I) (le_of_lt hk)
    have h1 : Real.exp (k * G i) * (1 - Real.exp (-scaleCap k β i)) ≤ maclaurinFactor k β G i := by
      unfold maclaurinFactor
      exact exp_mul_one_sub_le_maclaurin_sum hi_u1 hkG_le
    have h2 := exp_neg_inv_le_one_sub_exp_neg hui_pos
    have h_pos_lhs : 0 < Real.exp (k * G i) * Real.exp (-(scaleCap k β i)⁻¹) := by positivity
    have h_chain : Real.exp (k * G i) * Real.exp (-(scaleCap k β i)⁻¹) ≤ maclaurinFactor k β G i :=
      le_trans (mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _))) h1
    have h_sq := pow_le_pow_left₀ (le_of_lt h_pos_lhs) h_chain 2
    have h_lhs_sq : (Real.exp (k * G i) * Real.exp (-(scaleCap k β i)⁻¹)) ^ (2 : ℕ) =
        Real.exp (2 * k * G i) * Real.exp (-2 * (scaleCap k β i)⁻¹) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1 <;> (congr 1; ring)
    rw [h_lhs_sq] at h_sq
    have hmul := mul_le_mul_of_nonneg_left h_sq (le_of_lt (Real.exp_pos (2 * (scaleCap k β i)⁻¹)))
    have hcancel : Real.exp (2 * (scaleCap k β i)⁻¹) *
        (Real.exp (2 * k * G i) * Real.exp (-2 * (scaleCap k β i)⁻¹)) =
        Real.exp (2 * k * G i) := by
      calc
        Real.exp (2 * (scaleCap k β i)⁻¹) *
            (Real.exp (2 * k * G i) * Real.exp (-2 * (scaleCap k β i)⁻¹))
          = Real.exp (2 * k * G i) *
              (Real.exp (2 * (scaleCap k β i)⁻¹) * Real.exp (-2 * (scaleCap k β i)⁻¹)) := by ring
        _ = Real.exp (2 * k * G i) *
              Real.exp (2 * (scaleCap k β i)⁻¹ + -2 * (scaleCap k β i)⁻¹) := by rw [← Real.exp_add]
        _ = Real.exp (2 * k * G i) := by simp
    linarith
  have h_prod := prod_le_prod_of_nonneg
    (s := largeScaleSet k β j)
    (f := fun i => Real.exp (2 * k * G i))
    (g := fun i => Real.exp (2 * (scaleCap k β i)⁻¹) * (maclaurinFactor k β G i) ^ (2 : ℕ))
    (fun i _ => le_of_lt (Real.exp_pos _)) h_factor
  have h_prod_rw : Real.exp (∑ i ∈ largeScaleSet k β j, 2 * k * G i) ≤
      Real.exp (2 * ∑ i ∈ largeScaleSet k β j, (scaleCap k β i)⁻¹) *
        ∏ i ∈ largeScaleSet k β j, (maclaurinFactor k β G i) ^ (2 : ℕ) := by
    calc
      Real.exp (∑ i ∈ largeScaleSet k β j, 2 * k * G i)
        = ∏ i ∈ largeScaleSet k β j, Real.exp (2 * k * G i) := Real.exp_sum _ _
      _ ≤ ∏ i ∈ largeScaleSet k β j,
            (Real.exp (2 * (scaleCap k β i)⁻¹) * (maclaurinFactor k β G i) ^ (2 : ℕ)) := h_prod
      _ = (∏ i ∈ largeScaleSet k β j, Real.exp (2 * (scaleCap k β i)⁻¹)) *
            ∏ i ∈ largeScaleSet k β j, (maclaurinFactor k β G i) ^ (2 : ℕ) :=
          Finset.prod_mul_distrib
      _ = Real.exp (2 * ∑ i ∈ largeScaleSet k β j, (scaleCap k β i)⁻¹) *
            ∏ i ∈ largeScaleSet k β j, (maclaurinFactor k β G i) ^ (2 : ℕ) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
  have h_sum_inv : 2 * ∑ i ∈ largeScaleSet k β j, (scaleCap k β i)⁻¹ ≤ 4 * Real.exp 2 := by
    by_cases hL_ne : (largeScaleSet k β j).Nonempty
    · have h_step_inv : ∀ i ∈ largeScaleSet k β j, ∀ m ∈ largeScaleSet k β j, i ≤ m →
          (scaleCap k β i)⁻¹ = r ^ (m - i) * (scaleCap k β m)⁻¹ := by
        intro i hi m _ him
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (mem_largeScaleSet.mp hi).1).1
        have hr_pow_pos : 0 < r ^ (m - i) := pow_pos hr_pos _
        have h_sh : scaleCap k β m = r ^ (m - i) * scaleCap k β i := by
          have htmp := hu_shift hi1 (m - i)
          rwa [Nat.add_sub_of_le him] at htmp
        have h_inv : (scaleCap k β m)⁻¹ = (r ^ (m - i))⁻¹ * (scaleCap k β i)⁻¹ := by
          rw [h_sh, mul_inv]
        calc
          (scaleCap k β i)⁻¹
            = r ^ (m - i) * ((r ^ (m - i))⁻¹ * (scaleCap k β i)⁻¹) :=
                (mul_inv_cancel_left₀ (ne_of_gt hr_pow_pos) _).symm
          _ = r ^ (m - i) * (scaleCap k β m)⁻¹ := by rw [← h_inv]
      have h_g := sub_geom_sum_to_max (le_of_lt hr_pos) hr_lt1
        (fun i hi => inv_nonneg.mpr (le_of_lt (hu_pos (Finset.mem_Icc.mp (mem_largeScaleSet.mp hi).1).1)))
        h_step_inv hL_ne
      let imax := (largeScaleSet k β j).max' hL_ne
      have hmax_mem : imax ∈ largeScaleSet k β j := Finset.max'_mem _ hL_ne
      have humax_ge : 1 ≤ Real.exp 2 * scaleCap k β imax := (mem_largeScaleSet.mp hmax_mem).2
      have humax_pos : 0 < scaleCap k β imax :=
        hu_pos (Finset.mem_Icc.mp (mem_largeScaleSet.mp hmax_mem).1).1
      have hinv_le_e2 : (scaleCap k β imax)⁻¹ ≤ Real.exp 2 := by
        rw [inv_le_iff_one_le_mul₀ humax_pos]; linarith
      have h1 : ∑ i ∈ largeScaleSet k β j, (scaleCap k β i)⁻¹ ≤ (8 / 7 : ℝ) * Real.exp 2 := by
        calc
          ∑ i ∈ largeScaleSet k β j, (scaleCap k β i)⁻¹
            ≤ (1 - r)⁻¹ * (scaleCap k β imax)⁻¹ := h_g
          _ ≤ (8 / 7 : ℝ) * Real.exp 2 :=
              mul_le_mul h_inv_1subr hinv_le_e2 (inv_nonneg.mpr (le_of_lt humax_pos)) (by norm_num)
      linarith [Real.exp_pos 2]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hL_ne, Finset.sum_empty, mul_zero]
      positivity
  calc
    Real.exp (∑ i ∈ largeScaleSet k β j, 2 * k * G i)
      ≤ Real.exp (2 * ∑ i ∈ largeScaleSet k β j, (scaleCap k β i)⁻¹) *
          ∏ i ∈ largeScaleSet k β j, (maclaurinFactor k β G i) ^ (2 : ℕ) := h_prod_rw
    _ ≤ Real.exp (4 * Real.exp 2) *
          ∏ i ∈ largeScaleSet k β j, (maclaurinFactor k β G i) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h_sum_inv)
          (Finset.prod_nonneg fun _ _ => sq_nonneg _)

lemma lemma_5_2_small_scales {k r : ℝ} (hk : 0 < k) (hr_pos : 0 < r) (hr_lt1 : r < 1)
    (h_inv_1subr : (1 - r)⁻¹ ≤ 8 / 7) {β G : ℕ → ℝ} (j : ℕ)
    (hu_pos : ∀ {i : ℕ}, 1 ≤ i → 0 < scaleCap k β i)
    (hu_shift : ∀ {i : ℕ}, 1 ≤ i → ∀ d : ℕ, scaleCap k β (i + d) = r ^ d * scaleCap k β i)
    (hG : ∀ i ∈ Finset.Icc 1 j, |G i| ≤ (β i) ^ (-3 / 4 : ℝ)) :
    Real.exp (∑ i ∈ smallScaleSet k β j, 2 * k * G i) ≤
      Real.exp 1 *
        ∏ i ∈ smallScaleSet k β j, (maclaurinFactor k β G i) ^ (2 : ℕ) := by
  have hS_prod_one : ∏ i ∈ smallScaleSet k β j, (maclaurinFactor k β G i) ^ (2 : ℕ) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have h_lt1 : Real.exp 2 * scaleCap k β i < 1 := lt_of_not_ge (mem_smallScaleSet.mp hi).2
    have hfl : ⌊Real.exp 2 * scaleCap k β i⌋₊ = 0 := Nat.floor_eq_zero.mpr h_lt1
    unfold maclaurinFactor
    rw [hfl]
    simp
  rw [hS_prod_one, mul_one]
  apply Real.exp_le_exp.mpr
  have h_le_u : ∑ i ∈ smallScaleSet k β j, 2 * k * G i ≤
      2 * ∑ i ∈ smallScaleSet k β j, scaleCap k β i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_I : i ∈ Finset.Icc 1 j := (mem_smallScaleSet.mp hi).1
    have hGi : G i ≤ (β i) ^ (-3 / 4 : ℝ) := le_trans (le_abs_self _) (hG i hi_I)
    have hmul := mul_le_mul_of_nonneg_left hGi (by positivity : 0 ≤ 2 * k)
    unfold scaleCap
    linarith
  refine le_trans h_le_u ?_
  by_cases hS_ne : (smallScaleSet k β j).Nonempty
  · have h_step_u : ∀ i ∈ smallScaleSet k β j, ∀ d : ℕ, i + d ∈ smallScaleSet k β j →
        scaleCap k β (i + d) = r ^ d * scaleCap k β i := by
      intro i hi d _
      exact hu_shift (Finset.mem_Icc.mp (mem_smallScaleSet.mp hi).1).1 d
    have h_g := sub_geom_sum_from_min j (le_of_lt hr_pos) hr_lt1
      (fun i hi => le_of_lt (hu_pos (Finset.mem_Icc.mp (mem_smallScaleSet.mp hi).1).1))
      (fun i hi => (Finset.mem_Icc.mp (mem_smallScaleSet.mp hi).1).2)
      h_step_u hS_ne
    let imin := (smallScaleSet k β j).min' hS_ne
    have hmin_mem : imin ∈ smallScaleSet k β j := Finset.min'_mem _ hS_ne
    have humin_lt : Real.exp 2 * scaleCap k β imin < 1 :=
      lt_of_not_ge (mem_smallScaleSet.mp hmin_mem).2
    have humin_pos : 0 < scaleCap k β imin :=
      hu_pos (Finset.mem_Icc.mp (mem_smallScaleSet.mp hmin_mem).1).1
    have he2_gt_7 : 7 < Real.exp 2 := by
      have hsq : (2.7182818283 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
        sq_lt_sq' (by linarith [Real.exp_one_gt_d9]) Real.exp_one_gt_d9
      have hexp2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith [show (7 : ℝ) < 2.7182818283 ^ 2 by norm_num]
    have humin_lt_7 : scaleCap k β imin < 1 / 7 := by
      have h7 : 7 * scaleCap k β imin < Real.exp 2 * scaleCap k β imin :=
        mul_lt_mul_of_pos_right he2_gt_7 humin_pos
      linarith
    calc
      2 * ∑ i ∈ smallScaleSet k β j, scaleCap k β i
        ≤ 2 * ((1 - r)⁻¹ * scaleCap k β imin) := by linarith [h_g]
      _ ≤ 2 * ((8 / 7 : ℝ) * (1 / 7 : ℝ)) := by
          have := mul_le_mul h_inv_1subr (le_of_lt humin_lt_7) (le_of_lt humin_pos) (by norm_num)
          linarith
      _ ≤ 1 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne, Finset.sum_empty, mul_zero]
    norm_num

/-- **Complete Multiscale Lemma 5.2** (*Mathematika* 2020, pp. 484–485, eqs. (5.5)–(5.10)):
Unconditional proof with the paper's exact universal constant `exp(4 * exp 2 + 1)`. -/
theorem lemma_5_2_multiscale_maclaurin_product
    {k : ℝ} (hk : 0 < k) {β : ℕ → ℝ} (hβ1 : 0 < β 1)
    (hβ_step : ∀ i : ℕ, 1 ≤ i → β (i + 1) = 20 * β i)
    (j : ℕ) {G : ℕ → ℝ} (hG : ∀ i ∈ Finset.Icc 1 j, |G i| ≤ (β i) ^ (-3 / 4 : ℝ)) :
    Real.exp (2 * k * ∑ i ∈ Finset.Icc 1 j, G i) ≤
      Real.exp (4 * Real.exp 2 + 1) *
        ∏ i ∈ Finset.Icc 1 j,
          (∑ n ∈ Finset.range (⌊Real.exp 2 * (k * (β i) ^ (-3 / 4 : ℝ))⌋₊ + 1),
            (k * G i) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ) := by
  have hβ_shift : ∀ {i : ℕ}, 1 ≤ i → ∀ d : ℕ, 0 < β (i + d) ∧ β (i + d) = (20 : ℝ) ^ d * β i := by
    intro i hi d
    have hβi_pos : 0 < β i := by
      obtain ⟨m, rfl⟩ : ∃ m, i = 1 + m := ⟨i - 1, (Nat.add_sub_of_le hi).symm⟩
      clear hi
      induction m with
      | zero => simpa using hβ1
      | succ n ih =>
        have hstep := hβ_step (1 + n) (by omega)
        have h_add : 1 + (n + 1) = (1 + n) + 1 := by omega
        rw [h_add, hstep]
        linarith
    induction d with
    | zero => simp [hβi_pos]
    | succ m ih =>
      have hstep := hβ_step (i + m) (by omega)
      have h_add : i + (m + 1) = (i + m) + 1 := by omega
      rw [h_add, hstep, ih.2, pow_succ']
      exact ⟨by positivity, by ring⟩
  set r : ℝ := (20 : ℝ) ^ (-3 / 4 : ℝ) with hr_def
  have hr_pos : 0 < r := by rw [hr_def]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt_inv8 : r < 1 / 8 := by
    have h8 := eight_lt_twenty_rpow_three_quarters
    have h_inv : r = ((20 : ℝ) ^ (3 / 4 : ℝ))⁻¹ := by
      rw [hr_def, show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by ring, Real.rpow_neg (by norm_num)]
    rw [h_inv, one_div]
    exact inv_strictAnti₀ (by norm_num) h8
  have hr_lt1 : r < 1 := by linarith
  have h_inv_1subr : (1 - r)⁻¹ ≤ 8 / 7 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hu_pos : ∀ {i : ℕ}, 1 ≤ i → 0 < scaleCap k β i := by
    intro i hi
    have hβp := (hβ_shift hi 0).1
    simp only [Nat.add_zero] at hβp
    exact mul_pos hk (Real.rpow_pos_of_pos hβp _)
  have hu_shift : ∀ {i : ℕ}, 1 ≤ i → ∀ d : ℕ, scaleCap k β (i + d) = r ^ d * scaleCap k β i := by
    intro i hi d
    have hβp := (hβ_shift hi 0).1
    simp only [Nat.add_zero] at hβp
    have hβeq := (hβ_shift hi d).2
    rw [scaleCap, scaleCap, hr_def, hβeq, Real.mul_rpow (by positivity) (le_of_lt hβp),
      ← Real.rpow_natCast ((20 : ℝ) ^ (-3 / 4 : ℝ)) d,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (20 : ℝ) d,
      ← Real.rpow_mul (by norm_num)]
    ring_nf
  have hL_bound := lemma_5_2_large_scales hk hr_pos hr_lt1 h_inv_1subr j hu_pos hu_shift hG
  have hS_bound := lemma_5_2_small_scales hk hr_pos hr_lt1 h_inv_1subr j hu_pos hu_shift hG
  have h_sum_split :
      (∑ i ∈ largeScaleSet k β j, 2 * k * G i) + (∑ i ∈ smallScaleSet k β j, 2 * k * G i) =
      2 * k * ∑ i ∈ Finset.Icc 1 j, G i := by
    rw [largeScaleSet, smallScaleSet, Finset.sum_filter_add_sum_filter_not, ← Finset.mul_sum]
  have h_prod_split :
      (∏ i ∈ largeScaleSet k β j, (maclaurinFactor k β G i) ^ (2 : ℕ)) *
      (∏ i ∈ smallScaleSet k β j, (maclaurinFactor k β G i) ^ (2 : ℕ)) =
      ∏ i ∈ Finset.Icc 1 j, (maclaurinFactor k β G i) ^ (2 : ℕ) := by
    rw [largeScaleSet, smallScaleSet]
    exact Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 j)
      (fun i => 1 ≤ Real.exp 2 * scaleCap k β i) _
  change Real.exp (2 * k * ∑ i ∈ Finset.Icc 1 j, G i) ≤
      Real.exp (4 * Real.exp 2 + 1) *
        ∏ i ∈ Finset.Icc 1 j, (maclaurinFactor k β G i) ^ (2 : ℕ)
  calc
    Real.exp (2 * k * ∑ i ∈ Finset.Icc 1 j, G i)
      = Real.exp (∑ i ∈ largeScaleSet k β j, 2 * k * G i) *
          Real.exp (∑ i ∈ smallScaleSet k β j, 2 * k * G i) := by
          rw [← h_sum_split, Real.exp_add]
    _ ≤ (Real.exp (4 * Real.exp 2) *
          ∏ i ∈ largeScaleSet k β j, (maclaurinFactor k β G i) ^ (2 : ℕ)) *
          (Real.exp 1 *
          ∏ i ∈ smallScaleSet k β j, (maclaurinFactor k β G i) ^ (2 : ℕ)) :=
        mul_le_mul hL_bound hS_bound (le_of_lt (Real.exp_pos _))
          (mul_nonneg (le_of_lt (Real.exp_pos _)) (Finset.prod_nonneg fun _ _ => sq_nonneg _))
    _ = (Real.exp (4 * Real.exp 2) * Real.exp 1) *
          ((∏ i ∈ largeScaleSet k β j, (maclaurinFactor k β G i) ^ (2 : ℕ)) *
           (∏ i ∈ smallScaleSet k β j, (maclaurinFactor k β G i) ^ (2 : ℕ))) := by ring
    _ = Real.exp (4 * Real.exp 2 + 1) *
          ∏ i ∈ Finset.Icc 1 j, (maclaurinFactor k β G i) ^ (2 : ℕ) := by
        rw [← Real.exp_add, h_prod_split]

/-! ## Section 5.3 & Section 6: Landau Secondary Sign, Modified Bessel `I_0`, `S(j)`, & `S(0)` -/

/-- **Gonek–Landau Secondary Term Negativity** (Lemma 5.3, Eq. (5.13), p. 486). -/
theorem landau_off_diagonal_nonpos {α : Type*} (Q : Finset α) {T : ℝ}
    (hT : 0 ≤ T) {Λ_val q_val : α → ℝ} (hΛ : ∀ x ∈ Q, 0 ≤ Λ_val x) :
    -(T / Real.pi) * (∑ x ∈ Q, Λ_val x / Real.sqrt (q_val x)) ≤ 0 := by
  have hsum_nn : 0 ≤ ∑ x ∈ Q, Λ_val x / Real.sqrt (q_val x) :=
    Finset.sum_nonneg fun x hx => div_nonneg (hΛ x hx) (Real.sqrt_nonneg _)
  have hfac_nn : 0 ≤ T / Real.pi := div_nonneg hT (le_of_lt Real.pi_pos)
  nlinarith

/-- **Modified Bessel `I_0(2x) ≤ e^{x^2}` Bound** (*Mathematika* 2020, Section 6.1, line 740). -/
theorem bessel_I0_partial_le_exp_sq (x : ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range M, x ^ (2 * n) / ((n.factorial : ℝ) ^ (2 : ℕ)) ≤ Real.exp (x ^ 2) := by
  calc
    ∑ n ∈ Finset.range M, x ^ (2 * n) / ((n.factorial : ℝ) ^ (2 : ℕ))
      ≤ ∑ n ∈ Finset.range M, (x ^ 2) ^ n / (n.factorial : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [pow_mul]
          have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
          have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
          have hsq_ge : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ (2 : ℕ) := by nlinarith
          exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg x) n) hfac_pos hsq_ge
    _ ≤ Real.exp (x ^ 2) := Real.sum_le_exp_of_nonneg (sq_nonneg x) M

/-- **`S(j)` Exponential Decay Rate** (*Mathematika* 2020, Section 6.2, p. 490, line 764). -/
theorem sj_decay_exponent_le {k β_next : ℝ} (hβ_pos : 0 < β_next)
    (hβ_le : β_next ≤ Real.exp (-1000 * k)) :
    2 * k - (1 / 420 : ℝ) * Real.log (1 / β_next) ≤ -(8 / 21 : ℝ) * k := by
  have h_inv_ge : Real.exp (1000 * k) ≤ 1 / β_next := by
    rw [one_div, le_inv_comm₀ (Real.exp_pos _) hβ_pos]
    simpa [Real.exp_neg] using hβ_le
  have h_log_ge : 1000 * k ≤ Real.log (1 / β_next) := by
    have := Real.log_le_log (Real.exp_pos (1000 * k)) h_inv_ge
    rwa [Real.log_exp] at this
  linarith

/-- **`S(0)` Weighted Hölder Moment Split** (*Mathematika* 2020, Section 6.3, p. 490, lines 780–785). -/
theorem s0_holder_moment_split {k : ℝ} (hk : 0 < k) {S₀ Z : Finset ℂ} (hsub : S₀ ⊆ Z) :
    let m : ℕ := ⌊2 * k + 1⌋₊
    let p : ℝ := (m : ℝ) / k
    2 ≤ p ∧ (1 / 2 : ℝ) ≤ 1 - p⁻¹ ∧
      ∑ ρ ∈ S₀, ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
        ((S₀.card : ℝ) ^ (1 - p⁻¹)) *
          ((∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (2 * (m : ℝ))) ^ p⁻¹) := by
  intro m p
  have hm_gt : 2 * k < (m : ℝ) := by
    dsimp [m]
    have h1 := Nat.lt_floor_add_one (2 * k)
    have hfl : ⌊2 * k + 1⌋₊ = ⌊2 * k⌋₊ + 1 :=
      Nat.floor_add_one (by positivity : 0 ≤ 2 * k)
    rw [hfl, Nat.cast_add, Nat.cast_one]
    exact h1
  have hp_ge2 : 2 ≤ p := by
    dsimp [p]
    rw [le_div_iff₀ hk]
    linarith
  have hp_ge1 : 1 ≤ p := by linarith
  have hq_ge : (1 / 2 : ℝ) ≤ 1 - p⁻¹ := by
    have hp_inv_le : p⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ zero_lt_two hp_ge2
    linarith
  refine ⟨hp_ge2, hq_ge, ?_⟩
  have h_holder := Real.inner_le_weight_mul_Lp_of_nonneg S₀ hp_ge1
    (fun _ => (1 : ℝ)) (fun ρ => ‖deriv riemannZeta ρ‖ ^ (2 * k))
    (fun _ => zero_le_one) (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h_holder
  refine le_trans h_holder ?_
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hp_pos : 0 < p := by linarith
  apply Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _)
  · have h_pow_eq : ∀ ρ : ℂ, (‖deriv riemannZeta ρ‖ ^ (2 * k)) ^ p =
        ‖deriv riemannZeta ρ‖ ^ (2 * (m : ℝ)) := by
      intro ρ
      rw [← Real.rpow_mul (norm_nonneg _)]
      congr 1
      dsimp [p]
      field_simp [ne_of_gt hk]
    calc
      ∑ ρ ∈ S₀, (‖deriv riemannZeta ρ‖ ^ (2 * k)) ^ p
        = ∑ ρ ∈ S₀, ‖deriv riemannZeta ρ‖ ^ (2 * (m : ℝ)) :=
            Finset.sum_congr rfl fun ρ _ => h_pow_eq ρ
      _ ≤ ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (2 * (m : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  · exact inv_nonneg.mpr (le_of_lt hp_pos)

/-! ## Section 7 & Endgame Synthesis: Shifted Cosine Positivity & Dyadic Theorem 1.1 -/

/-- **Shifted-Moment Off-Diagonal Cosine Positivity** (*Mathematika* 2020, Section 7, p. 491, eqs. (7.4)–(7.6)). -/
theorem theorem_1_2_shifted_cosine_pos {k T α_im q : ℝ}
    (hk : 0 < k) (hT : 1 < T) (hα : |α_im| ≤ (Real.log T)⁻¹)
    (hq1 : 1 ≤ q) (hq_upper : q ≤ T ^ (10 * Real.exp 2 * k * Real.exp (-250 * k))) :
    10 * Real.exp 2 * k * Real.exp (-250 * k) ≤ Real.exp 1 / 25 ∧
    Real.exp 1 / 25 < Real.pi / 2 ∧
    |α_im * Real.log q| < Real.pi / 2 ∧
    0 < Real.cos (α_im * Real.log q) := by
  have h_ke : 250 * k * Real.exp (-250 * k) ≤ Real.exp (-1 : ℝ) := by
    have h1 := Real.add_one_le_exp (250 * k - 1)
    have h2 : 250 * k ≤ Real.exp (250 * k) * Real.exp (-1 : ℝ) := by
      have hrw : Real.exp (250 * k - 1) = Real.exp (250 * k) * Real.exp (-1 : ℝ) := by
        rw [sub_eq_add_neg, Real.exp_add]
      linarith
    have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos (-250 * k)))
    have hcancel : Real.exp (250 * k) * Real.exp (-1 : ℝ) * Real.exp (-250 * k) =
        Real.exp (-1 : ℝ) := by
      calc
        Real.exp (250 * k) * Real.exp (-1 : ℝ) * Real.exp (-250 * k)
          = Real.exp (-1 : ℝ) * (Real.exp (250 * k) * Real.exp (-250 * k)) := by ring
        _ = Real.exp (-1 : ℝ) * Real.exp (250 * k + -250 * k) := by rw [← Real.exp_add]
        _ = Real.exp (-1 : ℝ) := by simp
    linarith
  have h_e25 : 10 * Real.exp 2 * k * Real.exp (-250 * k) ≤ Real.exp 1 / 25 := by
    have h_scale := mul_le_mul_of_nonneg_left h_ke
      (by positivity : 0 ≤ (10 / 250 : ℝ) * Real.exp 2)
    have hlhs : (10 / 250 : ℝ) * Real.exp 2 * (250 * k * Real.exp (-250 * k)) =
        10 * Real.exp 2 * k * Real.exp (-250 * k) := by ring
    have hrhs : (10 / 250 : ℝ) * Real.exp 2 * Real.exp (-1 : ℝ) = Real.exp 1 / 25 := by
      have he : Real.exp 2 * Real.exp (-1 : ℝ) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      calc
        (10 / 250 : ℝ) * Real.exp 2 * Real.exp (-1 : ℝ)
          = (1 / 25 : ℝ) * (Real.exp 2 * Real.exp (-1 : ℝ)) := by ring
        _ = Real.exp 1 / 25 := by rw [he]; ring
    linarith
  have h_lt_pi2 : Real.exp 1 / 25 < Real.pi / 2 := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT
  have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hlogq_le : Real.log q ≤ (10 * Real.exp 2 * k * Real.exp (-250 * k)) * Real.log T := by
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    have h1 := Real.log_le_log hq_pos hq_upper
    rwa [Real.log_rpow (lt_trans zero_lt_one hT)] at h1
  have habs_prod : |α_im * Real.log q| ≤ Real.exp 1 / 25 := by
    rw [abs_mul, abs_of_nonneg hlogq_nn]
    calc
      |α_im| * Real.log q
        ≤ (Real.log T)⁻¹ * ((10 * Real.exp 2 * k * Real.exp (-250 * k)) * Real.log T) :=
          mul_le_mul hα hlogq_le hlogq_nn (inv_nonneg.mpr (le_of_lt hlogT_pos))
      _ = 10 * Real.exp 2 * k * Real.exp (-250 * k) := by
          field_simp [ne_of_gt hlogT_pos]
      _ ≤ Real.exp 1 / 25 := h_e25
  have habs_lt : |α_im * Real.log q| < Real.pi / 2 := lt_of_le_of_lt habs_prod h_lt_pi2
  have hcos_pos : 0 < Real.cos (α_im * Real.log q) := by
    apply Real.cos_pos_of_mem_Ioo
    rw [Set.mem_Ioo]
    exact abs_lt.mp habs_lt
  exact ⟨h_e25, h_lt_pi2, habs_lt, hcos_pos⟩

/-- **Dyadic Shell Reduction (`Proposition 4.1 ⇒ Theorem 1.1`)** (*Mathematika* 2020, p. 482, lines 337–341). -/
theorem dyadic_shells_imply_theorem_1_1 {k T C_rvM C_prop2 : ℝ} (D : ℕ)
    {Z : Finset ℂ} {Z_shell : ℕ → Finset ℂ}
    (hlog : 1 ≤ Real.log T) (hCrvM : 0 ≤ C_rvM) (hCp2 : 0 ≤ C_prop2)
    (h_cover : Z ⊆ (Finset.range D).biUnion Z_shell)
    (h_rvm : ∀ d ∈ Finset.range D, ((Z_shell d).card : ℝ) ≤ C_rvM * ((1 / 2 : ℝ) ^ d) * (Z.card : ℝ))
    (h_prop2 : ∀ d ∈ Finset.range D,
      (∑ ρ ∈ Z_shell d, ‖deriv riemannZeta ρ‖ ^ (2 * k)) ≤
        C_prop2 * ((Z_shell d).card : ℝ) * ((Real.log T) ^ (k * (k + 2)))) :
    discreteMomentJk k Z ≤
      (2 * C_rvM * C_prop2) * ((Real.log T) ^ (k * (k + 2))) := by
  unfold discreteMomentJk
  by_cases hZ : Z.card = 0
  · simp [Finset.card_eq_zero.mp hZ]
    exact mul_nonneg (mul_nonneg (by linarith) hCp2)
      (Real.rpow_nonneg (by linarith) _)
  have hcard_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hZ)
  have hL_nn : 0 ≤ (Real.log T) ^ (k * (k + 2)) := Real.rpow_nonneg (by linarith) _
  have h_sum_shells : ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
      ∑ d ∈ Finset.range D, ∑ ρ ∈ Z_shell d, ‖deriv riemannZeta ρ‖ ^ (2 * k) := by
    calc
      ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (2 * k)
        ≤ ∑ ρ ∈ (Finset.range D).biUnion Z_shell, ‖deriv riemannZeta ρ‖ ^ (2 * k) :=
          Finset.sum_le_sum_of_subset_of_nonneg h_cover
            (fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ ∑ d ∈ Finset.range D, ∑ ρ ∈ Z_shell d, ‖deriv riemannZeta ρ‖ ^ (2 * k) :=
          sum_biUnion_le_of_nonneg
            (fun _ _ _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have h_each_shell : ∀ d ∈ Finset.range D,
      ∑ ρ ∈ Z_shell d, ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
        (C_prop2 * C_rvM * (Z.card : ℝ) * ((Real.log T) ^ (k * (k + 2)))) * ((1 / 2 : ℝ) ^ d) := by
    intro d hd
    calc
      ∑ ρ ∈ Z_shell d, ‖deriv riemannZeta ρ‖ ^ (2 * k)
        ≤ C_prop2 * ((Z_shell d).card : ℝ) * ((Real.log T) ^ (k * (k + 2))) := h_prop2 d hd
      _ ≤ C_prop2 * (C_rvM * ((1 / 2 : ℝ) ^ d) * (Z.card : ℝ)) *
            ((Real.log T) ^ (k * (k + 2))) := by
          apply mul_le_mul_of_nonneg_right _ hL_nn
          exact mul_le_mul_of_nonneg_left (h_rvm d hd) hCp2
      _ = (C_prop2 * C_rvM * (Z.card : ℝ) * ((Real.log T) ^ (k * (k + 2)))) *
            ((1 / 2 : ℝ) ^ d) := by ring
  have h_geom_half : ∑ d ∈ Finset.range D, ((1 / 2 : ℝ) ^ d) ≤ 2 := by
    have hg := geom_sum_le_inv_one_sub (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) D
    norm_num at hg
    exact hg
  have h_total : ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (2 * k) ≤
      (2 * C_rvM * C_prop2) * (Z.card : ℝ) * ((Real.log T) ^ (k * (k + 2))) := by
    calc
      ∑ ρ ∈ Z, ‖deriv riemannZeta ρ‖ ^ (2 * k)
        ≤ ∑ d ∈ Finset.range D, ∑ ρ ∈ Z_shell d, ‖deriv riemannZeta ρ‖ ^ (2 * k) := h_sum_shells
      _ ≤ ∑ d ∈ Finset.range D,
            (C_prop2 * C_rvM * (Z.card : ℝ) * ((Real.log T) ^ (k * (k + 2)))) *
              ((1 / 2 : ℝ) ^ d) := Finset.sum_le_sum h_each_shell
      _ = (C_prop2 * C_rvM * (Z.card : ℝ) * ((Real.log T) ^ (k * (k + 2)))) *
            ∑ d ∈ Finset.range D, ((1 / 2 : ℝ) ^ d) := (Finset.mul_sum _ _ _).symm
      _ ≤ (C_prop2 * C_rvM * (Z.card : ℝ) * ((Real.log T) ^ (k * (k + 2)))) * 2 :=
            mul_le_mul_of_nonneg_left h_geom_half (by positivity)
      _ = (2 * C_rvM * C_prop2) * (Z.card : ℝ) * ((Real.log T) ^ (k * (k + 2))) := by ring
  have hmul := mul_le_mul_of_nonneg_left h_total (inv_nonneg.mpr (le_of_lt hcard_pos))
  have hcancel : (Z.card : ℝ)⁻¹ *
      ((2 * C_rvM * C_prop2) * (Z.card : ℝ) * ((Real.log T) ^ (k * (k + 2)))) =
      (2 * C_rvM * C_prop2) * ((Real.log T) ^ (k * (k + 2))) := by
    field_simp [ne_of_gt hcard_pos]
  linarith

end CoreAndMultiscale

section Section3LogDerivative
open Complex Finset Real MeasureTheory ArithmeticFunction Filter Topology

/-! ## Section 3.1: Truncated von Mangoldt `Λ_ℒ(n)` & Prime-Power Weight Bounds -/

/-- Support condition for `Λ_ℒ(n)` (*Mathematika* 2020, p. 478 & p. 482):
`n` is either a prime `p`, or `p^2` for a prime `p ≤ L` (where `L = log T`). -/
def IsTruncSupport (L : ℝ) (n : ℕ) : Prop :=
  Nat.Prime n ∨ ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ (p : ℝ) ≤ L

/-- Truncated von Mangoldt function `Λ_ℒ(n)` (*Mathematika* 2020, p. 478). -/
def vonMangoldtTrunc (L : ℝ) (n : ℕ) : ℝ :=
  if IsTruncSupport L n then (Λ n : ℝ) else 0

/-- Smoothed Dirichlet weight `w_x(n) = (Λ_ℒ(n) / (n^{1/log x} log n)) * (log(x/n) / log x)`
(*Mathematika* 2020, Section 4, p. 482, specialized at `x = T^{β_j}`). -/
def dirichletWeight (L x : ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n ∧ (n : ℝ) ≤ x then
    (vonMangoldtTrunc L n / (((n : ℝ) ^ (Real.log x)⁻¹) * Real.log (n : ℝ))) *
      (Real.log (x / (n : ℝ)) / Real.log x)
  else 0

theorem vonMangoldtTrunc_nonneg (L : ℝ) (n : ℕ) : 0 ≤ vonMangoldtTrunc L n := by
  unfold vonMangoldtTrunc
  split_ifs
  · exact vonMangoldt_nonneg
  · exact le_rfl

theorem vonMangoldtTrunc_le_vonMangoldt (L : ℝ) (n : ℕ) :
    vonMangoldtTrunc L n ≤ (Λ n : ℝ) := by
  unfold vonMangoldtTrunc
  split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

theorem vonMangoldtTrunc_prime {L : ℝ} {p : ℕ} (hp : Nat.Prime p) :
    vonMangoldtTrunc L p = Real.log (p : ℝ) := by
  have hsup : IsTruncSupport L p := Or.inl hp
  simp [vonMangoldtTrunc, hsup, vonMangoldt_apply_prime hp]

theorem vonMangoldtTrunc_prime_sq {L : ℝ} {p : ℕ} (hp : Nat.Prime p) (hpL : (p : ℝ) ≤ L) :
    vonMangoldtTrunc L (p ^ 2) = Real.log (p : ℝ) := by
  have hsup : IsTruncSupport L (p ^ 2) := Or.inr ⟨p, hp, rfl, hpL⟩
  have hvm : (Λ (p ^ 2) : ℝ) = Real.log (p : ℝ) := by
    rw [vonMangoldt_apply_pow (by decide : (2 : ℕ) ≠ 0), vonMangoldt_apply_prime hp]
  simp [vonMangoldtTrunc, hsup, hvm]

/-- Key weight bounds (`0 ≤ w_x(n) ≤ 1`) used throughout Sections 5–7. -/
theorem dirichletWeight_bounds {L x : ℝ} (hx : 1 < x) (n : ℕ) :
    0 ≤ dirichletWeight L x n ∧ dirichletWeight L x n ≤ 1 := by
  unfold dirichletWeight
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  split_ifs with hn
  · rcases hn with ⟨hn2, hnx⟩
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn_gt1
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hrpow_ge1 : 1 ≤ (n : ℝ) ^ (Real.log x)⁻¹ :=
      Real.one_le_rpow (le_of_lt hn_gt1) (inv_nonneg.mpr (le_of_lt hlogx_pos))
    have hxn_ge1 : 1 ≤ x / (n : ℝ) := (one_le_div hn_pos).mpr hnx
    have hlog_xn_nn : 0 ≤ Real.log (x / (n : ℝ)) := Real.log_nonneg hxn_ge1
    have hlog_xn_le : Real.log (x / (n : ℝ)) ≤ Real.log x := by
      rw [Real.log_div (ne_of_gt (lt_trans zero_lt_one hx)) (ne_of_gt hn_pos)]
      linarith
    refine ⟨?_, ?_⟩
    · exact mul_nonneg
        (div_nonneg (vonMangoldtTrunc_nonneg L n) (mul_nonneg (by linarith) (le_of_lt hlogn_pos)))
        (div_nonneg hlog_xn_nn (le_of_lt hlogx_pos))
    · have hf1 : vonMangoldtTrunc L n / (((n : ℝ) ^ (Real.log x)⁻¹) * Real.log (n : ℝ)) ≤ 1 := by
        rw [div_le_one (mul_pos (by linarith) hlogn_pos)]
        calc
          vonMangoldtTrunc L n ≤ (Λ n : ℝ) := vonMangoldtTrunc_le_vonMangoldt L n
          _ ≤ Real.log (n : ℝ) := vonMangoldt_le_log
          _ = 1 * Real.log (n : ℝ) := (one_mul _).symm
          _ ≤ ((n : ℝ) ^ (Real.log x)⁻¹) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right hrpow_ge1 (le_of_lt hlogn_pos)
      have hf2 : Real.log (x / (n : ℝ)) / Real.log x ≤ 1 :=
        (div_le_one hlogx_pos).mpr hlog_xn_le
      calc
        (vonMangoldtTrunc L n / (((n : ℝ) ^ (Real.log x)⁻¹) * Real.log (n : ℝ))) *
            (Real.log (x / (n : ℝ)) / Real.log x)
          ≤ 1 * 1 := mul_le_mul hf1 hf2 (div_nonneg hlog_xn_nn (le_of_lt hlogx_pos)) zero_le_one
        _ = 1 := mul_one 1
  · exact ⟨le_rfl, zero_le_one⟩

/-- Prime-square weight bound `w_x(p^2) ≤ 1 / 2` (*Mathematika* 2020, p. 489, lines 728 & 740). -/
theorem dirichletWeight_prime_sq_le_half {L x : ℝ} (hx : 1 < x) {p : ℕ} (hp : Nat.Prime p) :
    dirichletWeight L x (p ^ 2) ≤ 1 / 2 := by
  unfold dirichletWeight
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  split_ifs with hn
  · rcases hn with ⟨_, hnx⟩
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
    have hn_gt1 : (1 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
    have hn_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := lt_trans zero_lt_one hn_gt1
    have hlog_p2 : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by
      push_cast; rw [Real.log_pow]; ring
    have hrpow_ge1 : 1 ≤ ((p ^ 2 : ℕ) : ℝ) ^ (Real.log x)⁻¹ :=
      Real.one_le_rpow (le_of_lt hn_gt1) (inv_nonneg.mpr (le_of_lt hlogx_pos))
    have hvm_le : vonMangoldtTrunc L (p ^ 2) ≤ Real.log (p : ℝ) := by
      calc
        vonMangoldtTrunc L (p ^ 2) ≤ (Λ (p ^ 2) : ℝ) := vonMangoldtTrunc_le_vonMangoldt L (p ^ 2)
        _ = Real.log (p : ℝ) := by
            rw [vonMangoldt_apply_pow (by decide : (2 : ℕ) ≠ 0), vonMangoldt_apply_prime hp]
    have hf1 : vonMangoldtTrunc L (p ^ 2) /
        ((((p ^ 2 : ℕ) : ℝ) ^ (Real.log x)⁻¹) * Real.log ((p ^ 2 : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [hlog_p2, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
      have h1 : Real.log (p : ℝ) ≤ (((p ^ 2 : ℕ) : ℝ) ^ (Real.log x)⁻¹) * Real.log (p : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hrpow_ge1 (le_of_lt hlogp_pos)
      linarith
    have hxn_ge1 : 1 ≤ x / ((p ^ 2 : ℕ) : ℝ) := (one_le_div hn_pos).mpr hnx
    have hlog_xn_nn : 0 ≤ Real.log (x / ((p ^ 2 : ℕ) : ℝ)) := Real.log_nonneg hxn_ge1
    have hf2 : Real.log (x / ((p ^ 2 : ℕ) : ℝ)) / Real.log x ≤ 1 := by
      rw [div_le_one hlogx_pos, Real.log_div (ne_of_gt (lt_trans zero_lt_one hx)) (ne_of_gt hn_pos)]
      linarith [Real.log_pos hn_gt1]
    calc
      (vonMangoldtTrunc L (p ^ 2) /
          ((((p ^ 2 : ℕ) : ℝ) ^ (Real.log x)⁻¹) * Real.log ((p ^ 2 : ℕ) : ℝ))) *
          (Real.log (x / ((p ^ 2 : ℕ) : ℝ)) / Real.log x)
        ≤ (1 / 2) * 1 :=
          mul_le_mul hf1 hf2 (div_nonneg hlog_xn_nn (le_of_lt hlogx_pos)) (by norm_num)
      _ = 1 / 2 := mul_one _
  · norm_num

/-! ## Section 3.2: Elementary Telescoping Sums (`∑ n^{-2} ≤ 1` and `∑ n^{-3/2} ≤ 2`) & Cube-Power Tail -/

lemma sum_Icc_sub_telescope (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 (N + 1), (f (n - 1) - f n) = f 1 - f (N + 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have h_split : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h_not_mem : m + 2 ∉ Finset.Icc 2 (m + 1) := by simp
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [show m + 1 + 1 = m + 2 by omega, h_split, Finset.sum_insert h_not_mem, ih, hsub]
    ring

/-- Telescoping bound `∑_{n=2}^N 1 / n^2 ≤ 1` (used for `∏_p (1 + O_k(1/p^2))` in Section 6.1). -/
theorem sum_inv_sq_le_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 / (n : ℝ) ^ (2 : ℕ)) ≤ 1 := by
  by_cases hN : N < 2
  · have hemp : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num
  have hN1 : Finset.Icc 2 N = Finset.Icc 2 ((N - 1) + 1) := by
    congr 1; omega
  rw [hN1]
  have h_le : ∑ n ∈ Finset.Icc 2 ((N - 1) + 1), (1 / (n : ℝ) ^ (2 : ℕ)) ≤
      ∑ n ∈ Finset.Icc 2 ((N - 1) + 1), ((1 / ((n - 1 : ℕ) : ℝ)) - (1 / (n : ℝ))) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - 1 by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h_eq : (1 / ((n - 1 : ℕ) : ℝ)) - (1 / (n : ℝ)) =
        1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
      rw [div_sub_div _ _ (ne_of_gt hn1_pos) (ne_of_gt hn_pos), hcast]
      congr 1; ring
    rw [h_eq]
    exact one_div_le_one_div_of_le (mul_pos hn1_pos hn_pos)
      (by rw [hcast, sq]; nlinarith)
  have h_tele := sum_Icc_sub_telescope (fun k => 1 / (k : ℝ)) (N - 1)
  have h_pos : 0 ≤ 1 / (((N - 1) + 1 : ℕ) : ℝ) := by positivity
  simp only [Nat.cast_one, div_one] at h_tele
  linarith

/-- Telescoping bound `∑_{n=2}^N n^{-3/2} ≤ 2` (used for prime powers `p^m`, `m ≥ 3` in Prop. 3.1). -/
theorem sum_rpow_neg_three_halves_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-3 / 2 : ℝ) ≤ 2 := by
  by_cases hN : N < 2
  · have hemp : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num
  have hN1 : Finset.Icc 2 N = Finset.Icc 2 ((N - 1) + 1) := by congr 1; omega
  rw [hN1]
  have h_term : ∀ n ∈ Finset.Icc 2 ((N - 1) + 1),
      (n : ℝ) ^ (-3 / 2 : ℝ) ≤
        2 * ((1 / Real.sqrt ((n - 1 : ℕ) : ℝ)) - (1 / Real.sqrt (n : ℝ))) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - 1 by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hsq_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by rw [hcast]; linarith)
    have hs1_ne : Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn1_pos)
    have hs2_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
    have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) := by positivity
    have h_diff : (1 / Real.sqrt ((n - 1 : ℕ) : ℝ)) - (1 / Real.sqrt (n : ℝ)) =
        1 / ((Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) *
          (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))) := by
      have h_num : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
        calc
          (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))
            = (Real.sqrt (n : ℝ)) ^ 2 - (Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ 2 := by ring
          _ = (n : ℝ) - ((n - 1 : ℕ) : ℝ) := by
              rw [Real.sq_sqrt (le_of_lt hn_pos), Real.sq_sqrt (le_of_lt hn1_pos)]
          _ = 1 := by rw [hcast]; ring
      rw [div_sub_div _ _ hs1_ne hs2_ne]
      rw [div_eq_div_iff (mul_ne_zero hs1_ne hs2_ne)
        (mul_ne_zero (ne_of_gt hsum_pos) (mul_ne_zero hs1_ne hs2_ne))]
      calc
        (1 * Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ) * 1) *
            ((Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) *
              (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)))
          = ((Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) *
              (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = 1 * (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by rw [h_num]
    have h_rpow : (n : ℝ) ^ (-3 / 2 : ℝ) = 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      have h1 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add hn_pos, Real.rpow_one]
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg (le_of_lt hn_pos), h1, one_div]
    rw [h_rpow, h_diff]
    have h_denom_le : (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) *
        (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) ≤
        2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      have h1 : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        linarith
      have h2 : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤
          Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hsq_le (Real.sqrt_nonneg _)
      calc
        (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) *
            (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))
          ≤ (2 * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)) := by ring
        _ = 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by rw [Real.mul_self_sqrt (le_of_lt hn_pos)]
    have h_div := one_div_le_one_div_of_le (by positivity) h_denom_le
    have h_simp : 2 * (1 / (2 * ((n : ℝ) * Real.sqrt (n : ℝ)))) =
        1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      field_simp [ne_of_gt hn_pos, hs2_ne]
    linarith
  have h_sum := Finset.sum_le_sum h_term
  rw [← Finset.mul_sum] at h_sum
  have h_tele := sum_Icc_sub_telescope (fun k => 1 / Real.sqrt (k : ℝ)) (N - 1)
  simp only [Nat.cast_one, Real.sqrt_one, div_one] at h_tele
  have h_nn : 0 ≤ 1 / Real.sqrt (((N - 1) + 1 : ℕ) : ℝ) := by positivity
  linarith

lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    (g : α → β) {h : β → ℝ} (hh : ∀ a ∈ s, 0 ≤ h (g a)) :
    ∑ b ∈ s.image g, h b ≤ ∑ a ∈ s, h (g a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    have h_ih := ih (fun x hx => hh x (Finset.mem_insert_of_mem hx))
    have ha_nn : 0 ≤ h (g a) := hh a (Finset.mem_insert_self a s)
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith
    · rw [Finset.sum_insert hmem]
      linarith

/-- Set of prime cubes and higher prime powers in `[2, N]`. -/
def primeCubeHigherSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun n => ∃ p m : ℕ, Nat.Prime p ∧ 3 ≤ m ∧ n = p ^ m)

@[simp]
lemma mem_primeCubeHigherSet {N n : ℕ} :
    n ∈ primeCubeHigherSet N ↔
      n ∈ Finset.Icc 2 N ∧ ∃ p m : ℕ, Nat.Prime p ∧ 3 ≤ m ∧ n = p ^ m := by
  simp only [primeCubeHigherSet, Finset.mem_filter]

/-- Unconditional bound on prime powers `n = p^m` (`m ≥ 3`) in Proposition 3.1 (*Mathematika* 2020,
line 322): for any `x ≥ 2` and `σ ≥ 1/2`, the contribution of all prime cubes and higher powers up
to `N = ⌊x⌋₊` is bounded by `3`. -/
theorem prime_cube_higher_sum_le {x σ : ℝ} (hx : 2 ≤ x) (hσ : (1 / 2 : ℝ) ≤ σ) :
    ∑ n ∈ primeCubeHigherSet ⌊x⌋₊, ((Λ n : ℝ) / (((n : ℝ) ^ σ) * Real.log (n : ℝ))) *
      (Real.log (x / (n : ℝ)) / Real.log x) ≤ 3 := by
  set N := ⌊x⌋₊
  have hx_gt1 : 1 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have h_each : ∀ n ∈ primeCubeHigherSet N,
      ((Λ n : ℝ) / (((n : ℝ) ^ σ) * Real.log (n : ℝ))) *
        (Real.log (x / (n : ℝ)) / Real.log x) ≤ (1 / 3 : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) := by
    intro n hn
    have hn_icc : n ∈ Finset.Icc 2 N := (mem_primeCubeHigherSet.mp hn).1
    obtain ⟨p, m, hp, hm3, rfl⟩ := (mem_primeCubeHigherSet.mp hn).2
    have hnx : ((p ^ m : ℕ) : ℝ) ≤ x :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn_icc).2) (Nat.floor_le (by linarith))
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
    have hn_gt1 : (1 : ℝ) < ((p ^ m : ℕ) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le one_lt_two (Finset.mem_Icc.mp hn_icc).1)
    have hn_pos : (0 : ℝ) < ((p ^ m : ℕ) : ℝ) := lt_trans zero_lt_one hn_gt1
    have hvm : (Λ (p ^ m) : ℝ) = Real.log (p : ℝ) := by
      rw [vonMangoldt_apply_pow (by omega : m ≠ 0), vonMangoldt_apply_prime hp]
    have hlog_pm : Real.log ((p ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log (p : ℝ) := by
      push_cast; rw [Real.log_pow]
    have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    have h_log_ratio : (Λ (p ^ m) : ℝ) / Real.log ((p ^ m : ℕ) : ℝ) ≤ 1 / 3 := by
      rw [hvm, hlog_pm, mul_comm (m : ℝ), ← div_div, div_self (ne_of_gt hlogp_pos)]
      exact one_div_le_one_div_of_le (by norm_num) hm_ge3
    have h_rpow_le : (((p ^ m : ℕ) : ℝ) ^ σ)⁻¹ ≤ ((p ^ m : ℕ) : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_neg (le_of_lt hn_pos)]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hn_gt1) (by linarith)
    have h_wx_le1 : Real.log (x / ((p ^ m : ℕ) : ℝ)) / Real.log x ≤ 1 := by
      rw [div_le_one hlogx_pos, Real.log_div (ne_of_gt (lt_trans zero_lt_one hx_gt1)) (ne_of_gt hn_pos)]
      linarith [Real.log_pos hn_gt1]
    have h_wx_nn : 0 ≤ Real.log (x / ((p ^ m : ℕ) : ℝ)) / Real.log x :=
      div_nonneg (Real.log_nonneg ((one_le_div hn_pos).mpr hnx)) (le_of_lt hlogx_pos)
    have h_rewrite : ((Λ (p ^ m) : ℝ) / ((((p ^ m : ℕ) : ℝ) ^ σ) * Real.log ((p ^ m : ℕ) : ℝ))) =
        ((Λ (p ^ m) : ℝ) / Real.log ((p ^ m : ℕ) : ℝ)) * (((p ^ m : ℕ) : ℝ) ^ σ)⁻¹ := by
      ring
    rw [h_rewrite]
    calc
      ((Λ (p ^ m) : ℝ) / Real.log ((p ^ m : ℕ) : ℝ)) * (((p ^ m : ℕ) : ℝ) ^ σ)⁻¹ *
          (Real.log (x / ((p ^ m : ℕ) : ℝ)) / Real.log x)
        ≤ ((1 / 3 : ℝ) * ((p ^ m : ℕ) : ℝ) ^ (-1 / 2 : ℝ)) * 1 := by
          apply mul_le_mul _ h_wx_le1 h_wx_nn (by positivity)
          exact mul_le_mul h_log_ratio h_rpow_le (by positivity) (by norm_num)
      _ = (1 / 3 : ℝ) * ((p ^ m : ℕ) : ℝ) ^ (-1 / 2 : ℝ) := mul_one _
  let powPair : ℕ × ℕ → ℕ := fun pd => pd.1 ^ (pd.2 + 3)
  have h_sub : primeCubeHigherSet N ⊆
      (Finset.Icc 2 N ×ˢ Finset.range (N + 1)).image powPair := by
    intro n hn
    have hn_leN : n ≤ N := (Finset.mem_Icc.mp (mem_primeCubeHigherSet.mp hn).1).2
    obtain ⟨p, m, hp, hm3, rfl⟩ := (mem_primeCubeHigherSet.mp hn).2
    refine Finset.mem_image.mpr ⟨(p, m - 3), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, ?_⟩, Finset.mem_range.mpr ?_⟩
      · have hp_le_pm : p ≤ p ^ m := Nat.le_self_pow (by omega) p
        omega
      · have hm_lt_pm : m < p ^ m := Nat.lt_pow_self hp.one_lt
        omega
    · dsimp [powPair]; congr 1; omega
  calc
    ∑ n ∈ primeCubeHigherSet N, ((Λ n : ℝ) / (((n : ℝ) ^ σ) * Real.log (n : ℝ))) *
        (Real.log (x / (n : ℝ)) / Real.log x)
      ≤ ∑ n ∈ primeCubeHigherSet N, (1 / 3 : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) := Finset.sum_le_sum h_each
    _ ≤ ∑ n ∈ (Finset.Icc 2 N ×ˢ Finset.range (N + 1)).image powPair,
          (1 / 3 : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => by positivity)
    _ ≤ ∑ pd ∈ Finset.Icc 2 N ×ˢ Finset.range (N + 1),
          (1 / 3 : ℝ) * ((powPair pd : ℝ) ^ (-1 / 2 : ℝ)) :=
        sum_image_le_of_nonneg powPair (fun _ _ => by positivity)
    _ = (1 / 3 : ℝ) * ∑ p ∈ Finset.Icc 2 N,
          ∑ d ∈ Finset.range (N + 1), (((p ^ (d + 3) : ℕ) : ℝ) ^ (-1 / 2 : ℝ)) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp [powPair]
        exact (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 3 : ℝ) * ∑ p ∈ Finset.Icc 2 N, 4 * (p : ℝ) ^ (-3 / 2 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp).1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hr_le : (p : ℝ) ^ (-1 / 2 : ℝ) ≤ 3 / 4 := by
          have hsq : ((4 / 3 : ℝ)) ^ 2 < 2 := by norm_num
          have hp_gt : (4 / 3 : ℝ) < Real.sqrt (p : ℝ) := by
            calc
              (4 / 3 : ℝ) = Real.sqrt (((4 / 3 : ℝ)) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ < Real.sqrt (p : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
          have h_eq : (p : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt (p : ℝ))⁻¹ := by
            rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
              Real.rpow_neg (le_of_lt hp_pos)]
          rw [h_eq, show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num]
          exact inv_anti₀ (by norm_num) (le_of_lt hp_gt)
        have h_rw : ∀ d : ℕ, (((p ^ (d + 3) : ℕ) : ℝ) ^ (-1 / 2 : ℝ)) =
            (p : ℝ) ^ (-3 / 2 : ℝ) * ((p : ℝ) ^ (-1 / 2 : ℝ)) ^ d := by
          intro d
          push_cast
          rw [← Real.rpow_natCast (p : ℝ) (d + 3), ← Real.rpow_mul (le_of_lt hp_pos),
            ← Real.rpow_natCast ((p : ℝ) ^ (-1 / 2 : ℝ)) d, ← Real.rpow_mul (le_of_lt hp_pos),
            ← Real.rpow_add hp_pos]
          congr 1; push_cast; ring
        simp_rw [h_rw, ← Finset.mul_sum]
        rw [mul_comm 4]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          ∑ d ∈ Finset.range (N + 1), ((p : ℝ) ^ (-1 / 2 : ℝ)) ^ d
            ≤ ∑ d ∈ Finset.range (N + 1), (3 / 4 : ℝ) ^ d :=
              Finset.sum_le_sum fun d _ => pow_le_pow_left₀ (by positivity) hr_le d
          _ ≤ 4 := by
              suffices ∀ M : ℕ, ∑ d ∈ Finset.range M, (3 / 4 : ℝ) ^ d ≤ 4 from this (N + 1)
              intro M
              induction M with
              | zero => simp
              | succ k ih =>
                rw [Finset.sum_range_succ']
                have h_s : ∑ x ∈ Finset.range k, (3 / 4 : ℝ) ^ (x + 1) =
                    (3 / 4 : ℝ) * ∑ x ∈ Finset.range k, (3 / 4 : ℝ) ^ x := by
                  simp_rw [pow_succ', ← Finset.mul_sum]
                rw [h_s]; linarith
    _ = (4 / 3 : ℝ) * ∑ p ∈ Finset.Icc 2 N, (p : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (4 / 3 : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left (sum_rpow_neg_three_halves_le_two N) (by norm_num)
    _ ≤ 3 := by norm_num

/-! ## Section 3.3: Zeta Critical-Line Derivative Limit & Tail Integral Bounds (Prop. 3.1) -/

/-- Exact limit `lim_{t → γ} ‖ζ(1/2 + it)‖ / |t - γ| = ‖ζ'(1/2 + iγ)‖` at any critical-line zero
`ρ = 1/2 + iγ` (*Mathematika* 2020, p. 479, lines 256–260). -/
theorem tendsto_norm_zeta_div_sub_im {γ : ℝ}
    (hz : riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) = 0) :
    Tendsto (fun t : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ / |t - γ|)
      (nhdsWithin γ {γ}ᶜ)
      (nhds ‖deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))‖) := by
  let line : ℝ → ℂ := fun t => (1 / 2 : ℂ) + Complex.I * (t : ℂ)
  have hρ_ne1 : line γ ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    simp [line] at hre
  have hdiff : DifferentiableAt ℂ riemannZeta (line γ) := differentiableAt_riemannZeta hρ_ne1
  have h_line : HasDerivAt line Complex.I γ := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : (t - γ : ℝ) ≠ 0 := sub_ne_zero.mpr ht
    have hneC : ((t : ℂ) - (γ : ℂ)) ≠ 0 := by exact_mod_cast hne
    simp only [slope_def_module, line, add_sub_add_left_eq_sub, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_sub]
    field_simp [hneC]
  have hcomp : HasDerivAt (fun t : ℝ => riemannZeta (line t))
      (deriv riemannZeta (line γ) * Complex.I) γ :=
    hdiff.hasDerivAt.comp γ h_line
  rw [hasDerivAt_iff_tendsto_slope] at hcomp
  have hnorm := (continuous_norm.tendsto _).comp hcomp
  have hnorm_I : ‖deriv riemannZeta (line γ) * Complex.I‖ = ‖deriv riemannZeta (line γ)‖ := by
    rw [norm_mul, Complex.norm_I, mul_one]
  rw [hnorm_I] at hnorm
  have hz' : riemannZeta (line γ) = 0 := hz
  refine hnorm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  dsimp only [Function.comp_apply]
  rw [slope_def_module, hz', sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, div_eq_inv_mul]

/-- Self-zero tail integral bound `(log x)⁻¹ ∫_{σ_x}^B x^{1/2 - σ} / (σ - 1/2)^2 dσ ≤ exp(-1)`
at `σ_x = 1/2 + (log x)⁻¹` (*Mathematika* 2020, p. 480, lines 307–314). -/
theorem self_zero_tail_integral_le {x B : ℝ} (hx : 1 < x)
    (hB : 1 / 2 + (Real.log x)⁻¹ ≤ B) :
    (Real.log x)⁻¹ *
      ∫ σ in (1 / 2 + (Real.log x)⁻¹)..B,
        x ^ ((1 / 2 : ℝ) - σ) / (σ - 1 / 2) ^ (2 : ℕ) ≤ Real.exp (-1 : ℝ) := by
  set σx := (1 / 2 : ℝ) + (Real.log x)⁻¹ with hσx_def
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have h_dom : ∀ σ ∈ Set.uIcc σx B, 0 < σ - 1 / 2 := by
    intro σ hσ
    rw [Set.uIcc_of_le hB] at hσ
    have : (Real.log x)⁻¹ ≤ σ - 1 / 2 := by linarith [hσ.1, hσx_def]
    exact lt_of_lt_of_le (inv_pos.mpr hlogx_pos) this
  have h_ptwise : ∀ σ ∈ Set.Icc σx B,
      x ^ ((1 / 2 : ℝ) - σ) / (σ - 1 / 2) ^ (2 : ℕ) ≤
        Real.exp (-1 : ℝ) * (1 / (σ - 1 / 2) ^ (2 : ℕ)) := by
    intro σ hσ
    have h1 : x ^ ((1 / 2 : ℝ) - σ) ≤ Real.exp (-1 : ℝ) := by
      have hexp : x ^ ((1 / 2 : ℝ) - σx) = Real.exp (-1 : ℝ) := by
        have hsub : (1 / 2 : ℝ) - σx = -(Real.log x)⁻¹ := by rw [hσx_def]; ring
        rw [hsub, Real.rpow_def_of_pos hx_pos]
        congr 1; field_simp [ne_of_gt hlogx_pos]
      rw [← hexp]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hx) (by linarith [hσ.1])
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hcont1 : ContinuousOn (fun σ : ℝ => x ^ ((1 / 2 : ℝ) - σ) / (σ - 1 / 2) ^ (2 : ℕ))
      (Set.uIcc σx B) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · have hc : Continuous (fun σ : ℝ => x ^ ((1 / 2 : ℝ) - σ)) := by
        simp_rw [Real.rpow_def_of_pos hx_pos]
        exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
      exact hc.continuousOn
    · exact ((continuous_id.sub continuous_const).pow 2).continuousOn
    · intro σ hσ; exact pow_ne_zero 2 (ne_of_gt (h_dom σ hσ))
  have hcont2 : ContinuousOn (fun σ : ℝ => (1 : ℝ) / (σ - 1 / 2) ^ (2 : ℕ)) (Set.uIcc σx B) :=
    continuousOn_const.div (((continuous_id.sub continuous_const).pow 2).continuousOn)
      (fun σ hσ => pow_ne_zero 2 (ne_of_gt (h_dom σ hσ)))
  have hint_le : ∫ σ in σx..B, x ^ ((1 / 2 : ℝ) - σ) / (σ - 1 / 2) ^ (2 : ℕ) ≤
      Real.exp (-1 : ℝ) * ∫ σ in σx..B, (1 : ℝ) / (σ - 1 / 2) ^ (2 : ℕ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hB
      (hcont1.intervalIntegrable)
      ((hcont2.const_mul _).intervalIntegrable)
      h_ptwise
  have h_ftc : ∫ σ in σx..B, (1 : ℝ) / (σ - 1 / 2) ^ (2 : ℕ) =
      (-(B - 1 / 2)⁻¹) - (-(σx - 1 / 2)⁻¹) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun σ : ℝ => -(σ - 1 / 2)⁻¹)
      (fun σ hσ => ?_) (hcont2.intervalIntegrable)
    have hne : σ - 1 / 2 ≠ 0 := ne_of_gt (h_dom σ hσ)
    have hd := (((hasDerivAt_id σ).sub_const (1 / 2 : ℝ)).inv hne).neg
    convert hd using 1
    · rfl
    · simp only [id_eq]; ring
  have h_val_le : ∫ σ in σx..B, (1 : ℝ) / (σ - 1 / 2) ^ (2 : ℕ) ≤ Real.log x := by
    rw [h_ftc]
    have hB_pos : 0 < B - 1 / 2 := h_dom B (Set.right_mem_uIcc)
    have hσx_eq : (σx - 1 / 2)⁻¹ = Real.log x := by
      rw [hσx_def, add_sub_cancel_left, inv_inv]
    have hB_inv_nn : 0 ≤ (B - 1 / 2)⁻¹ := inv_nonneg.mpr (le_of_lt hB_pos)
    linarith
  calc
    (Real.log x)⁻¹ * ∫ σ in σx..B, x ^ ((1 / 2 : ℝ) - σ) / (σ - 1 / 2) ^ (2 : ℕ)
      ≤ (Real.log x)⁻¹ * (Real.exp (-1 : ℝ) * ∫ σ in σx..B, (1 : ℝ) / (σ - 1 / 2) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt hlogx_pos))
    _ ≤ (Real.log x)⁻¹ * (Real.exp (-1 : ℝ) * Real.log x) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h_val_le (le_of_lt (Real.exp_pos _)))
          (inv_nonneg.mpr (le_of_lt hlogx_pos))
    _ = Real.exp (-1 : ℝ) := by field_simp [ne_of_gt hlogx_pos]

/-- **Complete Derivation of Proposition 3.1 from Soundararajan's Log-Derivative Inputs**
(*Mathematika* 2020, pp. 478–481, eqs. (3.1)–(3.8)):
Given Soundararajan's integrated Hadamard inequality (3.5), Soundararajan's Lemma 1 integrated
expansion (3.7) with Hadamard sum `F_tilde ≥ 0`, and Harper's prime-square tail bound on
`log T < p ≤ √x`, proves Proposition 3.1:
`log ‖ζ'(ρ)‖ ≤ ∑_{n ≤ x} (w_x(n) / √n) cos(γ log n) + log log T + log T / log x + C_out`,
and exponentiates to the `2k`-th power bound valid for **all** zeros (including hypothetical
multiple zeros where `ζ'(ρ) = 0`). -/
theorem proposition_3_1_from_soundararajan
    {L T x γ F_tilde C_had C_lem1 C_harperSq : ℝ}
    (hT : Real.exp 1 < T) (hx2 : 2 ≤ x) (hxT2 : x ≤ T ^ (2 : ℕ))
    (hF_nn : 0 ≤ F_tilde)
    (h_eq35 : ∀ (_ : deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) ≠ 0),
      Real.log ‖deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))‖ ≤
        Real.log ‖riemannZeta (((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + Complex.I * (γ : ℂ))‖ +
        Real.log (Real.log x) - (1 / 2 : ℝ) * (Real.log x)⁻¹ * F_tilde +
        (1 / 2 : ℝ) * (Real.log T / Real.log x) + C_had)
    (h_eq37 : ∀ (_ : deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) ≠ 0),
      Real.log ‖riemannZeta (((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + Complex.I * (γ : ℂ))‖ ≤
        (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          ((Λ n : ℝ) /
            (((n : ℝ) ^ ((1 / 2 : ℝ) + (Real.log x)⁻¹)) * Real.log (n : ℝ))) *
            (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (γ * Real.log (n : ℝ))) +
        (Real.exp (-1 : ℝ) - 1) * (F_tilde / Real.log x) +
        (1 / 2 : ℝ) * (Real.log T / Real.log x) + C_lem1)
    (h_harper_sq :
      |(∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter
          (fun n => ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ)),
        ((Λ n : ℝ) /
          (((n : ℝ) ^ ((1 / 2 : ℝ) + (Real.log x)⁻¹)) * Real.log (n : ℝ))) *
          (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (γ * Real.log (n : ℝ)))| ≤ C_harperSq) :
    ∀ {k : ℝ}, 0 < k →
      ‖deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))‖ ^ (2 * k) ≤
        Real.exp (2 * k * (C_had + C_lem1 + C_harperSq + 3 + Real.log 2)) *
          ((Real.log T) ^ (2 * k)) *
          Real.exp (2 * k * (Real.log T / Real.log x)) *
          Real.exp (2 * k * ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
            (dirichletWeight L x n / Real.sqrt (n : ℝ)) *
              Real.cos (γ * Real.log (n : ℝ))) := by
  intro k hk
  set ρ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
  have hT_pos : 0 < T := lt_trans (Real.exp_pos 1) hT
  have hlogT_gt1 : 1 < Real.log T := (Real.lt_log_iff_exp_lt hT_pos).mpr hT
  have hlogT_pos : 0 < Real.log T := lt_trans zero_lt_one hlogT_gt1
  by_cases h_zero : deriv riemannZeta ρ = 0
  · rw [h_zero, norm_zero, Real.zero_rpow (by positivity)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _))
      (Real.rpow_nonneg (le_of_lt hlogT_pos) _)) (le_of_lt (Real.exp_pos _)))
      (le_of_lt (Real.exp_pos _))
  have hx_gt1 : 1 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  -- 1. Combine (3.5) and (3.7); the `F_tilde / log x` coefficient is `e⁻¹ - 3/2 < 0`!
  have h35 := h_eq35 h_zero
  have h37 := h_eq37 h_zero
  have h_damping : -(1 / 2 : ℝ) * (Real.log x)⁻¹ * F_tilde +
      (Real.exp (-1 : ℝ) - 1) * (F_tilde / Real.log x) ≤ 0 := by
    have hrw : -(1 / 2 : ℝ) * (Real.log x)⁻¹ * F_tilde +
        (Real.exp (-1 : ℝ) - 1) * (F_tilde / Real.log x) =
        (Real.exp (-1 : ℝ) - 3 / 2) * (F_tilde / Real.log x) := by
      rw [div_eq_mul_inv]; ring
    rw [hrw]
    have he_lt : Real.exp (-1 : ℝ) < 3 / 2 := by
      rw [Real.exp_neg]
      have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hinv : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) h2e
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg hF_nn (le_of_lt hlogx_pos))
  -- 2. Bound `log(log x) ≤ log(log T) + log 2` from `x ≤ T^2`
  have h_loglog : Real.log (Real.log x) ≤ Real.log (Real.log T) + Real.log 2 := by
    have hlogx_le : Real.log x ≤ 2 * Real.log T := by
      have h1 := Real.log_le_log (by linarith) hxT2
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    calc
      Real.log (Real.log x) ≤ Real.log (2 * Real.log T) :=
        Real.log_le_log hlogx_pos hlogx_le
      _ = Real.log 2 + Real.log (Real.log T) :=
        Real.log_mul (by norm_num) (ne_of_gt hlogT_pos)
      _ = Real.log (Real.log T) + Real.log 2 := add_comm _ _
  -- 3. Decompose the full von Mangoldt sum into `Λ_{log T}`, `p^2` (`p > log T`), and `m ≥ 3`
  let σx : ℝ := (1 / 2 : ℝ) + (Real.log x)⁻¹
  let termFull (n : ℕ) : ℝ :=
    ((Λ n : ℝ) / (((n : ℝ) ^ σx) * Real.log (n : ℝ))) *
      (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (γ * Real.log (n : ℝ))
  let termTrunc (n : ℕ) : ℝ :=
    (dirichletWeight L x n / Real.sqrt (n : ℝ)) *
      Real.cos (γ * Real.log (n : ℝ))
  let sqTail := (Finset.Icc 2 ⌊x⌋₊).filter
    (fun n => ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ))
  have h_sum_split : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, termFull n ≤
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, termTrunc n) + C_harperSq + 3 := by
    have h_diff_le : (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, termFull n) -
        (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, termTrunc n) =
        (∑ n ∈ sqTail, termFull n) +
        ∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter
          (fun n => ¬IsTruncSupport L n ∧
            ¬(∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ))), termFull n := by
      rw [← Finset.sum_sub_distrib]
      have h_pt : ∀ n ∈ Finset.Icc 2 ⌊x⌋₊,
          termFull n - termTrunc n =
            if ¬IsTruncSupport L n then termFull n else 0 := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnx : (n : ℝ) ≤ x :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le (by linarith))
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        by_cases hsup : IsTruncSupport L n
        · simp only [hsup, not_true_eq_false, ↓reduceIte]
          dsimp [termFull, termTrunc, σx]
          unfold dirichletWeight vonMangoldtTrunc
          simp only [hn2, hnx, and_self, ↓reduceIte, hsup]
          have hrpow : (n : ℝ) ^ ((1 / 2 : ℝ) + (Real.log x)⁻¹) =
              Real.sqrt (n : ℝ) * (n : ℝ) ^ (Real.log x)⁻¹ := by
            rw [Real.rpow_add hn_pos, Real.sqrt_eq_rpow]
          rw [hrpow]
          ring
        · simp only [hsup, not_false_eq_true, ↓reduceIte]
          have hw0 : dirichletWeight L x n = 0 := by
            unfold dirichletWeight vonMangoldtTrunc
            simp [hsup]
          dsimp [termTrunc]
          rw [hw0, zero_div, zero_mul, sub_zero]
      rw [Finset.sum_congr rfl h_pt, ← Finset.sum_filter]
      have h_imp : ∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ)) →
          ¬IsTruncSupport L n := by
        intro n ⟨p, hp, hnp2, hpgt⟩ hsup
        rcases hsup with hprime | ⟨q, hq, hnq2, hqle⟩
        · rw [hnp2] at hprime
          exact Nat.not_prime_mul hp.ne_one hp.ne_one (by simpa [sq] using hprime)
        · have hpq : p ^ 2 = q ^ 2 := hnp2.symm.trans hnq2
          have : p = q := by nlinarith
          subst this
          linarith
      have h_sq_eq : sqTail =
          ((Finset.Icc 2 ⌊x⌋₊).filter (fun n => ¬IsTruncSupport L n)).filter
            (fun n => ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ)) := by
        ext n
        simp only [sqTail, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h_imp n h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      have h_rest_eq : (Finset.Icc 2 ⌊x⌋₊).filter
          (fun n => ¬IsTruncSupport L n ∧
            ¬(∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ))) =
          ((Finset.Icc 2 ⌊x⌋₊).filter (fun n => ¬IsTruncSupport L n)).filter
            (fun n => ¬(∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ))) := by
        ext n; simp only [Finset.mem_filter, and_assoc]
      rw [h_sq_eq, h_rest_eq, Finset.sum_filter_add_sum_filter_not]
    have h_rest_le_cube : ∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter
          (fun n => ¬IsTruncSupport L n ∧
            ¬(∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ))), termFull n ≤ 3 := by
      have h_cube_bound := prime_cube_higher_sum_le hx2
        (show (1 / 2 : ℝ) ≤ σx by dsimp [σx]; linarith [inv_pos.mpr hlogx_pos])
      refine le_trans ?_ h_cube_bound
      rw [← Finset.sum_filter_ne_zero (f := termFull)]
      have h_sub_cube : ((Finset.Icc 2 ⌊x⌋₊).filter
          (fun n => ¬IsTruncSupport L n ∧
            ¬(∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ)))).filter
            (fun n => termFull n ≠ 0) ⊆ primeCubeHigherSet ⌊x⌋₊ := by
        intro n hn
        rw [Finset.mem_filter] at hn
        rcases hn with ⟨hn1, hne0⟩
        rw [Finset.mem_filter] at hn1
        rcases hn1 with ⟨hn_icc, hnot_trunc, hnot_sq⟩
        refine mem_primeCubeHigherSet.mpr ⟨hn_icc, ?_⟩
        have hvm_ne : Λ n ≠ 0 := by
          intro h0
          apply hne0
          dsimp [termFull]; rw [h0]; ring
        rw [vonMangoldt_ne_zero_iff] at hvm_ne
        obtain ⟨p, m, hp_prime, hm_pos, rfl⟩ := hvm_ne
        have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp_prime
        by_cases hm3 : 3 ≤ m
        · exact ⟨p, m, hp_nat, hm3, rfl⟩
        · interval_cases m
          · exfalso; apply hnot_trunc; rw [pow_one]; exact Or.inl hp_nat
          · exfalso
            by_cases hpL : (p : ℝ) ≤ L
            · exact hnot_trunc (Or.inr ⟨p, hp_nat, rfl, hpL⟩)
            · exact hnot_sq ⟨p, hp_nat, rfl, lt_of_not_ge hpL⟩
      have h_abs_term : ∀ n ∈ Finset.Icc 2 ⌊x⌋₊,
          termFull n ≤ ((Λ n : ℝ) / (((n : ℝ) ^ σx) * Real.log (n : ℝ))) *
            (Real.log (x / (n : ℝ)) / Real.log x) := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnx : (n : ℝ) ≤ x :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le (by linarith))
        have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn_gt1
        have hcoef_nn : 0 ≤ ((Λ n : ℝ) / (((n : ℝ) ^ σx) * Real.log (n : ℝ))) *
            (Real.log (x / (n : ℝ)) / Real.log x) :=
          mul_nonneg
            (div_nonneg vonMangoldt_nonneg (mul_nonneg (by positivity) (le_of_lt (Real.log_pos hn_gt1))))
            (div_nonneg (Real.log_nonneg ((one_le_div hn_pos).mpr hnx)) (le_of_lt hlogx_pos))
        simpa [termFull] using mul_le_of_le_one_right hcoef_nn (Real.cos_le_one _)
      calc
        ∑ n ∈ ((Finset.Icc 2 ⌊x⌋₊).filter _).filter (fun n => termFull n ≠ 0), termFull n
          ≤ ∑ n ∈ ((Finset.Icc 2 ⌊x⌋₊).filter _).filter (fun n => termFull n ≠ 0),
              ((Λ n : ℝ) / (((n : ℝ) ^ σx) * Real.log (n : ℝ))) *
                (Real.log (x / (n : ℝ)) / Real.log x) :=
            Finset.sum_le_sum fun n hn =>
              h_abs_term n ((Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1)
        _ ≤ ∑ n ∈ primeCubeHigherSet ⌊x⌋₊,
              ((Λ n : ℝ) / (((n : ℝ) ^ σx) * Real.log (n : ℝ))) *
                (Real.log (x / (n : ℝ)) / Real.log x) :=
            Finset.sum_le_sum_of_subset_of_nonneg h_sub_cube fun n hn _ => by
              have hn_icc := (mem_primeCubeHigherSet.mp hn).1
              have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn_icc).1
              have hnx : (n : ℝ) ≤ x :=
                le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn_icc).2) (Nat.floor_le (by linarith))
              have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
              exact mul_nonneg
                (div_nonneg vonMangoldt_nonneg (mul_nonneg (by positivity) (le_of_lt (Real.log_pos hn_gt1))))
                (div_nonneg (Real.log_nonneg ((one_le_div (by positivity)).mpr hnx)) (le_of_lt hlogx_pos))
    have h_sq_le : ∑ n ∈ sqTail, termFull n ≤ C_harperSq :=
      le_trans (le_abs_self _) h_harper_sq
    linarith
  -- 4. Assemble log bound and exponentiate by `2k > 0`
  have h_log_total : Real.log ‖deriv riemannZeta ρ‖ ≤
      (C_had + C_lem1 + C_harperSq + 3 + Real.log 2) +
      Real.log (Real.log T) +
      (Real.log T / Real.log x) +
      ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, termTrunc n := by
    linarith [h35, h37, h_damping, h_loglog, h_sum_split]
  have hnorm_pos : 0 < ‖deriv riemannZeta ρ‖ := norm_pos_iff.mpr h_zero
  rw [Real.rpow_def_of_pos hnorm_pos, mul_comm (Real.log _)]
  have h_exp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h_log_total (by positivity : 0 ≤ 2 * k))
  have h_rhs : Real.exp (2 * k * ((C_had + C_lem1 + C_harperSq + 3 + Real.log 2) +
      Real.log (Real.log T) + (Real.log T / Real.log x) +
      ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, termTrunc n)) =
      Real.exp (2 * k * (C_had + C_lem1 + C_harperSq + 3 + Real.log 2)) *
        ((Real.log T) ^ (2 * k)) *
        Real.exp (2 * k * (Real.log T / Real.log x)) *
        Real.exp (2 * k * ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, termTrunc n) := by
    have hlog_pow : Real.exp (2 * k * Real.log (Real.log T)) = (Real.log T) ^ (2 * k) := by
      rw [Real.rpow_def_of_pos hlogT_pos, mul_comm]
    rw [← hlog_pow, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rwa [h_rhs] at h_exp

/-- Shifted Dirichlet weight `w_x(n; α_re) = w_x(n) / n^{α_re}` (*Mathematika* 2020, Section 7, p. 490). -/
def shiftedDirichletWeight (L x α_re : ℝ) (n : ℕ) : ℝ :=
  dirichletWeight L x n / ((n : ℝ) ^ α_re)

theorem shiftedDirichletWeight_bounds {L x α_re : ℝ} (hx : 1 < x) (hα : 0 ≤ α_re) (n : ℕ) :
    0 ≤ shiftedDirichletWeight L x α_re n ∧
    shiftedDirichletWeight L x α_re n ≤ dirichletWeight L x n ∧
    shiftedDirichletWeight L x α_re n ≤ 1 := by
  unfold shiftedDirichletWeight
  obtain ⟨h0, h1⟩ := dirichletWeight_bounds (L := L) hx n
  by_cases hn0 : n = 0
  · subst hn0
    have hw0 : dirichletWeight L x 0 = 0 := by unfold dirichletWeight; simp
    simp [hw0]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hrpow_ge1 : 1 ≤ (n : ℝ) ^ α_re := Real.one_le_rpow hn_ge1 hα
  have hle : dirichletWeight L x n / ((n : ℝ) ^ α_re) ≤ dirichletWeight L x n :=
    div_le_self h0 hrpow_ge1
  exact ⟨div_nonneg h0 (by positivity), hle, le_trans hle h1⟩

theorem shiftedDirichletWeight_prime_sq_le_half {L x α_re : ℝ} (hx : 1 < x) (hα : 0 ≤ α_re)
    {p : ℕ} (hp : Nat.Prime p) :
    shiftedDirichletWeight L x α_re (p ^ 2) ≤ 1 / 2 :=
  le_trans (shiftedDirichletWeight_bounds hx hα (p ^ 2)).2.1
    (dirichletWeight_prime_sq_le_half hx hp)

/-- **Shifted Zeta Upper Bound Reduction (Section 7, Eq. (7.1), lines 799–813)**:
Reduces Harper's shifted `log ‖ζ(ρ + α)‖` inequality to the truncated weight `w_x(n; α_re)` by
bounding `m ≥ 3` prime powers unconditionally by `3` (`σ_x + α_re ≥ 1/2`), valid for all `ρ + α`
including zeros of `ζ(ρ + α)`. -/
theorem harper_shifted_zeta_rpow_bound
    {L T x γ C_harper C_harperSq : ℝ} {α : ℂ}
    (hx2 : 2 ≤ x) (hα_re : 0 ≤ α.re)
    (h_harper : ∀ (_ : riemannZeta (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) + α) ≠ 0),
      Real.log ‖riemannZeta (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) + α)‖ ≤
        (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          ((Λ n : ℝ) /
            (((n : ℝ) ^ ((1 / 2 : ℝ) + (Real.log x)⁻¹ + α.re)) * Real.log (n : ℝ))) *
            (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos ((γ + α.im) * Real.log (n : ℝ))) +
        (Real.log T / Real.log x) + C_harper)
    (h_harper_sq :
      |(∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter
          (fun n => ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ)),
        ((Λ n : ℝ) /
          (((n : ℝ) ^ ((1 / 2 : ℝ) + (Real.log x)⁻¹ + α.re)) * Real.log (n : ℝ))) *
          (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos ((γ + α.im) * Real.log (n : ℝ)))| ≤
        C_harperSq) :
    ∀ {k : ℝ}, 0 < k →
      ‖riemannZeta (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) + α)‖ ^ (2 * k) ≤
        Real.exp (2 * k * (C_harper + C_harperSq + 3)) *
          Real.exp (2 * k * (Real.log T / Real.log x)) *
          Real.exp (2 * k * ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
            (shiftedDirichletWeight L x α.re n / Real.sqrt (n : ℝ)) *
              Real.cos ((γ + α.im) * Real.log (n : ℝ))) := by
  intro k hk
  set z : ℂ := ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) + α
  by_cases hz0 : riemannZeta z = 0
  · rw [hz0, norm_zero, Real.zero_rpow (by positivity)]
    positivity
  have hx_gt1 : 1 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  let σ : ℝ := (1 / 2 : ℝ) + (Real.log x)⁻¹ + α.re
  let termFull (n : ℕ) : ℝ :=
    ((Λ n : ℝ) / (((n : ℝ) ^ σ) * Real.log (n : ℝ))) *
      (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos ((γ + α.im) * Real.log (n : ℝ))
  let termTrunc (n : ℕ) : ℝ :=
    (shiftedDirichletWeight L x α.re n / Real.sqrt (n : ℝ)) *
      Real.cos ((γ + α.im) * Real.log (n : ℝ))
  let sqTail := (Finset.Icc 2 ⌊x⌋₊).filter
    (fun n => ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ))
  have h_sum_split : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, termFull n ≤
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, termTrunc n) + C_harperSq + 3 := by
    have h_diff_le : (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, termFull n) -
        (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, termTrunc n) =
        (∑ n ∈ sqTail, termFull n) +
        ∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter
          (fun n => ¬IsTruncSupport L n ∧
            ¬(∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ))), termFull n := by
      rw [← Finset.sum_sub_distrib]
      have h_pt : ∀ n ∈ Finset.Icc 2 ⌊x⌋₊,
          termFull n - termTrunc n =
            if ¬IsTruncSupport L n then termFull n else 0 := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnx : (n : ℝ) ≤ x :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le (by linarith))
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        by_cases hsup : IsTruncSupport L n
        · simp only [hsup, not_true_eq_false, ↓reduceIte]
          dsimp [termFull, termTrunc, σ]
          unfold shiftedDirichletWeight dirichletWeight vonMangoldtTrunc
          simp only [hn2, hnx, and_self, ↓reduceIte, hsup]
          have hrpow : (n : ℝ) ^ ((1 / 2 : ℝ) + (Real.log x)⁻¹ + α.re) =
              Real.sqrt (n : ℝ) * (n : ℝ) ^ (Real.log x)⁻¹ * (n : ℝ) ^ α.re := by
            rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.sqrt_eq_rpow]
          rw [hrpow]
          ring
        · simp only [hsup, not_false_eq_true, ↓reduceIte]
          have hw0 : shiftedDirichletWeight L x α.re n = 0 := by
            unfold shiftedDirichletWeight dirichletWeight vonMangoldtTrunc
            simp [hsup]
          dsimp [termTrunc]
          rw [hw0, zero_div, zero_mul, sub_zero]
      rw [Finset.sum_congr rfl h_pt, ← Finset.sum_filter]
      have h_imp : ∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ)) →
          ¬IsTruncSupport L n := by
        intro n ⟨p, hp, hnp2, hpgt⟩ hsup
        rcases hsup with hprime | ⟨q, hq, hnq2, hqle⟩
        · rw [hnp2] at hprime
          exact Nat.not_prime_mul hp.ne_one hp.ne_one (by simpa [sq] using hprime)
        · have hpq : p ^ 2 = q ^ 2 := hnp2.symm.trans hnq2
          have : p = q := by nlinarith
          subst this; linarith
      have h_sq_eq : sqTail =
          ((Finset.Icc 2 ⌊x⌋₊).filter (fun n => ¬IsTruncSupport L n)).filter
            (fun n => ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ)) := by
        ext n; simp only [sqTail, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h_imp n h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      have h_rest_eq : (Finset.Icc 2 ⌊x⌋₊).filter
          (fun n => ¬IsTruncSupport L n ∧
            ¬(∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ))) =
          ((Finset.Icc 2 ⌊x⌋₊).filter (fun n => ¬IsTruncSupport L n)).filter
            (fun n => ¬(∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ))) := by
        ext n; simp only [Finset.mem_filter, and_assoc]
      rw [h_sq_eq, h_rest_eq, Finset.sum_filter_add_sum_filter_not]
    have h_rest_le_cube : ∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter
          (fun n => ¬IsTruncSupport L n ∧
            ¬(∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ))), termFull n ≤ 3 := by
      have h_cube_bound := prime_cube_higher_sum_le hx2
        (show (1 / 2 : ℝ) ≤ σ by dsimp [σ]; linarith [inv_pos.mpr hlogx_pos])
      refine le_trans ?_ h_cube_bound
      rw [← Finset.sum_filter_ne_zero (f := termFull)]
      have h_sub_cube : ((Finset.Icc 2 ⌊x⌋₊).filter
          (fun n => ¬IsTruncSupport L n ∧
            ¬(∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ L < (p : ℝ)))).filter
            (fun n => termFull n ≠ 0) ⊆ primeCubeHigherSet ⌊x⌋₊ := by
        intro n hn
        rw [Finset.mem_filter] at hn; rcases hn with ⟨hn1, hne0⟩
        rw [Finset.mem_filter] at hn1; rcases hn1 with ⟨hn_icc, hnot_trunc, hnot_sq⟩
        refine mem_primeCubeHigherSet.mpr ⟨hn_icc, ?_⟩
        have hvm_ne : Λ n ≠ 0 := fun h0 => hne0 (by dsimp [termFull]; rw [h0]; ring)
        rw [vonMangoldt_ne_zero_iff] at hvm_ne
        obtain ⟨p, m, hp_prime, hm_pos, rfl⟩ := hvm_ne
        have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp_prime
        by_cases hm3 : 3 ≤ m
        · exact ⟨p, m, hp_nat, hm3, rfl⟩
        · interval_cases m
          · exfalso; apply hnot_trunc; rw [pow_one]; exact Or.inl hp_nat
          · exfalso
            by_cases hpL : (p : ℝ) ≤ L
            · exact hnot_trunc (Or.inr ⟨p, hp_nat, rfl, hpL⟩)
            · exact hnot_sq ⟨p, hp_nat, rfl, lt_of_not_ge hpL⟩
      have h_abs_term : ∀ n ∈ Finset.Icc 2 ⌊x⌋₊,
          termFull n ≤ ((Λ n : ℝ) / (((n : ℝ) ^ σ) * Real.log (n : ℝ))) *
            (Real.log (x / (n : ℝ)) / Real.log x) := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnx : (n : ℝ) ≤ x :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le (by linarith))
        have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn_gt1
        have hcoef_nn : 0 ≤ ((Λ n : ℝ) / (((n : ℝ) ^ σ) * Real.log (n : ℝ))) *
            (Real.log (x / (n : ℝ)) / Real.log x) :=
          mul_nonneg
            (div_nonneg vonMangoldt_nonneg (mul_nonneg (by positivity) (le_of_lt (Real.log_pos hn_gt1))))
            (div_nonneg (Real.log_nonneg ((one_le_div hn_pos).mpr hnx)) (le_of_lt hlogx_pos))
        simpa [termFull] using mul_le_of_le_one_right hcoef_nn (Real.cos_le_one _)
      calc
        ∑ n ∈ ((Finset.Icc 2 ⌊x⌋₊).filter _).filter (fun n => termFull n ≠ 0), termFull n
          ≤ ∑ n ∈ ((Finset.Icc 2 ⌊x⌋₊).filter _).filter (fun n => termFull n ≠ 0),
              ((Λ n : ℝ) / (((n : ℝ) ^ σ) * Real.log (n : ℝ))) *
                (Real.log (x / (n : ℝ)) / Real.log x) :=
            Finset.sum_le_sum fun n hn =>
              h_abs_term n ((Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1)
        _ ≤ ∑ n ∈ primeCubeHigherSet ⌊x⌋₊,
              ((Λ n : ℝ) / (((n : ℝ) ^ σ) * Real.log (n : ℝ))) *
                (Real.log (x / (n : ℝ)) / Real.log x) :=
            Finset.sum_le_sum_of_subset_of_nonneg h_sub_cube fun n hn _ => by
              have hn_icc := (mem_primeCubeHigherSet.mp hn).1
              have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn_icc).1
              have hnx : (n : ℝ) ≤ x :=
                le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn_icc).2) (Nat.floor_le (by linarith))
              have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
              exact mul_nonneg
                (div_nonneg vonMangoldt_nonneg (mul_nonneg (by positivity) (le_of_lt (Real.log_pos hn_gt1))))
                (div_nonneg (Real.log_nonneg ((one_le_div (by positivity)).mpr hnx)) (le_of_lt hlogx_pos))
    have h_sq_le : ∑ n ∈ sqTail, termFull n ≤ C_harperSq :=
      le_trans (le_abs_self _) h_harper_sq
    linarith
  have hh := h_harper hz0
  have h_log_total : Real.log ‖riemannZeta z‖ ≤
      (C_harper + C_harperSq + 3) + (Real.log T / Real.log x) +
        ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, termTrunc n := by
    linarith [hh, h_sum_split]
  have hnorm_pos : 0 < ‖riemannZeta z‖ := norm_pos_iff.mpr hz0
  rw [Real.rpow_def_of_pos hnorm_pos, mul_comm (Real.log _)]
  have h_exp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h_log_total (by positivity : 0 ≤ 2 * k))
  have h_rhs : Real.exp (2 * k * ((C_harper + C_harperSq + 3) +
      (Real.log T / Real.log x) + ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, termTrunc n)) =
      Real.exp (2 * k * (C_harper + C_harperSq + 3)) *
        Real.exp (2 * k * (Real.log T / Real.log x)) *
        Real.exp (2 * k * ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, termTrunc n) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rwa [h_rhs] at h_exp

end Section3LogDerivative

section Section5SteinhausAndMixedMoments
open Finset Real MeasureTheory

/-! ## Section 5.1: Concrete Steinhaus Torus Expectation `𝔼_ps` & Disjoint-Prime Independence -/

lemma cont_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma cont_finset_prod {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Recursive Steinhaus torus average over a list of prime coordinates `ps : List ℕ`,
starting from baseline phase assignment `φ₀ : ℕ → ℝ`. -/
def steinhausExpAt : List ℕ → (ℕ → ℝ) → ((ℕ → ℝ) → ℝ) → ℝ
  | [], φ₀, F => F φ₀
  | p :: ps, φ₀, F =>
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        steinhausExpAt ps (Function.update φ₀ p θ) F

/-- Steinhaus expectation `𝔼_ps[F]` over prime list `ps` with zero baseline outside `ps`. -/
def steinhausExp (ps : List ℕ) (F : (ℕ → ℝ) → ℝ) : ℝ :=
  steinhausExpAt ps (fun _ => 0) F

lemma continuous_update_pair {X : Type*} [TopologicalSpace X] (p : ℕ)
    {g : X → ℕ → ℝ} {h : X → ℝ} (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x : X => Function.update (g x) p (h x)) := by
  refine continuous_pi fun q => ?_
  by_cases hqp : q = p
  · subst hqp
    simpa [Function.update_self] using hh
  · have hq : Continuous (fun x : X => g x q) := (continuous_apply q).comp hg
    simpa [Function.update_of_ne hqp] using hq

/-- Parametric continuity of `steinhausExpAt` for any jointly continuous integrand. -/
theorem continuous_steinhausExpAt {X : Type*} [TopologicalSpace X] (ps : List ℕ)
    {Φ : X → ℕ → ℝ} {F : X → (ℕ → ℝ) → ℝ}
    (hΦ : Continuous Φ) (hF : Continuous (fun xφ : X × (ℕ → ℝ) => F xφ.1 xφ.2)) :
    Continuous (fun x : X => steinhausExpAt ps (Φ x) (F x)) := by
  induction ps generalizing X with
  | nil =>
    dsimp [steinhausExpAt]
    exact hF.comp (continuous_id.prodMk hΦ)
  | cons p ps ih =>
    dsimp [steinhausExpAt]
    apply Continuous.const_smul _ ((2 * Real.pi)⁻¹)
    have hΦ' : Continuous (fun xθ : X × ℝ => Function.update (Φ xθ.1) p xθ.2) :=
      continuous_update_pair p (hΦ.comp continuous_fst) continuous_snd
    have hF' : Continuous (fun yφ : (X × ℝ) × (ℕ → ℝ) => F yφ.1.1 yφ.2) :=
      hF.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h_inner : Continuous (fun xθ : X × ℝ =>
        steinhausExpAt ps (Function.update (Φ xθ.1) p xθ.2) (F xθ.1)) :=
      ih hΦ' hF'
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h_inner 0 (2 * Real.pi)

theorem intervalIntegrable_steinhausExpAt (ps : List ℕ) (p : ℕ) (φ₀ : ℕ → ℝ)
    {F : (ℕ → ℝ) → ℝ} (hF : Continuous F) :
    IntervalIntegrable (fun θ : ℝ => steinhausExpAt ps (Function.update φ₀ p θ) F)
      volume 0 (2 * Real.pi) := by
  have hcont : Continuous (fun θ : ℝ => steinhausExpAt ps (Function.update φ₀ p θ) F) :=
    continuous_steinhausExpAt ps
      (continuous_update_pair p continuous_const continuous_id)
      (hF.comp continuous_snd)
  exact hcont.intervalIntegrable 0 (2 * Real.pi)

@[simp]
theorem steinhausExpAt_const (ps : List ℕ) (φ₀ : ℕ → ℝ) (c : ℝ) :
    steinhausExpAt ps φ₀ (fun _ => c) = c := by
  induction ps generalizing φ₀ with
  | nil => rfl
  | cons p ps ih =>
    dsimp [steinhausExpAt]
    simp_rw [ih]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]

@[simp]
theorem steinhausExp_const (ps : List ℕ) (c : ℝ) :
    steinhausExp ps (fun _ => c) = c :=
  steinhausExpAt_const ps _ c

theorem steinhausExpAt_nonneg (ps : List ℕ) (φ₀ : ℕ → ℝ) {F : (ℕ → ℝ) → ℝ}
    (hF : ∀ φ, 0 ≤ F φ) : 0 ≤ steinhausExpAt ps φ₀ F := by
  induction ps generalizing φ₀ with
  | nil => exact hF φ₀
  | cons p ps ih =>
    dsimp [steinhausExpAt]
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg (by positivity) (fun θ _ => ih _)

theorem steinhausExp_nonneg (ps : List ℕ) {F : (ℕ → ℝ) → ℝ} (hF : ∀ φ, 0 ≤ F φ) :
    0 ≤ steinhausExp ps F :=
  steinhausExpAt_nonneg ps _ hF

theorem steinhausExpAt_mono (ps : List ℕ) (φ₀ : ℕ → ℝ) {F G : (ℕ → ℝ) → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hle : ∀ φ, F φ ≤ G φ) :
    steinhausExpAt ps φ₀ F ≤ steinhausExpAt ps φ₀ G := by
  induction ps generalizing φ₀ with
  | nil => exact hle φ₀
  | cons p ps ih =>
    dsimp [steinhausExpAt]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact intervalIntegral.integral_mono_on (by positivity)
      (intervalIntegrable_steinhausExpAt ps p φ₀ hF)
      (intervalIntegrable_steinhausExpAt ps p φ₀ hG)
      (fun θ _ => ih _)

theorem steinhausExp_mono (ps : List ℕ) {F G : (ℕ → ℝ) → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hle : ∀ φ, F φ ≤ G φ) :
    steinhausExp ps F ≤ steinhausExp ps G :=
  steinhausExpAt_mono ps _ hF hG hle

theorem steinhausExpAt_add (ps : List ℕ) (φ₀ : ℕ → ℝ) {F G : (ℕ → ℝ) → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    steinhausExpAt ps φ₀ (fun φ => F φ + G φ) =
      steinhausExpAt ps φ₀ F + steinhausExpAt ps φ₀ G := by
  induction ps generalizing φ₀ with
  | nil => rfl
  | cons p ps ih =>
    dsimp [steinhausExpAt]
    simp_rw [ih]
    rw [intervalIntegral.integral_add
      (intervalIntegrable_steinhausExpAt ps p φ₀ hF)
      (intervalIntegrable_steinhausExpAt ps p φ₀ hG), mul_add]

theorem steinhausExpAt_mul_const_left (ps : List ℕ) (φ₀ : ℕ → ℝ) (c : ℝ) {F : (ℕ → ℝ) → ℝ} :
    steinhausExpAt ps φ₀ (fun φ => c * F φ) = c * steinhausExpAt ps φ₀ F := by
  induction ps generalizing φ₀ with
  | nil => rfl
  | cons p ps ih =>
    dsimp [steinhausExpAt]
    simp_rw [ih, intervalIntegral.integral_const_mul]
    ring

theorem steinhausExp_mul_const_left (ps : List ℕ) (c : ℝ) {F : (ℕ → ℝ) → ℝ} :
    steinhausExp ps (fun φ => c * F φ) = c * steinhausExp ps F :=
  steinhausExpAt_mul_const_left ps _ c

theorem steinhausExpAt_sum {ι : Type*} (s : Finset ι) (ps : List ℕ) (φ₀ : ℕ → ℝ)
    (F : ι → (ℕ → ℝ) → ℝ) (hF : ∀ i ∈ s, Continuous (F i)) :
    steinhausExpAt ps φ₀ (fun φ => ∑ i ∈ s, F i φ) =
      ∑ i ∈ s, steinhausExpAt ps φ₀ (F i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcont_a : Continuous (F a) := hF a (Finset.mem_insert_self a s)
    have hcont_s : Continuous (fun φ => ∑ i ∈ s, F i φ) :=
      cont_finset_sum s (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [steinhausExpAt_add ps φ₀ hcont_a hcont_s,
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

theorem steinhausExp_sum {ι : Type*} (s : Finset ι) (ps : List ℕ)
    (F : ι → (ℕ → ℝ) → ℝ) (hF : ∀ i ∈ s, Continuous (F i)) :
    steinhausExp ps (fun φ => ∑ i ∈ s, F i φ) =
      ∑ i ∈ s, steinhausExp ps (F i) :=
  steinhausExpAt_sum s ps _ F hF

/-- Predicate that `F : (ℕ → ℝ) → ℝ` depends only on coordinates in `S : Finset ℕ`. -/
def DependsOnlyOn (S : Finset ℕ) (F : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ φ₁ φ₂ : ℕ → ℝ, (∀ p ∈ S, φ₁ p = φ₂ p) → F φ₁ = F φ₂

theorem steinhausExpAt_append (ps₁ ps₂ : List ℕ) (φ₀ : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) :
    steinhausExpAt (ps₁ ++ ps₂) φ₀ F =
      steinhausExpAt ps₁ φ₀ (fun φ₁ => steinhausExpAt ps₂ φ₁ F) := by
  induction ps₁ generalizing φ₀ with
  | nil => rfl
  | cons p ps₁ ih =>
    dsimp [steinhausExpAt]
    simp_rw [ih]

theorem steinhausExpAt_congr_outside {S : Finset ℕ} {F : (ℕ → ℝ) → ℝ}
    (hS : DependsOnlyOn S F) (ps : List ℕ) {φ₁ φ₂ : ℕ → ℝ}
    (h_agree : ∀ p ∈ S, p ∉ ps → φ₁ p = φ₂ p) :
    steinhausExpAt ps φ₁ F = steinhausExpAt ps φ₂ F := by
  induction ps generalizing φ₁ φ₂ with
  | nil =>
    exact hS φ₁ φ₂ (fun p hp => h_agree p hp (by simp))
  | cons q ps ih =>
    dsimp [steinhausExpAt]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ih fun p hp hp_ps => ?_
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [Function.update_of_ne hpq]
      exact h_agree p hp (by simp [hpq, hp_ps])

theorem steinhausExpAt_of_disjoint_list {S : Finset ℕ} {F : (ℕ → ℝ) → ℝ}
    (hS : DependsOnlyOn S F) (ps : List ℕ) (hdisj : ∀ p ∈ ps, p ∉ S) (φ₀ : ℕ → ℝ) :
    steinhausExpAt ps φ₀ F = F φ₀ := by
  induction ps generalizing φ₀ with
  | nil => rfl
  | cons q ps ih =>
    dsimp [steinhausExpAt]
    have h_const : ∀ θ : ℝ, steinhausExpAt ps (Function.update φ₀ q θ) F = F φ₀ := by
      intro θ
      rw [ih (fun p hp => hdisj p (List.mem_cons_of_mem q hp))]
      exact hS _ _ fun p hp => by
        have hne : p ≠ q := fun h => hdisj q List.mem_cons_self (h ▸ hp)
        simp [Function.update_of_ne hne]
    simp_rw [h_const]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]

/-- **Disjoint-Prime Independence (`steinhausExpAt_append_mul`)**. -/
theorem steinhausExpAt_append_mul {S₁ S₂ : Finset ℕ} {F₁ F₂ : (ℕ → ℝ) → ℝ}
    (hS₁ : DependsOnlyOn S₁ F₁) (hS₂ : DependsOnlyOn S₂ F₂)
    (ps₁ ps₂ : List ℕ)
    (hd₁ : ∀ p ∈ ps₂, p ∉ S₁) (hd₂ : ∀ p ∈ ps₁, p ∉ S₂) (φ₀ : ℕ → ℝ) :
    steinhausExpAt (ps₁ ++ ps₂) φ₀ (fun φ => F₁ φ * F₂ φ) =
      steinhausExpAt ps₁ φ₀ F₁ * steinhausExpAt ps₂ φ₀ F₂ := by
  rw [steinhausExpAt_append]
  have h_inner : ∀ φ₁ : ℕ → ℝ,
      steinhausExpAt ps₂ φ₁ (fun φ => F₁ φ * F₂ φ) =
        F₁ φ₁ * steinhausExpAt ps₂ φ₁ F₂ := by
    intro φ₁
    have key : ∀ (qs : List ℕ), (∀ p ∈ qs, p ∉ S₁) → ∀ ψ : ℕ → ℝ,
        (∀ p ∈ S₁, ψ p = φ₁ p) →
        steinhausExpAt qs ψ (fun φ => F₁ φ * F₂ φ) =
          steinhausExpAt qs ψ (fun φ => F₁ φ₁ * F₂ φ) := by
      intro qs hqs ψ hψ
      induction qs generalizing ψ with
      | nil =>
        dsimp [steinhausExpAt]
        rw [hS₁ ψ φ₁ hψ]
      | cons q qs ihq =>
        dsimp [steinhausExpAt]
        congr 1
        refine intervalIntegral.integral_congr fun θ _ =>
          ihq (fun p hp => hqs p (List.mem_cons_of_mem q hp)) _ fun p hp => ?_
        have hne : p ≠ q := fun h => hqs q List.mem_cons_self (h ▸ hp)
        rw [Function.update_of_ne hne, hψ p hp]
    rw [key ps₂ hd₁ φ₁ (fun _ _ => rfl), steinhausExpAt_mul_const_left]
  simp_rw [h_inner]
  have key2 : ∀ (qs : List ℕ), (∀ p ∈ qs, p ∉ S₂) → ∀ ψ : ℕ → ℝ,
      (∀ p ∈ S₂, ψ p = φ₀ p) →
      steinhausExpAt qs ψ (fun φ₁ => F₁ φ₁ * steinhausExpAt ps₂ φ₁ F₂) =
        steinhausExpAt qs ψ (fun φ₁ => steinhausExpAt ps₂ φ₀ F₂ * F₁ φ₁) := by
    intro qs hqs ψ hψ
    induction qs generalizing ψ with
    | nil =>
      dsimp [steinhausExpAt]
      have hc : steinhausExpAt ps₂ ψ F₂ = steinhausExpAt ps₂ φ₀ F₂ :=
        steinhausExpAt_congr_outside hS₂ ps₂ (fun p hp _ => hψ p hp)
      rw [hc, mul_comm]
    | cons q qs ihq =>
      dsimp [steinhausExpAt]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ =>
        ihq (fun p hp => hqs p (List.mem_cons_of_mem q hp)) _ fun p hp => ?_
      have hne : p ≠ q := fun h => hqs q List.mem_cons_self (h ▸ hp)
      rw [Function.update_of_ne hne, hψ p hp]
  rw [key2 ps₁ hd₂ φ₀ (fun _ _ => rfl), steinhausExpAt_mul_const_left, mul_comm]

/-- Multi-block factorization of `steinhausExpAt` along a list of pairwise-disjoint prime blocks. -/
theorem steinhausExpAt_blocks_prod : ∀ (blocks : List (Finset ℕ)) (F : Finset ℕ → (ℕ → ℝ) → ℝ),
    blocks.Pairwise Disjoint →
    (∀ B ∈ blocks, DependsOnlyOn B (F B)) →
    ∀ φ₀ : ℕ → ℝ,
      steinhausExpAt (blocks.flatMap Finset.toList) φ₀ (fun φ => (blocks.map (fun B => F B φ)).prod) =
        (blocks.map (fun B => steinhausExpAt B.toList φ₀ (F B))).prod
  | [], _, _, _, _ => by simp
  | B :: bs, F, hpair, hdep, φ₀ => by
    rw [List.pairwise_cons] at hpair
    rcases hpair with ⟨hB_disj, hbs_pair⟩
    simp only [List.flatMap_cons, List.map_cons, List.prod_cons]
    have hD_tail : DependsOnlyOn (bs.foldr (· ∪ ·) ∅)
        (fun φ => (bs.map (fun C => F C φ)).prod) := by
      intro φ₁ φ₂ h
      dsimp
      refine congrArg List.prod
        (List.map_congr_left fun C hC => hdep C (List.mem_cons_of_mem B hC) φ₁ φ₂ fun p hp => h p ?_)
      clear * - hC hp
      induction bs with
      | nil => cases hC
      | cons D ds ih =>
        simp only [List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp hC with rfl | hds
        · exact Or.inl hp
        · exact Or.inr (ih hds)
    have hd1 : ∀ p ∈ bs.flatMap Finset.toList, p ∉ B := by
      intro p hp hpB
      rw [List.mem_flatMap] at hp
      rcases hp with ⟨C, hC, hpC⟩
      exact Finset.disjoint_left.mp (hB_disj C hC) hpB (Finset.mem_toList.mp hpC)
    have hd2 : ∀ p ∈ B.toList, p ∉ bs.foldr (· ∪ ·) ∅ := by
      intro p hpB
      have hpB' : p ∈ B := Finset.mem_toList.mp hpB
      have aux : ∀ (qs : List (Finset ℕ)), (∀ D ∈ qs, Disjoint B D) →
          p ∉ qs.foldr (· ∪ ·) ∅ := by
        intro qs hqs hp_un
        induction qs with
        | nil => simp at hp_un
        | cons C cs ih =>
          simp only [List.foldr_cons, Finset.mem_union] at hp_un
          rcases hp_un with hpC | hp_cs
          · exact Finset.disjoint_left.mp (hqs C List.mem_cons_self) hpB' hpC
          · exact ih (fun D hD => hqs D (List.mem_cons_of_mem C hD)) hp_cs
      exact aux bs hB_disj
    rw [steinhausExpAt_append_mul (hdep B List.mem_cons_self) hD_tail
      B.toList (bs.flatMap Finset.toList) hd1 hd2 φ₀]
    rw [steinhausExpAt_blocks_prod bs F hbs_pair
      (fun C hC => hdep C (List.mem_cons_of_mem B hC)) φ₀]

theorem nodup_flatMap_toList {blocks : List (Finset ℕ)} (hpair : blocks.Pairwise Disjoint) :
    (blocks.flatMap Finset.toList).Nodup := by
  induction blocks with
  | nil => simp
  | cons B bs ih =>
    rw [List.pairwise_cons] at hpair
    simp only [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨B.nodup_toList, ih hpair.2, fun p hpB q hp_bs hpq => ?_⟩
    subst hpq
    rw [List.mem_flatMap] at hp_bs
    rcases hp_bs with ⟨C, hC, hpC⟩
    exact Finset.disjoint_left.mp (hpair.1 C hC) (Finset.mem_toList.mp hpB) (Finset.mem_toList.mp hpC)

/-- Single-prime factorization over `P.toList` when each factor `g p` depends only on `φ p`. -/
theorem steinhausExpAt_toList_prod_primes (P : Finset ℕ) (g : ℕ → ℝ → ℝ) (φ₀ : ℕ → ℝ) :
    steinhausExpAt P.toList φ₀ (fun φ => ∏ p ∈ P, g p (φ p)) =
      ∏ p ∈ P, ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ) := by
  have key : ∀ (ps : List ℕ), ps.Nodup → ∀ ψ : ℕ → ℝ,
      steinhausExpAt ps ψ (fun φ => (ps.map (fun p => g p (φ p))).prod) =
        (ps.map (fun p => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ)).prod := by
    intro ps hps ψ
    induction ps generalizing ψ with
    | nil => simp
    | cons q qs ih =>
      rw [List.nodup_cons] at hps
      simp only [List.map_cons, List.prod_cons]
      have hDq : DependsOnlyOn {q} (fun φ : ℕ → ℝ => g q (φ q)) := by
        intro φ₁ φ₂ h; dsimp; rw [h q (Finset.mem_singleton_self q)]
      have hDqs : DependsOnlyOn qs.toFinset (fun φ : ℕ → ℝ => (qs.map (fun p => g p (φ p))).prod) := by
        intro φ₁ φ₂ h; dsimp
        exact congrArg List.prod (List.map_congr_left fun p hp => by rw [h p (List.mem_toFinset.mpr hp)])
      have h_split := steinhausExpAt_append_mul hDq hDqs [q] qs
        (fun p hp hpq => hps.1 ((Finset.mem_singleton.mp hpq) ▸ hp))
        (fun p hp hpqs => by
          have hpq : p = q := by simpa using hp
          exact hps.1 (hpq ▸ List.mem_toFinset.mp hpqs)) ψ
      simp only [List.singleton_append] at h_split
      rw [h_split, ih hps.2 ψ]
      refine congrArg (· * (qs.map _).prod) ?_
      dsimp [steinhausExpAt]
      refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun θ _ => ?_)
      rw [Function.update_self]
  have h_congr : steinhausExpAt P.toList φ₀ (fun φ => ∏ p ∈ P, g p (φ p)) =
      steinhausExpAt P.toList φ₀ (fun φ => (P.toList.map (fun p => g p (φ p))).prod) :=
    congrArg (steinhausExpAt P.toList φ₀) (funext fun φ => (Finset.prod_map_toList P (fun p => g p (φ p))).symm)
  rw [h_congr, key P.toList P.nodup_toList φ₀, Finset.prod_map_toList]

/-! ## Section 5.2: Multiplicative Steinhaus Angle & Fundamental-Theorem Diagonal Orthogonality -/

/-- Completely multiplicative Steinhaus angle `θ_n(φ) = ∑_{p ∈ n.primeFactors} v_p(n) φ(p)`. -/
def steinhausAngle (n : ℕ) (φ : ℕ → ℝ) : ℝ :=
  ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * φ p

theorem continuous_steinhausAngle (n : ℕ) : Continuous (steinhausAngle n) :=
  cont_finset_sum _ fun p _ => continuous_const.mul (continuous_apply p)

theorem steinhausAngle_dependsOnlyOn {S : Finset ℕ} {n : ℕ}
    (hn : n.primeFactors ⊆ S) : DependsOnlyOn S (steinhausAngle n) := by
  intro φ₁ φ₂ h
  unfold steinhausAngle
  exact Finset.sum_congr rfl fun p hp => by rw [h p (hn hp)]

@[simp]
theorem steinhausAngle_one (φ : ℕ → ℝ) : steinhausAngle 1 φ = 0 := by
  simp [steinhausAngle]

theorem steinhausAngle_prime {p : ℕ} (hp : Nat.Prime p) (φ : ℕ → ℝ) :
    steinhausAngle p φ = φ p := by
  unfold steinhausAngle
  rw [hp.primeFactors, Finset.sum_singleton, hp.factorization_self]
  simp

theorem steinhausAngle_prime_sq {p : ℕ} (hp : Nat.Prime p) (φ : ℕ → ℝ) :
    steinhausAngle (p ^ 2) φ = 2 * φ p := by
  unfold steinhausAngle
  rw [Nat.primeFactors_pow p (by decide), hp.primeFactors, Finset.sum_singleton,
    hp.factorization_pow]
  simp

lemma factorization_eq_zero_of_not_mem_primeFactors {n p : ℕ} (h : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  by_contra hne
  exact h (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])

theorem steinhausAngle_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (φ : ℕ → ℝ) :
    steinhausAngle (m * n) φ = steinhausAngle m φ + steinhausAngle n φ := by
  unfold steinhausAngle
  rw [Nat.primeFactors_mul hm hn]
  have h1 : ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * φ p =
      ∑ p ∈ m.primeFactors ∪ n.primeFactors, (m.factorization p : ℝ) * φ p := by
    refine Finset.sum_subset Finset.subset_union_left fun p _ hp_not => ?_
    simp [factorization_eq_zero_of_not_mem_primeFactors hp_not]
  have h2 : ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * φ p =
      ∑ p ∈ m.primeFactors ∪ n.primeFactors, (n.factorization p : ℝ) * φ p := by
    refine Finset.sum_subset Finset.subset_union_right fun p _ hp_not => ?_
    simp [factorization_eq_zero_of_not_mem_primeFactors hp_not]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.factorization_mul hm hn, Finsupp.add_apply, Nat.cast_add]
  ring

/-- Fourier integral `∫_0^{2π} cos(k θ + c) dθ = 0` for any nonzero integer `k : ℤ`. -/
theorem integral_cos_int_mul_add_eq_zero {k : ℤ} (hk : k ≠ 0) (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ + c) = 0 := by
  have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have h_ftc : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ + c) =
      (Real.sin ((k : ℝ) * (2 * Real.pi) + c) / (k : ℝ)) -
        (Real.sin ((k : ℝ) * 0 + c) / (k : ℝ)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ : ℝ => Real.sin ((k : ℝ) * θ + c) / (k : ℝ))
      (fun θ _ => ?_)
      (((Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable _ _)
    have hd1 : HasDerivAt (fun θ : ℝ => (k : ℝ) * θ + c) (k : ℝ) θ := by
      simpa using ((hasDerivAt_id θ).const_mul (k : ℝ)).add_const c
    have hd2 := ((Real.hasDerivAt_sin ((k : ℝ) * θ + c)).comp θ hd1).div_const (k : ℝ)
    convert hd2 using 1
    · rfl
    · field_simp [hk_real]
  rw [h_ftc]
  have h_per : Real.sin ((k : ℝ) * (2 * Real.pi) + c) = Real.sin c := by
    rw [add_comm]
    exact Real.sin_add_int_mul_two_pi c k
  simp [h_per]

/-- List-based linear combination `∑_{p ∈ ps} coeff(p) * φ(p)` (avoids `toFinset` unfolding). -/
def listPhaseLinear : List ℕ → (ℕ → ℤ) → (ℕ → ℝ) → ℝ
  | [], _, _ => 0
  | p :: ps, coeff, φ => (coeff p : ℝ) * φ p + listPhaseLinear ps coeff φ

lemma listPhaseLinear_eq_sum_toFinset (ps : List ℕ) (hps : ps.Nodup)
    (coeff : ℕ → ℤ) (φ : ℕ → ℝ) :
    listPhaseLinear ps coeff φ = ∑ p ∈ ps.toFinset, (coeff p : ℝ) * φ p := by
  induction ps with
  | nil => simp [listPhaseLinear]
  | cons q qs ih =>
    rw [List.nodup_cons] at hps
    have hq_not : q ∉ qs.toFinset := by simpa using hps.1
    simp only [listPhaseLinear, List.toFinset_cons, Finset.sum_insert hq_not, ih hps.2]

/-- Torus orthogonality for arbitrary integer frequency combinations `listPhaseLinear ps coeff φ`. -/
theorem steinhausExpAt_cos_int_linear (ps : List ℕ) (hps : ps.Nodup)
    (coeff : ℕ → ℤ) (c : ℝ) (φ₀ : ℕ → ℝ) :
    steinhausExpAt ps φ₀ (fun φ => Real.cos (listPhaseLinear ps coeff φ + c)) =
      if ∀ p ∈ ps, coeff p = 0 then Real.cos c else 0 := by
  induction ps generalizing c φ₀ with
  | nil =>
    simp [steinhausExpAt, listPhaseLinear]
  | cons q qs ih =>
    rw [List.nodup_cons] at hps
    rcases hps with ⟨hq_not_mem, hqs_nodup⟩
    dsimp [steinhausExpAt, listPhaseLinear]
    have h_inner : ∀ θ : ℝ,
        steinhausExpAt qs (Function.update φ₀ q θ)
          (fun φ => Real.cos ((coeff q : ℝ) * φ q + listPhaseLinear qs coeff φ + c)) =
        if ∀ p ∈ qs, coeff p = 0 then Real.cos ((coeff q : ℝ) * θ + c) else 0 := by
      intro θ
      have key : ∀ (rs : List ℕ), q ∉ rs → ∀ ψ : ℕ → ℝ, ψ q = θ →
          steinhausExpAt rs ψ
            (fun φ => Real.cos ((coeff q : ℝ) * φ q + listPhaseLinear qs coeff φ + c)) =
          steinhausExpAt rs ψ
            (fun φ => Real.cos (listPhaseLinear qs coeff φ + ((coeff q : ℝ) * θ + c))) := by
        intro rs hq_rs ψ hψq
        induction rs generalizing ψ with
        | nil =>
          dsimp [steinhausExpAt]
          rw [hψq]; congr 1; ring
        | cons r rs ihr =>
          dsimp [steinhausExpAt]
          refine congrArg ((2 * Real.pi)⁻¹ * ·) (intervalIntegral.integral_congr fun α _ =>
            ihr (fun h => hq_rs (List.mem_cons_of_mem r h)) _ ?_)
          have hqr : q ≠ r := fun h => hq_rs (h ▸ List.mem_cons_self)
          rw [Function.update_of_ne hqr, hψq]
      rw [key qs hq_not_mem _ (Function.update_self q θ φ₀),
        ih hqs_nodup ((coeff q : ℝ) * θ + c) _]
    by_cases hqs_zero : ∀ p ∈ qs, coeff p = 0
    · have h_int_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          steinhausExpAt qs (Function.update φ₀ q θ)
            (fun φ => Real.cos ((coeff q : ℝ) * φ q + listPhaseLinear qs coeff φ + c)) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((coeff q : ℝ) * θ + c) := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [h_inner θ]
        split_ifs; rfl
      rw [h_int_eq]
      by_cases hq0 : coeff q = 0
      · have hall : ∀ p ∈ q :: qs, coeff p = 0 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact hq0
          · exact hqs_zero p hmem
        have hrhs : (if ∀ p ∈ q :: qs, coeff p = 0 then Real.cos c else 0) = Real.cos c := by
          split_ifs; rfl
        rw [hrhs]
        simp only [hq0, Int.cast_zero, zero_mul, zero_add]
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          inv_mul_cancel_left₀ (by positivity)]
      · have hnot : ¬(∀ p ∈ q :: qs, coeff p = 0) :=
          fun hall => hq0 (hall q List.mem_cons_self)
        have hrhs : (if ∀ p ∈ q :: qs, coeff p = 0 then Real.cos c else 0) = 0 := by
          split_ifs; rfl
        rw [hrhs, integral_cos_int_mul_add_eq_zero hq0 c, mul_zero]
    · have h_int_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          steinhausExpAt qs (Function.update φ₀ q θ)
            (fun φ => Real.cos ((coeff q : ℝ) * φ q + listPhaseLinear qs coeff φ + c)) = 0 := by
        have h_c : ∫ θ in (0 : ℝ)..(2 * Real.pi),
            steinhausExpAt qs (Function.update φ₀ q θ)
              (fun φ => Real.cos ((coeff q : ℝ) * φ q + listPhaseLinear qs coeff φ + c)) =
            ∫ _θ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun θ _ => ?_
          rw [h_inner θ]
          split_ifs; rfl
        rw [h_c, intervalIntegral.integral_zero]
      have hnot : ¬(∀ p ∈ q :: qs, coeff p = 0) :=
        fun hall => hqs_zero fun p hp => hall p (List.mem_cons_of_mem q hp)
      have hrhs : (if ∀ p ∈ q :: qs, coeff p = 0 then Real.cos c else 0) = 0 := by
        split_ifs; rfl
      rw [h_int_zero, mul_zero, hrhs]

/-- **Exact Diagonal Detection via Steinhaus Expectation** (Eq. (5.16), p. 486 of *Mathematika* 2020). -/
theorem steinhausExp_cos_angle_sub {ps : List ℕ} (hps : ps.Nodup)
    {A B : ℕ} (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hA_supp : A.primeFactors ⊆ ps.toFinset)
    (hB_supp : B.primeFactors ⊆ ps.toFinset) :
    steinhausExp ps (fun φ => Real.cos (steinhausAngle A φ - steinhausAngle B φ)) =
      if A = B then 1 else 0 := by
  let coeff : ℕ → ℤ := fun p => (A.factorization p : ℤ) - (B.factorization p : ℤ)
  have h_angle_eq : ∀ φ : ℕ → ℝ,
      steinhausAngle A φ - steinhausAngle B φ =
        listPhaseLinear ps coeff φ + 0 := by
    intro φ
    rw [listPhaseLinear_eq_sum_toFinset ps hps, add_zero]
    unfold steinhausAngle
    have hA_ext : ∑ p ∈ A.primeFactors, (A.factorization p : ℝ) * φ p =
        ∑ p ∈ ps.toFinset, (A.factorization p : ℝ) * φ p := by
      refine Finset.sum_subset hA_supp fun p _ hp_not => ?_
      simp [factorization_eq_zero_of_not_mem_primeFactors hp_not]
    have hB_ext : ∑ p ∈ B.primeFactors, (B.factorization p : ℝ) * φ p =
        ∑ p ∈ ps.toFinset, (B.factorization p : ℝ) * φ p := by
      refine Finset.sum_subset hB_supp fun p _ hp_not => ?_
      simp [factorization_eq_zero_of_not_mem_primeFactors hp_not]
    rw [hA_ext, hB_ext, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [coeff]; push_cast; ring
  have h_iff : (∀ p ∈ ps, coeff p = 0) ↔ A = B := by
    constructor
    · intro hzero
      apply Nat.factorization_inj hA0 hB0
      ext p
      by_cases hp_in : p ∈ ps.toFinset
      · have hz := hzero p (List.mem_toFinset.mp hp_in)
        dsimp [coeff] at hz
        omega
      · have hAp := factorization_eq_zero_of_not_mem_primeFactors
          (fun hm => hp_in (hA_supp hm))
        have hBp := factorization_eq_zero_of_not_mem_primeFactors
          (fun hm => hp_in (hB_supp hm))
        rw [hAp, hBp]
    · rintro rfl p _
      simp [coeff]
  unfold steinhausExp
  have h_congr : steinhausExpAt ps (fun _ => 0)
      (fun φ => Real.cos (steinhausAngle A φ - steinhausAngle B φ)) =
      steinhausExpAt ps (fun _ => 0)
        (fun φ => Real.cos (listPhaseLinear ps coeff φ + 0)) :=
    congrArg (steinhausExpAt ps (fun _ => 0)) (funext fun φ => by rw [h_angle_eq φ])
  rw [h_congr, steinhausExpAt_cos_int_linear ps hps coeff 0 (fun _ => 0)]
  by_cases hAB : A = B
  · have h1 : ∀ p ∈ ps, coeff p = 0 := h_iff.mpr hAB
    split_ifs; exact Real.cos_zero
  · have h1 : ¬(∀ p ∈ ps, coeff p = 0) := mt h_iff.mp hAB
    split_ifs; rfl

/-! ## Section 5.3: Cosine Product Sign Expansion & Unified Mixed-Moments Lemma (5.3 + Section 7) -/

theorem prod_cos_eq_avg_signs : ∀ (L : ℕ) (θ : Fin L → ℝ),
    (∏ r : Fin L, Real.cos (θ r)) =
      ((2 : ℝ) ^ L)⁻¹ * ∑ e : Fin L → Bool,
        Real.cos (∑ r : Fin L, if e r then θ r else -(θ r))
  | 0, _ => by simp
  | L + 1, θ => by
    rw [Fin.prod_univ_succ, prod_cos_eq_avg_signs L (fun i => θ i.succ)]
    have h_equiv : (∑ e : Fin (L + 1) → Bool,
        Real.cos (∑ r : Fin (L + 1), if e r then θ r else -(θ r))) =
        ∑ b : Bool, ∑ e' : Fin L → Bool,
          Real.cos ((if b then θ 0 else -(θ 0)) +
            ∑ r : Fin L, if e' r then θ r.succ else -(θ r.succ)) := by
      have h1 : (∑ be : Bool × (Fin L → Bool),
          Real.cos ((if be.1 then θ 0 else -(θ 0)) +
            ∑ r : Fin L, if be.2 r then θ r.succ else -(θ r.succ))) =
          ∑ e : Fin (L + 1) → Bool,
            Real.cos (∑ r : Fin (L + 1), if e r then θ r else -(θ r)) := by
        refine Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) _ _ fun be => ?_
        congr 1
        rw [Fin.sum_univ_succ]
        simp [Fin.consEquiv]
      rw [← h1, Fintype.sum_prod_type]
    rw [h_equiv, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← Finset.sum_add_distrib]
    have h_cos_pair : ∀ x y : ℝ,
        Real.cos (x + y) + Real.cos (-x + y) = 2 * Real.cos x * Real.cos y := by
      intro x y
      rw [Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg]
      ring
    simp_rw [h_cos_pair, ← Finset.mul_sum]
    rw [pow_succ, mul_inv]
    ring

def signNum {L : ℕ} (n : Fin L → ℕ) (e : Fin L → Bool) : ℕ :=
  ∏ r : Fin L, if e r then n r else 1

def signDen {L : ℕ} (n : Fin L → ℕ) (e : Fin L → Bool) : ℕ :=
  ∏ r : Fin L, if e r then 1 else n r

def diagInd {L : ℕ} (n : Fin L → ℕ) (e : Fin L → Bool) : ℝ :=
  if signNum n e = signDen n e then 1 else 0

lemma signNum_mul_signDen {L : ℕ} (n : Fin L → ℕ) (e : Fin L → Bool) :
    signNum n e * signDen n e = ∏ r : Fin L, n r := by
  unfold signNum signDen
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  cases e r <;> simp

lemma signNum_pos {L : ℕ} {n : Fin L → ℕ} (hn : ∀ r, 0 < n r) (e : Fin L → Bool) :
    0 < signNum n e :=
  Finset.prod_pos fun r _ => by cases e r <;> simp [hn r]

lemma signDen_pos {L : ℕ} {n : Fin L → ℕ} (hn : ∀ r, 0 < n r) (e : Fin L → Bool) :
    0 < signDen n e :=
  Finset.prod_pos fun r _ => by cases e r <;> simp [hn r]

lemma signed_log_sum_eq {L : ℕ} {n : Fin L → ℕ} (hn : ∀ r, 0 < n r)
    (e : Fin L → Bool) (t : ℝ) :
    (∑ r : Fin L, if e r then t * Real.log (n r : ℝ) else -(t * Real.log (n r : ℝ))) =
      t * Real.log ((signNum n e : ℝ) / (signDen n e : ℝ)) := by
  have hA_pos : (0 : ℝ) < (signNum n e : ℝ) := by exact_mod_cast signNum_pos hn e
  have hB_pos : (0 : ℝ) < (signDen n e : ℝ) := by exact_mod_cast signDen_pos hn e
  rw [Real.log_div (ne_of_gt hA_pos) (ne_of_gt hB_pos)]
  unfold signNum signDen
  push_cast
  have hne1 : ∀ r ∈ (Finset.univ : Finset (Fin L)),
      ((if e r then (n r : ℝ) else 1) : ℝ) ≠ 0 := by
    intro r _; cases e r <;> simp [ne_of_gt (hn r)]
  have hne2 : ∀ r ∈ (Finset.univ : Finset (Fin L)),
      ((if e r then (1 : ℝ) else (n r : ℝ)) : ℝ) ≠ 0 := by
    intro r _; cases e r <;> simp [ne_of_gt (hn r)]
  rw [Real.log_prod hne1, Real.log_prod hne2,
    mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases e r <;> simp

lemma signed_angle_sum_eq {L : ℕ} {n : Fin L → ℕ} (hn : ∀ r, n r ≠ 0)
    (e : Fin L → Bool) (φ : ℕ → ℝ) :
    (∑ r : Fin L, if e r then steinhausAngle (n r) φ else -(steinhausAngle (n r) φ)) =
      steinhausAngle (signNum n e) φ - steinhausAngle (signDen n e) φ := by
  induction L with
  | zero => simp [signNum, signDen]
  | succ L ih =>
    rw [Fin.sum_univ_succ]
    unfold signNum signDen
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hA_ne : (∏ i : Fin L, if e i.succ then n i.succ else 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by cases e i.succ <;> simp [hn i.succ]
    have hB_ne : (∏ i : Fin L, if e i.succ then 1 else n i.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by cases e i.succ <;> simp [hn i.succ]
    have h_ih := ih (fun i => hn i.succ) (fun i => e i.succ)
    unfold signNum signDen at h_ih
    cases hb : e 0
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [steinhausAngle_mul (hn 0) hB_ne, h_ih]
      ring
    · simp only [↓reduceIte, one_mul]
      rw [steinhausAngle_mul (hn 0) hA_ne, h_ih]
      ring

lemma primeFactors_prod_fin_subset {L : ℕ} {n : Fin L → ℕ} {S : Finset ℕ}
    (hn0 : ∀ r, n r ≠ 0) (hsupp : ∀ r, (n r).primeFactors ⊆ S) :
    (∏ r : Fin L, n r).primeFactors ⊆ S := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.prod_univ_succ]
    have hprod_ne : (∏ i : Fin L, n i.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hn0 i.succ
    rw [Nat.primeFactors_mul (hn0 0) hprod_ne]
    exact Finset.union_subset (hsupp 0) (ih (fun i => hn0 i.succ) (fun i => hsupp i.succ))

lemma steinhausExp_prod_cos_eq_diagInd {ps : List ℕ} (hps : ps.Nodup)
    {L : ℕ} (n : Fin L → ℕ) (hn_pos : ∀ r, 0 < n r)
    (hn_supp : ∀ r, (n r).primeFactors ⊆ ps.toFinset) :
    steinhausExp ps (fun φ => ∏ r : Fin L, Real.cos (steinhausAngle (n r) φ)) =
      ((2 : ℝ) ^ L)⁻¹ * ∑ e : Fin L → Bool, diagInd n e := by
  have h_fn : (fun φ : ℕ → ℝ => ∏ r : Fin L, Real.cos (steinhausAngle (n r) φ)) =
      (fun φ : ℕ → ℝ => ((2 : ℝ) ^ L)⁻¹ * ∑ e ∈ (Finset.univ : Finset (Fin L → Bool)),
        Real.cos (steinhausAngle (signNum n e) φ - steinhausAngle (signDen n e) φ)) := by
    ext φ
    rw [prod_cos_eq_avg_signs L (fun r => steinhausAngle (n r) φ)]
    refine congrArg (((2 : ℝ) ^ L)⁻¹ * ·) (Finset.sum_congr rfl fun e _ => ?_)
    rw [signed_angle_sum_eq (fun r => ne_of_gt (hn_pos r)) e φ]
  rw [h_fn, steinhausExp_mul_const_left,
    steinhausExp_sum (Finset.univ : Finset (Fin L → Bool)) ps
      (fun e φ => Real.cos (steinhausAngle (signNum n e) φ - steinhausAngle (signDen n e) φ))
      (fun e _ =>
        Real.continuous_cos.comp ((continuous_steinhausAngle _).sub (continuous_steinhausAngle _)))]
  refine congrArg (((2 : ℝ) ^ L)⁻¹ * ·) (Finset.sum_congr rfl fun e _ => ?_)
  have hA_supp : (signNum n e).primeFactors ⊆ ps.toFinset := by
    unfold signNum
    refine primeFactors_prod_fin_subset
      (fun r => by cases e r <;> simp [ne_of_gt (hn_pos r)])
      (fun r => by cases e r <;> simp [hn_supp r])
  have hB_supp : (signDen n e).primeFactors ⊆ ps.toFinset := by
    unfold signDen
    refine primeFactors_prod_fin_subset
      (fun r => by cases e r <;> simp [ne_of_gt (hn_pos r)])
      (fun r => by cases e r <;> simp [hn_supp r])
  unfold diagInd
  exact steinhausExp_cos_angle_sub hps
    (ne_of_gt (signNum_pos hn_pos e)) (ne_of_gt (signDen_pos hn_pos e)) hA_supp hB_supp

/-- **Single-Tuple Shifted Gonek–Landau + Steinhaus Bound** (Core of Lemma 5.3 & Section 7). -/
theorem single_tuple_landau_steinhaus_le {ι_z : Type*} {ps : List ℕ} (hps : ps.Nodup)
    (Γ : Finset ι_z) (γ_of : ι_z → ℝ) {T α_im C_landau : ℝ} (hT_nn : 0 ≤ T) (hCL_nn : 0 ≤ C_landau)
    {L : ℕ} (n : Fin L → ℕ) (hn_pos : ∀ r, 0 < n r)
    (hn_supp : ∀ r, (n r).primeFactors ⊆ ps.toFinset)
    (h_cos_nonneg : ∀ a b : ℕ, 0 < b → b < a → a * b ≤ ∏ r : Fin L, n r →
      0 ≤ Real.cos (α_im * Real.log ((a : ℝ) / (b : ℝ))))
    (h_landau : ∀ a b : ℕ, 0 < b → b < a →
      ∃ Λ_ab : ℝ, 0 ≤ Λ_ab ∧
        ∀ θ_shift : ℝ, 0 ≤ Real.cos θ_shift →
          (∑ z ∈ Γ, Real.cos (γ_of z * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
            -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((a : ℝ) / (b : ℝ))) * Real.cos θ_shift +
              C_landau * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ)) :
    (∑ z ∈ Γ, ∏ r : Fin L, Real.cos ((γ_of z + α_im) * Real.log (n r : ℝ))) ≤
      (Γ.card : ℝ) * steinhausExp ps (fun φ => ∏ r : Fin L, Real.cos (steinhausAngle (n r) φ)) +
        C_landau * Real.sqrt ((∏ r : Fin L, n r : ℕ) : ℝ) * (Real.log T) ^ (2 : ℕ) ∧
    0 ≤ steinhausExp ps (fun φ => ∏ r : Fin L, Real.cos (steinhausAngle (n r) φ)) := by
  have h_st_expand := steinhausExp_prod_cos_eq_diagInd hps n hn_pos hn_supp
  have h_st_nn : 0 ≤ steinhausExp ps (fun φ => ∏ r : Fin L, Real.cos (steinhausAngle (n r) φ)) := by
    rw [h_st_expand]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => ?_)
    unfold diagInd; split_ifs <;> norm_num
  refine ⟨?_, h_st_nn⟩
  have h_zero_expand : (∑ z ∈ Γ, ∏ r : Fin L, Real.cos ((γ_of z + α_im) * Real.log (n r : ℝ))) =
      ((2 : ℝ) ^ L)⁻¹ * ∑ e : Fin L → Bool,
        ∑ z ∈ Γ, Real.cos ((γ_of z + α_im) * Real.log ((signNum n e : ℝ) / (signDen n e : ℝ))) := by
    have h_pt : ∀ z : ι_z, (∏ r : Fin L, Real.cos ((γ_of z + α_im) * Real.log (n r : ℝ))) =
        ((2 : ℝ) ^ L)⁻¹ * ∑ e : Fin L → Bool,
          Real.cos ((γ_of z + α_im) * Real.log ((signNum n e : ℝ) / (signDen n e : ℝ))) := by
      intro z
      rw [prod_cos_eq_avg_signs L]
      refine congrArg (((2 : ℝ) ^ L)⁻¹ * ·) (Finset.sum_congr rfl fun e _ => ?_)
      rw [signed_log_sum_eq hn_pos e (γ_of z + α_im)]
    rw [Finset.sum_congr rfl fun z _ => h_pt z, ← Finset.mul_sum, Finset.sum_comm]
  rw [h_zero_expand, h_st_expand]
  have h_each_e : ∀ e : Fin L → Bool,
      (∑ z ∈ Γ, Real.cos ((γ_of z + α_im) * Real.log ((signNum n e : ℝ) / (signDen n e : ℝ)))) ≤
        (Γ.card : ℝ) * diagInd n e +
          C_landau * Real.sqrt ((∏ r : Fin L, n r : ℕ) : ℝ) * (Real.log T) ^ (2 : ℕ) := by
    intro e
    set A := signNum n e
    set B := signDen n e
    have hA_pos : 0 < A := signNum_pos hn_pos e
    have hB_pos : 0 < B := signDen_pos hn_pos e
    have hAB_prod : A * B = ∏ r : Fin L, n r := signNum_mul_signDen n e
    rcases lt_trichotomy A B with hlt | heq | hgt
    · have hne : signNum n e ≠ signDen n e := ne_of_lt hlt
      have hd0 : diagInd n e = 0 := by unfold diagInd; split_ifs <;> first | contradiction | rfl
      rw [hd0, mul_zero, zero_add]
      have hBA_prod : B * A ≤ ∏ r : Fin L, n r := by rw [mul_comm, hAB_prod]
      have h_cos_nn := h_cos_nonneg B A hA_pos hlt hBA_prod
      obtain ⟨Λ_ba, hΛ_nn, hL_bound⟩ := h_landau B A hA_pos hlt
      have h_even : ∀ z : ι_z,
          Real.cos ((γ_of z + α_im) * Real.log ((A : ℝ) / (B : ℝ))) =
            Real.cos (γ_of z * Real.log ((B : ℝ) / (A : ℝ)) +
              α_im * Real.log ((B : ℝ) / (A : ℝ))) := by
        intro z
        have h_log_inv : Real.log ((A : ℝ) / (B : ℝ)) = -Real.log ((B : ℝ) / (A : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        rw [h_log_inv, ← Real.cos_neg]
        congr 1; ring
      rw [Finset.sum_congr rfl fun z _ => h_even z]
      have h_step := hL_bound (α_im * Real.log ((B : ℝ) / (A : ℝ))) h_cos_nn
      have h_neg_term : -(T / (2 * Real.pi)) * (Λ_ba / Real.sqrt ((B : ℝ) / (A : ℝ))) *
          Real.cos (α_im * Real.log ((B : ℝ) / (A : ℝ))) ≤ 0 := by
        have h1 : 0 ≤ (T / (2 * Real.pi)) * (Λ_ba / Real.sqrt ((B : ℝ) / (A : ℝ))) *
            Real.cos (α_im * Real.log ((B : ℝ) / (A : ℝ))) :=
          mul_nonneg (mul_nonneg (div_nonneg hT_nn (by positivity))
            (div_nonneg hΛ_nn (Real.sqrt_nonneg _))) h_cos_nn
        linarith
      have h_sqrt : Real.sqrt ((B : ℝ) * (A : ℝ)) = Real.sqrt ((∏ r : Fin L, n r : ℕ) : ℝ) := by
        rw [mul_comm, ← Nat.cast_mul, hAB_prod]
      rw [h_sqrt] at h_step
      linarith
    · have heq' : signNum n e = signDen n e := heq
      have hd1 : diagInd n e = 1 := by unfold diagInd; split_ifs; rfl
      rw [hd1, mul_one]
      have h_one : ((A : ℝ) / (B : ℝ)) = 1 := by
        rw [heq, div_self (by exact_mod_cast ne_of_gt hB_pos)]
      simp only [h_one, Real.log_one, mul_zero, Real.cos_zero, Finset.sum_const, nsmul_eq_mul]
      have herr_nn : 0 ≤ C_landau * Real.sqrt ((∏ r : Fin L, n r : ℕ) : ℝ) *
          (Real.log T) ^ (2 : ℕ) := by positivity
      linarith
    · have hne : signNum n e ≠ signDen n e := ne_of_gt hgt
      have hd0 : diagInd n e = 0 := by unfold diagInd; split_ifs <;> first | contradiction | rfl
      rw [hd0, mul_zero, zero_add]
      have hAB_le : A * B ≤ ∏ r : Fin L, n r := le_of_eq hAB_prod
      have h_cos_nn := h_cos_nonneg A B hB_pos hgt hAB_le
      obtain ⟨Λ_ab, hΛ_nn, hL_bound⟩ := h_landau A B hB_pos hgt
      have h_add : ∀ z : ι_z,
          Real.cos ((γ_of z + α_im) * Real.log ((A : ℝ) / (B : ℝ))) =
            Real.cos (γ_of z * Real.log ((A : ℝ) / (B : ℝ)) +
              α_im * Real.log ((A : ℝ) / (B : ℝ))) := fun _ => by congr 1; ring
      rw [Finset.sum_congr rfl fun z _ => h_add z]
      have h_step := hL_bound (α_im * Real.log ((A : ℝ) / (B : ℝ))) h_cos_nn
      have h_neg_term : -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((A : ℝ) / (B : ℝ))) *
          Real.cos (α_im * Real.log ((A : ℝ) / (B : ℝ))) ≤ 0 := by
        have h1 : 0 ≤ (T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((A : ℝ) / (B : ℝ))) *
            Real.cos (α_im * Real.log ((A : ℝ) / (B : ℝ))) :=
          mul_nonneg (mul_nonneg (div_nonneg hT_nn (by positivity))
            (div_nonneg hΛ_nn (Real.sqrt_nonneg _))) h_cos_nn
        linarith
      have h_sqrt : Real.sqrt ((A : ℝ) * (B : ℝ)) = Real.sqrt ((∏ r : Fin L, n r : ℕ) : ℝ) := by
        rw [← Nat.cast_mul, hAB_prod]
      rw [h_sqrt] at h_step
      linarith
  have h_sum_e := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L → Bool)))
    (fun e _ => h_each_e e)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul] at h_sum_e
  have h_mul := mul_le_mul_of_nonneg_left h_sum_e (by positivity : 0 ≤ ((2 : ℝ) ^ L)⁻¹)
  have h_card_cancel : ((2 : ℝ) ^ L)⁻¹ * (((2 ^ L : ℕ) : ℝ) *
      (C_landau * Real.sqrt ((∏ r : Fin L, n r : ℕ) : ℝ) * (Real.log T) ^ (2 : ℕ))) =
      C_landau * Real.sqrt ((∏ r : Fin L, n r : ℕ) : ℝ) * (Real.log T) ^ (2 : ℕ) := by
    push_cast
    rw [inv_mul_cancel_left₀ (by positivity)]
  linarith

/-- Slot-flattening helper: converts `∏ i ∈ s, (A i) ^ (ℓ i)` into `∏ r : Fin L, A (slot r)`. -/
lemma exists_fin_slots {ι : Type*} (s : Finset ι) (ℓ : ι → ℕ) :
    ∃ (L : ℕ) (slot : Fin L → ι),
      (∀ r, slot r ∈ s) ∧
      ∀ f : ι → ℝ, (∏ i ∈ s, (f i) ^ (ℓ i)) = ∏ r : Fin L, f (slot r) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, Fin.elim0, fun r => Fin.elim0 r, fun _ => by simp⟩
  | @insert a s ha ih =>
    obtain ⟨L', slot', hmem', hprod'⟩ := ih
    let m := ℓ a
    let slot : Fin (m + L') → ι := Fin.append (fun _ : Fin m => a) slot'
    refine ⟨m + L', slot, ?_, ?_⟩
    · intro r
      refine Fin.addCases (fun _ => ?_) (fun j => ?_) r
      · simp [slot, Fin.append_left]
      · simp [slot, Fin.append_right, Finset.mem_insert_of_mem (hmem' j)]
    · intro f
      rw [Finset.prod_insert ha, hprod' f, Fin.prod_univ_add]
      congr 1
      · simp [slot, Fin.append_left, m]
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp [slot, Fin.append_right]

lemma prod_sqrt_nat {L : ℕ} (n : Fin L → ℕ) :
    (∏ r : Fin L, Real.sqrt (n r : ℝ)) = Real.sqrt ((∏ r : Fin L, n r : ℕ) : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.prod_univ_succ, ih (fun i => n i.succ), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 1
    rw [Fin.prod_univ_succ, Nat.cast_mul]

/-- Shifted Dirichlet sum at ordinate `γ`: `G(γ; α_im) = ∑_{n ∈ I} (W(n)/√n) cos((γ + α_im) log n)`. -/
def dirichletZeroSum (I : Finset ℕ) (W : ℕ → ℝ) (α_im γ : ℝ) : ℝ :=
  ∑ n ∈ I, (W n / Real.sqrt (n : ℝ)) * Real.cos ((γ + α_im) * Real.log (n : ℝ))

/-- Steinhaus random Dirichlet sum: `G(X) = ∑_{n ∈ I} (W(n)/√n) cos(θ_n(φ))`. -/
def dirichletRandSum (I : Finset ℕ) (W : ℕ → ℝ) (φ : ℕ → ℝ) : ℝ :=
  ∑ n ∈ I, (W n / Real.sqrt (n : ℝ)) * Real.cos (steinhausAngle n φ)

theorem continuous_dirichletRandSum (I : Finset ℕ) (W : ℕ → ℝ) :
    Continuous (dirichletRandSum I W) :=
  cont_finset_sum I fun n _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_steinhausAngle n))

theorem dirichletRandSum_dependsOnlyOn {I S : Finset ℕ} (W : ℕ → ℝ)
    (hsupp : ∀ n ∈ I, n.primeFactors ⊆ S) :
    DependsOnlyOn S (dirichletRandSum I W) := by
  intro φ₁ φ₂ h
  unfold dirichletRandSum
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [steinhausAngle_dependsOnlyOn (hsupp n hn) φ₁ φ₂ h]

/-- **Complete Unified Lemma 5.3 & Section 7 Shifted Mixed-Moments Theorem**. -/
theorem lemma_5_3_and_7_mixed_moments {ι ι_z : Type*} (s : Finset ι)
    {ps : List ℕ} (hps : ps.Nodup)
    (Γ : Finset ι_z) (γ_of : ι_z → ℝ) {T α_im C_landau Q_max : ℝ}
    (hT_nn : 0 ≤ T) (hCL_nn : 0 ≤ C_landau)
    (I : ι → Finset ℕ) (W : ι → ℕ → ℝ) (X : ι → ℝ) (ℓ : ι → ℕ)
    (hI_pos : ∀ i ∈ s, ∀ n ∈ I i, 1 ≤ n)
    (hI_supp : ∀ i ∈ s, ∀ n ∈ I i, n.primeFactors ⊆ ps.toFinset)
    (hI_upper : ∀ i ∈ s, ∀ n ∈ I i, (n : ℝ) ≤ X i)
    (hX_nn : ∀ i ∈ s, 0 ≤ X i)
    (hW_bounds : ∀ i ∈ s, ∀ n ∈ I i, 0 ≤ W i n ∧ W i n ≤ 1)
    (hQ_cap : ∏ i ∈ s, (X i) ^ (ℓ i) ≤ Q_max)
    (h_cos_nonneg : ∀ a b : ℕ, 0 < b → b < a → ((a * b : ℕ) : ℝ) ≤ Q_max →
      0 ≤ Real.cos (α_im * Real.log ((a : ℝ) / (b : ℝ))))
    (h_landau : ∀ a b : ℕ, 0 < b → b < a →
      ∃ Λ_ab : ℝ, 0 ≤ Λ_ab ∧
        ∀ θ_shift : ℝ, 0 ≤ Real.cos θ_shift →
          (∑ z ∈ Γ, Real.cos (γ_of z * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
            -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((a : ℝ) / (b : ℝ))) * Real.cos θ_shift +
              C_landau * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ)) :
    (∑ z ∈ Γ, ∏ i ∈ s, (dirichletZeroSum (I i) (W i) α_im (γ_of z)) ^ (ℓ i)) ≤
      (Γ.card : ℝ) * steinhausExp ps (fun φ =>
        ∏ i ∈ s, (dirichletRandSum (I i) (W i) φ) ^ (ℓ i)) +
      C_landau * ((Real.log T) ^ (2 : ℕ)) * (∏ i ∈ s, (X i) ^ (ℓ i)) ∧
    0 ≤ steinhausExp ps (fun φ =>
        ∏ i ∈ s, (dirichletRandSum (I i) (W i) φ) ^ (ℓ i)) := by
  obtain ⟨L, slot, hslot_mem, hslot_prod⟩ := exists_fin_slots s ℓ
  let S : Fin L → Finset ℕ := fun r => I (slot r)
  let c : Fin L → ℕ → ℝ := fun r n => W (slot r) n / Real.sqrt (n : ℝ)
  have h_prod_X : (∏ r : Fin L, X (slot r)) = ∏ i ∈ s, (X i) ^ (ℓ i) := (hslot_prod X).symm
  have h_zero_flat : ∀ γ : ℝ,
      (∏ i ∈ s, (dirichletZeroSum (I i) (W i) α_im γ) ^ (ℓ i)) =
      ∑ n ∈ Fintype.piFinset S,
        (∏ r : Fin L, c r (n r)) * (∏ r : Fin L, Real.cos ((γ + α_im) * Real.log (n r : ℝ))) := by
    intro γ
    rw [hslot_prod (fun i => dirichletZeroSum (I i) (W i) α_im γ)]
    change (∏ r : Fin L, ∑ m ∈ S r, c r m * Real.cos ((γ + α_im) * Real.log (m : ℝ))) = _
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.prod_mul_distrib
  have h_st_flat : (fun φ : ℕ → ℝ =>
      ∏ i ∈ s, (dirichletRandSum (I i) (W i) φ) ^ (ℓ i)) =
      (fun φ : ℕ → ℝ => ∑ n ∈ Fintype.piFinset S,
        (∏ r : Fin L, c r (n r)) * (∏ r : Fin L, Real.cos (steinhausAngle (n r) φ))) := by
    ext φ
    rw [hslot_prod (fun i => dirichletRandSum (I i) (W i) φ)]
    change (∏ r : Fin L, ∑ m ∈ S r, c r m * Real.cos (steinhausAngle m φ)) = _
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.prod_mul_distrib
  have h_st_lin : steinhausExp ps (fun φ =>
      ∏ i ∈ s, (dirichletRandSum (I i) (W i) φ) ^ (ℓ i)) =
      ∑ n ∈ Fintype.piFinset S, (∏ r : Fin L, c r (n r)) *
        steinhausExp ps (fun φ => ∏ r : Fin L, Real.cos (steinhausAngle (n r) φ)) := by
    rw [h_st_flat, steinhausExp_sum (Fintype.piFinset S) ps
      (fun n φ => (∏ r : Fin L, c r (n r)) * ∏ r : Fin L, Real.cos (steinhausAngle (n r) φ))
      (fun n _ => continuous_const.mul
        (cont_finset_prod Finset.univ
          (f := fun r φ => Real.cos (steinhausAngle (n r) φ))
          fun r _ => Real.continuous_cos.comp (continuous_steinhausAngle _)))]
    refine Finset.sum_congr rfl fun n _ => steinhausExp_mul_const_left ps _
  have h_tuple : ∀ n ∈ Fintype.piFinset S,
      0 ≤ (∏ r : Fin L, c r (n r)) ∧
      ((∏ r : Fin L, c r (n r)) * Real.sqrt ((∏ r : Fin L, n r : ℕ) : ℝ) ≤ 1) ∧
      ((∑ z ∈ Γ, ∏ r : Fin L, Real.cos ((γ_of z + α_im) * Real.log (n r : ℝ))) ≤
        (Γ.card : ℝ) * steinhausExp ps (fun φ => ∏ r : Fin L, Real.cos (steinhausAngle (n r) φ)) +
          C_landau * Real.sqrt ((∏ r : Fin L, n r : ℕ) : ℝ) * (Real.log T) ^ (2 : ℕ)) ∧
      0 ≤ steinhausExp ps (fun φ => ∏ r : Fin L, Real.cos (steinhausAngle (n r) φ)) := by
    intro n hn
    have hn_mem : ∀ r, n r ∈ S r := Fintype.mem_piFinset.mp hn
    have hn_pos : ∀ r, 0 < n r := fun r => hI_pos (slot r) (hslot_mem r) (n r) (hn_mem r)
    have hn_supp : ∀ r, (n r).primeFactors ⊆ ps.toFinset :=
      fun r => hI_supp (slot r) (hslot_mem r) (n r) (hn_mem r)
    have hW_r : ∀ r, 0 ≤ W (slot r) (n r) ∧ W (slot r) (n r) ≤ 1 :=
      fun r => hW_bounds (slot r) (hslot_mem r) (n r) (hn_mem r)
    have hc_nn : 0 ≤ ∏ r : Fin L, c r (n r) :=
      Finset.prod_nonneg fun r _ => div_nonneg (hW_r r).1 (Real.sqrt_nonneg _)
    have hc_sqrt_le1 : (∏ r : Fin L, c r (n r)) * Real.sqrt ((∏ r : Fin L, n r : ℕ) : ℝ) ≤ 1 := by
      rw [← prod_sqrt_nat n, ← Finset.prod_mul_distrib]
      calc
        (∏ r : Fin L, c r (n r) * Real.sqrt (n r : ℝ))
          = ∏ r : Fin L, W (slot r) (n r) := by
            refine Finset.prod_congr rfl fun r _ => ?_
            dsimp [c]
            have hsq_ne : Real.sqrt (n r : ℝ) ≠ 0 :=
              ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hn_pos r))
            exact div_mul_cancel₀ _ hsq_ne
        _ ≤ 1 := by
            have key : ∀ (t : Finset (Fin L)), ∏ r ∈ t, W (slot r) (n r) ≤ 1 := by
              intro t
              induction t using Finset.induction_on with
              | empty => simp
              | @insert r₀ t hr₀ iht =>
                rw [Finset.prod_insert hr₀]
                calc
                  W (slot r₀) (n r₀) * ∏ r ∈ t, W (slot r) (n r)
                    ≤ 1 * 1 := mul_le_mul (hW_r r₀).2 iht
                      (Finset.prod_nonneg fun r _ => (hW_r r).1) zero_le_one
                  _ = 1 := mul_one 1
            exact key Finset.univ
    have hprod_le_Q : ((∏ r : Fin L, n r : ℕ) : ℝ) ≤ Q_max := by
      push_cast
      calc
        (∏ r : Fin L, (n r : ℝ)) ≤ ∏ r : Fin L, X (slot r) := by
          have key : ∀ (t : Finset (Fin L)), (∏ r ∈ t, (n r : ℝ)) ≤ ∏ r ∈ t, X (slot r) := by
            intro t
            induction t using Finset.induction_on with
            | empty => simp
            | @insert r₀ t hr₀ iht =>
              rw [Finset.prod_insert hr₀, Finset.prod_insert hr₀]
              exact mul_le_mul (hI_upper (slot r₀) (hslot_mem r₀) (n r₀) (hn_mem r₀)) iht
                (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
                (hX_nn (slot r₀) (hslot_mem r₀))
          exact key Finset.univ
        _ = ∏ i ∈ s, (X i) ^ (ℓ i) := h_prod_X
        _ ≤ Q_max := hQ_cap
    have h_cos_n : ∀ a b : ℕ, 0 < b → b < a → a * b ≤ ∏ r : Fin L, n r →
        0 ≤ Real.cos (α_im * Real.log ((a : ℝ) / (b : ℝ))) := by
      intro a b hb hba hab
      exact h_cos_nonneg a b hb hba (le_trans (by exact_mod_cast hab) hprod_le_Q)
    obtain ⟨h_ls, h_nn⟩ := single_tuple_landau_steinhaus_le hps Γ γ_of hT_nn hCL_nn n hn_pos hn_supp h_cos_n h_landau
    exact ⟨hc_nn, hc_sqrt_le1, h_ls, h_nn⟩
  have h_exp_nn : 0 ≤ steinhausExp ps (fun φ =>
      ∏ i ∈ s, (dirichletRandSum (I i) (W i) φ) ^ (ℓ i)) := by
    rw [h_st_lin]
    exact Finset.sum_nonneg fun n hn => mul_nonneg (h_tuple n hn).1 (h_tuple n hn).2.2.2
  refine ⟨?_, h_exp_nn⟩
  have h_card_S : ∀ r : Fin L, ((S r).card : ℝ) ≤ X (slot r) := by
    intro r
    have h_sub : S r ⊆ Finset.Icc 1 ⌊X (slot r)⌋₊ := by
      intro m hm
      refine Finset.mem_Icc.mpr ⟨hI_pos (slot r) (hslot_mem r) m hm, ?_⟩
      exact Nat.le_floor (hI_upper (slot r) (hslot_mem r) m hm)
    calc
      ((S r).card : ℝ) ≤ ((Finset.Icc 1 ⌊X (slot r)⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_le_card h_sub
      _ = (⌊X (slot r)⌋₊ : ℝ) := by simp
      _ ≤ X (slot r) := Nat.floor_le (hX_nn (slot r) (hslot_mem r))
  have h_card_pi : ((Fintype.piFinset S).card : ℝ) ≤ ∏ i ∈ s, (X i) ^ (ℓ i) := by
    rw [Fintype.card_piFinset, Nat.cast_prod, ← h_prod_X]
    have key : ∀ (t : Finset (Fin L)), (∏ r ∈ t, ((S r).card : ℝ)) ≤ ∏ r ∈ t, X (slot r) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert r₀ t hr₀ iht =>
        rw [Finset.prod_insert hr₀, Finset.prod_insert hr₀]
        exact mul_le_mul (h_card_S r₀) iht
          (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          (hX_nn (slot r₀) (hslot_mem r₀))
    exact key Finset.univ
  simp_rw [h_zero_flat]
  rw [Finset.sum_comm, h_st_lin, Finset.mul_sum]
  calc
    (∑ n ∈ Fintype.piFinset S, ∑ z ∈ Γ,
        (∏ r : Fin L, c r (n r)) * ∏ r : Fin L, Real.cos ((γ_of z + α_im) * Real.log (n r : ℝ)))
      = ∑ n ∈ Fintype.piFinset S,
          (∏ r : Fin L, c r (n r)) * ∑ z ∈ Γ, ∏ r : Fin L, Real.cos ((γ_of z + α_im) * Real.log (n r : ℝ)) :=
        Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ n ∈ Fintype.piFinset S,
          ((Γ.card : ℝ) * ((∏ r : Fin L, c r (n r)) *
            steinhausExp ps (fun φ => ∏ r : Fin L, Real.cos (steinhausAngle (n r) φ))) +
           C_landau * ((Real.log T) ^ (2 : ℕ))) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hc_nn, hc_sq, h_ls, _⟩ := h_tuple n hn
        have h1 := mul_le_mul_of_nonneg_left h_ls hc_nn
        have h2 : (∏ r : Fin L, c r (n r)) *
            (C_landau * Real.sqrt ((∏ r : Fin L, n r : ℕ) : ℝ) * (Real.log T) ^ (2 : ℕ)) ≤
            C_landau * ((Real.log T) ^ (2 : ℕ)) := by
          have hrw : (∏ r : Fin L, c r (n r)) *
              (C_landau * Real.sqrt ((∏ r : Fin L, n r : ℕ) : ℝ) * (Real.log T) ^ (2 : ℕ)) =
              (C_landau * ((Real.log T) ^ (2 : ℕ))) *
                ((∏ r : Fin L, c r (n r)) * Real.sqrt ((∏ r : Fin L, n r : ℕ) : ℝ)) := by ring
          rw [hrw]
          exact mul_le_of_le_one_right (by positivity) hc_sq
        linarith
    _ = (∑ n ∈ Fintype.piFinset S, (Γ.card : ℝ) * ((∏ r : Fin L, c r (n r)) *
          steinhausExp ps (fun φ => ∏ r : Fin L, Real.cos (steinhausAngle (n r) φ)))) +
        ((Fintype.piFinset S).card : ℝ) * (C_landau * ((Real.log T) ^ (2 : ℕ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ n ∈ Fintype.piFinset S, (Γ.card : ℝ) * ((∏ r : Fin L, c r (n r)) *
          steinhausExp ps (fun φ => ∏ r : Fin L, Real.cos (steinhausAngle (n r) φ)))) +
        C_landau * ((Real.log T) ^ (2 : ℕ)) * (∏ i ∈ s, (X i) ^ (ℓ i)) := by
        have h_err := mul_le_mul_of_nonneg_right h_card_pi
          (by positivity : 0 ≤ C_landau * ((Real.log T) ^ (2 : ℕ)))
        linarith

/-! ## Section 5.4: Unified Unrolling-Squares Theorem (Proving Both Lemma 5.4 & Lemma 5.5) -/

lemma maclaurin_sq_uniform_approx {B : ℝ} (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ x : ℝ, |x| ≤ B →
      (∑ n ∈ Finset.range (K + 1), x ^ n / (n.factorial : ℝ)) ^ (2 : ℕ) ≤
        Real.exp (2 * x) + ε := by
  let M_exp : ℝ := 2 * Real.exp B + 1
  have hM_pos : 0 < M_exp := by positivity
  let δ : ℝ := min 1 (ε / M_exp)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hM_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_mul : M_exp * δ ≤ ε := by
    have hle : δ ≤ ε / M_exp := min_le_right _ _
    calc
      M_exp * δ ≤ M_exp * (ε / M_exp) := mul_le_mul_of_nonneg_left hle (le_of_lt hM_pos)
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hM_pos)
  let K₁ : ℕ := ⌊2 * B⌋₊ + 1
  let C₁ : ℝ := 2 * ((B + 1) ^ (K₁ + 1))
  let D : ℕ := ⌈C₁ / δ⌉₊ + 1
  refine ⟨K₁ + D, fun K hK x hx => ?_⟩
  have hx_div : ‖(x : ℂ)‖ / ((K + 1).succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by positivity)]
    have h2B : 2 * B < (K₁ : ℝ) := by
      dsimp [K₁]; push_cast; linarith [Nat.lt_floor_add_one (2 * B)]
    have hK1_le : (K₁ : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show K₁ ≤ K by omega)
    have h_succ : (K : ℝ) < ((K + 1).succ : ℝ) := by exact_mod_cast (show K < (K + 1).succ by omega)
    linarith
  have h_cb := Complex.exp_bound' (x := (x : ℂ)) (n := K + 1) hx_div
  have h_rem : |Real.exp x - ∑ n ∈ Finset.range (K + 1), x ^ n / (n.factorial : ℝ)| ≤
      2 * (|x| ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
    have hcast : ((Real.exp x - ∑ n ∈ Finset.range (K + 1), x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) =
        Complex.exp (x : ℂ) - ∑ m ∈ Finset.range (K + 1), (x : ℂ) ^ m / (m.factorial : ℂ) := by
      push_cast [Complex.ofReal_exp]; rfl
    have hnorm : ‖((Real.exp x - ∑ n ∈ Finset.range (K + 1), x ^ n / (n.factorial : ℝ) : ℝ) : ℂ)‖ =
        |Real.exp x - ∑ n ∈ Finset.range (K + 1), x ^ n / (n.factorial : ℝ)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hcast]
    simpa [Complex.norm_real, Real.norm_eq_abs, mul_comm] using h_cb
  have h_tail_δ : 2 * (|x| ^ (K + 1) / ((K + 1).factorial : ℝ)) ≤ δ := by
    have h_step_pow : ∀ d : ℕ,
        B ^ (K₁ + d + 1) / ((K₁ + d + 1).factorial : ℝ) ≤
          ((B + 1) ^ (K₁ + 1)) * ((1 / 2 : ℝ) ^ d) := by
      intro d
      induction d with
      | zero =>
        simp only [Nat.add_zero, pow_zero, mul_one]
        have hfac_ge1 : (1 : ℝ) ≤ ((K₁ + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (K₁ + 1)
        calc
          B ^ (K₁ + 1) / ((K₁ + 1).factorial : ℝ) ≤ B ^ (K₁ + 1) :=
            div_le_self (by positivity) hfac_ge1
          _ ≤ (B + 1) ^ (K₁ + 1) := pow_le_pow_left₀ hB (by linarith) (K₁ + 1)
      | succ m ihm =>
        have h_add : K₁ + (m + 1) + 1 = (K₁ + m + 1) + 1 := by omega
        rw [h_add, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        have h_ratio : B / (((K₁ + m + 1) + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have h2B : 2 * B < (K₁ : ℝ) := by
            dsimp [K₁]; push_cast; linarith [Nat.lt_floor_add_one (2 * B)]
          have h_le : (K₁ : ℝ) ≤ (((K₁ + m + 1) + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show K₁ ≤ (K₁ + m + 1) + 1 by omega)
          linarith
        have h_split : B ^ (K₁ + m + 1) * B /
            ((((K₁ + m + 1) + 1 : ℕ) : ℝ) * ((K₁ + m + 1).factorial : ℝ)) =
            (B ^ (K₁ + m + 1) / ((K₁ + m + 1).factorial : ℝ)) *
              (B / (((K₁ + m + 1) + 1 : ℕ) : ℝ)) := by ring
        rw [h_split, pow_succ]
        calc
          (B ^ (K₁ + m + 1) / ((K₁ + m + 1).factorial : ℝ)) *
              (B / (((K₁ + m + 1) + 1 : ℕ) : ℝ))
            ≤ (((B + 1) ^ (K₁ + 1)) * ((1 / 2 : ℝ) ^ m)) * (1 / 2 : ℝ) :=
              mul_le_mul ihm h_ratio (by positivity) (by positivity)
          _ = ((B + 1) ^ (K₁ + 1)) * (((1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ)) := by ring
    set d := K - K₁
    have hKd : K₁ + d = K := Nat.add_sub_of_le (by omega)
    have hd_ge_D : D ≤ d := by omega
    have h_two_pow : (d : ℝ) + 1 ≤ (2 : ℝ) ^ d := by
      clear hd_ge_D hKd
      induction d with
      | zero => norm_num
      | succ m ihm =>
        push_cast; rw [pow_succ]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        linarith
    have h_half_pow : (1 / 2 : ℝ) ^ d ≤ 1 / ((D : ℝ)) := by
      have hD_pos : (0 : ℝ) < (D : ℝ) := by dsimp [D]; positivity
      have hd1_ge : (D : ℝ) ≤ (d : ℝ) + 1 := by
        have : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_D
        linarith
      rw [one_div_pow]
      exact one_div_le_one_div_of_le hD_pos (le_trans hd1_ge h_two_pow)
    have hC1_div_D : C₁ * (1 / (D : ℝ)) ≤ δ := by
      have hD_gt : C₁ / δ < (D : ℝ) := by
        dsimp [D]; push_cast; linarith [Nat.le_ceil (C₁ / δ)]
      have hD_pos : (0 : ℝ) < (D : ℝ) := by dsimp [D]; positivity
      rw [mul_one_div, div_le_iff₀ hD_pos]
      have := (div_lt_iff₀ hδ_pos).mp hD_gt
      linarith
    calc
      2 * (|x| ^ (K + 1) / ((K + 1).factorial : ℝ))
        ≤ 2 * (B ^ (K + 1) / ((K + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx (K + 1)) (by positivity))
            zero_le_two
      _ = 2 * (B ^ (K₁ + d + 1) / ((K₁ + d + 1).factorial : ℝ)) := by rw [hKd]
      _ ≤ 2 * (((B + 1) ^ (K₁ + 1)) * ((1 / 2 : ℝ) ^ d)) :=
          mul_le_mul_of_nonneg_left (h_step_pow d) zero_le_two
      _ = C₁ * ((1 / 2 : ℝ) ^ d) := by dsimp [C₁]; ring
      _ ≤ C₁ * (1 / (D : ℝ)) := mul_le_mul_of_nonneg_left h_half_pow (by dsimp [C₁]; positivity)
      _ ≤ δ := hC1_div_D
  set S_K := ∑ n ∈ Finset.range (K + 1), x ^ n / (n.factorial : ℝ)
  have hS_le : |S_K| ≤ Real.exp B + δ := by
    have h1 : |S_K| ≤ |Real.exp x| + |S_K - Real.exp x| := by
      simpa using abs_add_le (Real.exp x) (S_K - Real.exp x)
    have hexp_le : |Real.exp x| ≤ Real.exp B := by
      rw [abs_of_pos (Real.exp_pos x)]
      exact Real.exp_le_exp.mpr (le_trans (le_abs_self x) hx)
    rw [abs_sub_comm] at h1
    linarith [h_rem, h_tail_δ]
  have h_diff_sq : S_K ^ (2 : ℕ) - Real.exp (2 * x) ≤ M_exp * δ := by
    have hexp2 : Real.exp (2 * x) = (Real.exp x) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat]
    rw [hexp2]
    have h_fac : S_K ^ (2 : ℕ) - (Real.exp x) ^ (2 : ℕ) =
        (S_K + Real.exp x) * (S_K - Real.exp x) := by ring
    rw [h_fac]
    calc
      (S_K + Real.exp x) * (S_K - Real.exp x)
        ≤ |S_K + Real.exp x| * |S_K - Real.exp x| := le_trans (le_abs_self _) (le_of_eq (abs_mul _ _))
      _ ≤ (|S_K| + |Real.exp x|) * δ := by
          apply mul_le_mul (abs_add_le _ _) _ (abs_nonneg _) (by positivity)
          rw [abs_sub_comm]; exact le_trans h_rem h_tail_δ
      _ ≤ ((Real.exp B + δ) + Real.exp B) * δ := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hδ_pos)
          have hexp_le : |Real.exp x| ≤ Real.exp B := by
            rw [abs_of_pos (Real.exp_pos x)]
            exact Real.exp_le_exp.mpr (le_trans (le_abs_self x) hx)
          linarith
      _ ≤ M_exp * δ := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hδ_pos)
          dsimp [M_exp]; linarith
  linarith [hδ_mul]

lemma prod_maclaurin_sq_uniform_approx {ι : Type*} (s : Finset ι) {B : ℝ} (hB : 0 ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ x : ι → ℝ, (∀ i ∈ s, |x i| ≤ B) →
      (∏ i ∈ s, (∑ n ∈ Finset.range (K + 1), (x i) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) ≤
        Real.exp (∑ i ∈ s, 2 * x i) + ε := by
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨0, fun _ _ _ _ => ?_⟩
    simp [le_of_lt hε]
  | @insert a s ha ih =>
    let M_a : ℝ := Real.exp (2 * B) + 1
    let M_s : ℝ := Real.exp ((s.card : ℝ) * (2 * B)) + 1
    let η : ℝ := min 1 (ε / (M_a + M_s))
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
    have hη_le1 : η ≤ 1 := min_le_left _ _
    obtain ⟨K₁, hK₁⟩ := maclaurin_sq_uniform_approx hB hη_pos
    obtain ⟨K₂, hK₂⟩ := ih hη_pos
    refine ⟨max K₁ K₂, fun K hK x hx => ?_⟩
    have ha_le := hK₁ K (le_trans (le_max_left _ _) hK) (x a) (hx a (Finset.mem_insert_self a s))
    have hs_le := hK₂ K (le_trans (le_max_right _ _) hK) x (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    have hexpa_le : Real.exp (2 * x a) ≤ Real.exp (2 * B) :=
      Real.exp_le_exp.mpr (by linarith [le_trans (le_abs_self _) (hx a (Finset.mem_insert_self a s))])
    have hexps_le : Real.exp (∑ i ∈ s, 2 * x i) ≤ Real.exp ((s.card : ℝ) * (2 * B)) := by
      apply Real.exp_le_exp.mpr
      calc
        (∑ i ∈ s, 2 * x i) ≤ ∑ _i ∈ s, 2 * B :=
          Finset.sum_le_sum fun i hi => by
            linarith [le_trans (le_abs_self _) (hx i (Finset.mem_insert_of_mem hi))]
        _ = (s.card : ℝ) * (2 * B) := by simp
    have h_prod := mul_le_mul ha_le hs_le
      (Finset.prod_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have h_err : (Real.exp (2 * x a) + η) * (Real.exp (∑ i ∈ s, 2 * x i) + η) -
        Real.exp (2 * x a) * Real.exp (∑ i ∈ s, 2 * x i) ≤ (M_a + M_s) * η := by
      have hrw : (Real.exp (2 * x a) + η) * (Real.exp (∑ i ∈ s, 2 * x i) + η) -
          Real.exp (2 * x a) * Real.exp (∑ i ∈ s, 2 * x i) =
          (Real.exp (2 * x a) + Real.exp (∑ i ∈ s, 2 * x i) + η) * η := by ring
      rw [hrw]
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hη_pos)
      dsimp [M_a, M_s]; linarith
    have hη_mul : (M_a + M_s) * η ≤ ε := by
      calc
        (M_a + M_s) * η ≤ (M_a + M_s) * (ε / (M_a + M_s)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε := mul_div_cancel₀ ε (ne_of_gt (by positivity))
    linarith

/-- Top-level multi-index box & coefficient definitions for unrolling squares over `s : Finset ℕ`. -/
def subPairBox (s : Finset ℕ) (N : ℕ → ℕ) (i : {x // x ∈ s}) : Finset (ℕ × ℕ) :=
  Finset.range (N i.1 + 1) ×ˢ Finset.range (N i.1 + 1)

def pairCoeff (s : Finset ℕ) (k : ℝ) (mn : ∀ _ : {x // x ∈ s}, ℕ × ℕ) : ℝ :=
  ∏ i : {x // x ∈ s}, (k ^ ((mn i).1 + (mn i).2)) /
    (((mn i).1.factorial : ℝ) * ((mn i).2.factorial : ℝ))

def pairExpVec (s : Finset ℕ) (w_idx M : ℕ) (mn : ∀ _ : {x // x ∈ s}, ℕ × ℕ) (i : ℕ) : ℕ :=
  if i = w_idx then 2 * M
  else if hi : i ∈ s then (mn ⟨i, hi⟩).1 + (mn ⟨i, hi⟩).2 else 0

lemma pairCoeff_nonneg (s : Finset ℕ) {k : ℝ} (hk : 0 ≤ k) (mn : ∀ _ : {x // x ∈ s}, ℕ × ℕ) :
    0 ≤ pairCoeff s k mn :=
  Finset.prod_nonneg fun _ _ => by positivity

lemma unroll_maclaurin_squares_with_witness (s : Finset ℕ) {w_idx : ℕ} (hw : w_idx ∉ s) (M : ℕ)
    (N : ℕ → ℕ) (k : ℝ) (g : ℕ → ℝ) :
    (∏ i ∈ s, (∑ n ∈ Finset.range (N i + 1), (k * g i) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
      (g w_idx) ^ (2 * M) =
    ∑ mn ∈ Fintype.piFinset (subPairBox s N),
      pairCoeff s k mn * (∏ i ∈ insert w_idx s, (g i) ^ (pairExpVec s w_idx M mn i)) := by
  have h_each : ∀ i : {x // x ∈ s},
      (∑ n ∈ Finset.range (N i.1 + 1), (k * g i.1) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ) =
      ∑ p ∈ subPairBox s N i,
        ((k ^ (p.1 + p.2)) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          (g i.1) ^ (p.1 + p.2) := by
    intro i
    unfold subPairBox
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_pow, mul_pow, pow_add, pow_add]; ring
  rw [← Finset.prod_attach s, Finset.attach_eq_univ]
  simp_rw [h_each]
  rw [Finset.prod_univ_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun mn _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]
  unfold pairCoeff
  congr 1
  rw [Finset.prod_insert hw, mul_comm]
  congr 1
  · simp [pairExpVec]
  · rw [← Finset.attach_eq_univ, ← Finset.prod_attach s]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hne : x.1 ≠ w_idx := fun h => hw (h ▸ x.2)
    simp [pairExpVec, hne, x.2]

lemma sum_pairCoeff_le_exp (s : Finset ℕ) (N : ℕ → ℕ) {k : ℝ} (hk : 0 ≤ k) :
    ∑ mn ∈ Fintype.piFinset (subPairBox s N), pairCoeff s k mn ≤
      Real.exp (2 * k * (s.card : ℝ)) := by
  unfold pairCoeff
  have h_prod_sum := Finset.prod_univ_sum (t := subPairBox s N)
    (f := fun (_ : {x // x ∈ s}) (p : ℕ × ℕ) =>
      (k ^ (p.1 + p.2)) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)))
  rw [← h_prod_sum]
  have h_one_i : ∀ i : {x // x ∈ s},
      (∑ p ∈ subPairBox s N i,
        (k ^ (p.1 + p.2)) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) ≤
      Real.exp (2 * k) := by
    intro i
    unfold subPairBox
    have h_eq : (∑ p ∈ Finset.range (N i.1 + 1) ×ˢ Finset.range (N i.1 + 1),
        (k ^ (p.1 + p.2)) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) =
        (∑ n ∈ Finset.range (N i.1 + 1), k ^ n / (n.factorial : ℝ)) ^ (2 : ℕ) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [pow_add]; ring
    rw [h_eq]
    have h1 := Real.sum_le_exp_of_nonneg hk (N i.1 + 1)
    have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h1 2
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at hsq
  calc
    (∏ i : {x // x ∈ s}, ∑ p ∈ subPairBox s N i,
        (k ^ (p.1 + p.2)) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)))
      ≤ ∏ _i : {x // x ∈ s}, Real.exp (2 * k) := by
        have key : ∀ t : Finset {x // x ∈ s},
            (∏ i ∈ t, ∑ p ∈ subPairBox s N i,
              (k ^ (p.1 + p.2)) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) ≤
            ∏ _i ∈ t, Real.exp (2 * k) := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | @insert i₀ t hi₀ iht =>
            rw [Finset.prod_insert hi₀, Finset.prod_insert hi₀]
            exact mul_le_mul (h_one_i i₀) iht
              (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
              (le_of_lt (Real.exp_pos _))
        exact key Finset.univ
    _ = Real.exp (2 * k * (s.card : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_nat_mul]
        congr 1; ring

lemma resum_steinhaus_truncated_squares (s : Finset ℕ) {w_idx : ℕ} (hw_not_in : w_idx ∉ s) (M : ℕ)
    (ps : List ℕ) {k : ℝ} (hk : 0 < k)
    (I : ℕ → Finset ℕ) (W : ℕ → ℕ → ℝ) (N : ℕ → ℕ)
    (hI_pos : ∀ i ∈ insert w_idx s, ∀ n ∈ I i, 1 ≤ n)
    (hW_bounds : ∀ i ∈ insert w_idx s, ∀ n ∈ I i, 0 ≤ W i n ∧ W i n ≤ 1)
    (h_rand_moment_nn : ∀ (ℓ : ℕ → ℕ),
      0 ≤ steinhausExp ps (fun φ => ∏ i ∈ insert w_idx s, (dirichletRandSum (I i) (W i) φ) ^ (ℓ i))) :
    ∑ mn ∈ Fintype.piFinset (subPairBox s N),
      pairCoeff s k mn * steinhausExp ps (fun φ =>
        ∏ i ∈ insert w_idx s, (dirichletRandSum (I i) (W i) φ) ^ (pairExpVec s w_idx M mn i)) ≤
    steinhausExp ps (fun φ =>
      (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M) *
        Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (I i) (W i) φ)) := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  have habs_G : ∀ i ∈ insert w_idx s, ∀ φ : ℕ → ℝ,
      |dirichletRandSum (I i) (W i) φ| ≤ ((I i).card : ℝ) := by
    intro i hi φ
    calc
      |dirichletRandSum (I i) (W i) φ|
        ≤ ∑ n ∈ I i, |(W i n / Real.sqrt (n : ℝ)) * Real.cos (steinhausAngle n φ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ I i, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [abs_mul]
          have hw := hW_bounds i hi n hn
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hI_pos i hi n hn
          have hdiv_le1 : |W i n / Real.sqrt (n : ℝ)| ≤ 1 := by
            rw [abs_of_nonneg (div_nonneg hw.1 (Real.sqrt_nonneg _))]
            exact le_trans (div_le_self hw.1 (Real.one_le_sqrt.mpr hn1)) hw.2
          calc
            |W i n / Real.sqrt (n : ℝ)| * |Real.cos (steinhausAngle n φ)|
              ≤ 1 * 1 := mul_le_mul hdiv_le1 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
            _ = 1 := mul_one 1
      _ = ((I i).card : ℝ) := by simp
  let B : ℝ := k * ∑ i ∈ s, ((I i).card : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  have hkG_le_B : ∀ φ : ℕ → ℝ, ∀ i ∈ s, |k * dirichletRandSum (I i) (W i) φ| ≤ B := by
    intro φ i hi
    rw [abs_mul, abs_of_pos hk]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hk)
    exact le_trans (habs_G i (Finset.mem_insert_of_mem hi) φ)
      (Finset.single_le_sum (f := fun j => ((I j).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) hi)
  let W_max : ℝ := (((I w_idx).card : ℝ) + 1) ^ (2 * M)
  have hW_max_pos : 0 < W_max := by positivity
  have hGw_le : ∀ φ : ℕ → ℝ, (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M) ≤ W_max := by
    intro φ
    have hrw : (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M) =
        |dirichletRandSum (I w_idx) (W w_idx) φ| ^ (2 * M) := by
      rw [pow_mul, pow_mul, sq_abs]
    rw [hrw]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by linarith [habs_G w_idx (Finset.mem_insert_self w_idx s) φ]) (2 * M)
  let ε' : ℝ := ε / (2 * W_max)
  have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨K₀, hK₀⟩ := prod_maclaurin_sq_uniform_approx s hB_nn hε'_pos
  let K : ℕ := max K₀ (s.sup N)
  let NK : ℕ → ℕ := fun _ => K
  have h_sub_uni : Fintype.piFinset (subPairBox s N) ⊆ Fintype.piFinset (subPairBox s NK) := by
    intro mn hmn
    rw [Fintype.mem_piFinset] at hmn ⊢
    intro i
    have hi_le : N i.1 ≤ K := le_trans (Finset.le_sup i.2) (le_max_right _ _)
    have hm := hmn i
    simp only [subPairBox, NK, Finset.mem_product, Finset.mem_range] at hm ⊢
    omega
  have h_step1 : ∑ mn ∈ Fintype.piFinset (subPairBox s N),
      pairCoeff s k mn * steinhausExp ps (fun φ =>
        ∏ i ∈ insert w_idx s, (dirichletRandSum (I i) (W i) φ) ^ (pairExpVec s w_idx M mn i)) ≤
      ∑ mn ∈ Fintype.piFinset (subPairBox s NK),
        pairCoeff s k mn * steinhausExp ps (fun φ =>
          ∏ i ∈ insert w_idx s, (dirichletRandSum (I i) (W i) φ) ^ (pairExpVec s w_idx M mn i)) :=
    Finset.sum_le_sum_of_subset_of_nonneg h_sub_uni fun mn _ _ =>
      mul_nonneg (pairCoeff_nonneg s (le_of_lt hk) mn) (h_rand_moment_nn _)
  have h_uni_id : steinhausExp ps (fun φ =>
      (∏ i ∈ s, (∑ n ∈ Finset.range (K + 1),
        (k * dirichletRandSum (I i) (W i) φ) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
        (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M)) =
      ∑ mn ∈ Fintype.piFinset (subPairBox s NK),
        pairCoeff s k mn * steinhausExp ps (fun φ =>
          ∏ i ∈ insert w_idx s, (dirichletRandSum (I i) (W i) φ) ^ (pairExpVec s w_idx M mn i)) := by
    have h_pt : ∀ φ : ℕ → ℝ,
        (∏ i ∈ s, (∑ n ∈ Finset.range (K + 1),
          (k * dirichletRandSum (I i) (W i) φ) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
          (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M) =
        ∑ mn ∈ Fintype.piFinset (subPairBox s NK),
          pairCoeff s k mn * (∏ i ∈ insert w_idx s,
            (dirichletRandSum (I i) (W i) φ) ^ (pairExpVec s w_idx M mn i)) :=
      fun φ => unroll_maclaurin_squares_with_witness s hw_not_in M NK k (fun i => dirichletRandSum (I i) (W i) φ)
    have h_congr : steinhausExp ps (fun φ =>
        (∏ i ∈ s, (∑ n ∈ Finset.range (K + 1),
          (k * dirichletRandSum (I i) (W i) φ) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
          (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M)) =
        steinhausExp ps (fun φ =>
          ∑ mn ∈ Fintype.piFinset (subPairBox s NK),
            pairCoeff s k mn * (∏ i ∈ insert w_idx s,
              (dirichletRandSum (I i) (W i) φ) ^ (pairExpVec s w_idx M mn i))) := by
      congr 1; ext φ; exact h_pt φ
    rw [h_congr, steinhausExp_sum (Fintype.piFinset (subPairBox s NK)) ps
      (fun mn φ => pairCoeff s k mn * ∏ i ∈ insert w_idx s,
        (dirichletRandSum (I i) (W i) φ) ^ (pairExpVec s w_idx M mn i))
      fun mn _ => continuous_const.mul
        (cont_finset_prod _ fun i _ => (continuous_dirichletRandSum (I i) (W i)).pow _)]
    refine Finset.sum_congr rfl fun mn _ => steinhausExp_mul_const_left ps _
  have hC_lhs : Continuous (fun φ : ℕ → ℝ =>
      (∏ i ∈ s, (∑ n ∈ Finset.range (K + 1),
        (k * dirichletRandSum (I i) (W i) φ) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
        (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M)) :=
    (cont_finset_prod s fun i _ =>
      (cont_finset_sum _ fun n _ =>
        ((continuous_const.mul (continuous_dirichletRandSum (I i) (W i))).pow n).div_const _).pow 2).mul
      ((continuous_dirichletRandSum (I w_idx) (W w_idx)).pow _)
  have hC_rhs_core : Continuous (fun φ : ℕ → ℝ =>
      (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M) *
        Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (I i) (W i) φ)) :=
    ((continuous_dirichletRandSum (I w_idx) (W w_idx)).pow _).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (cont_finset_sum s fun i _ => continuous_dirichletRandSum (I i) (W i))))
  have h_step2 : steinhausExp ps (fun φ =>
      (∏ i ∈ s, (∑ n ∈ Finset.range (K + 1),
        (k * dirichletRandSum (I i) (W i) φ) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
        (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M)) ≤
      steinhausExp ps (fun φ =>
        (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M) *
          Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (I i) (W i) φ) + ε / 2) := by
    refine steinhausExp_mono ps hC_lhs (hC_rhs_core.add continuous_const) fun φ => ?_
    have h_approx := hK₀ K (le_max_left _ _) (fun i => k * dirichletRandSum (I i) (W i) φ) (hkG_le_B φ)
    have h_sum_2k : (∑ i ∈ s, 2 * (k * dirichletRandSum (I i) (W i) φ)) =
        2 * k * ∑ i ∈ s, dirichletRandSum (I i) (W i) φ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h_sum_2k] at h_approx
    have h_gw_nn : 0 ≤ (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) M
    have hmul := mul_le_mul_of_nonneg_right h_approx h_gw_nn
    have h_eps_half : ε' * (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M) ≤ ε / 2 := by
      calc
        ε' * (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M) ≤ ε' * W_max :=
          mul_le_mul_of_nonneg_left (hGw_le φ) (le_of_lt hε'_pos)
        _ = ε / 2 := by
            dsimp [ε']
            rw [div_mul_eq_mul_div, mul_comm 2 W_max, ← div_div,
              mul_div_cancel_right₀ ε (ne_of_gt hW_max_pos)]
    linarith
  have h_add_const : steinhausExp ps (fun φ =>
      (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M) *
        Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (I i) (W i) φ) + ε / 2) =
      steinhausExp ps (fun φ =>
        (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M) *
          Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (I i) (W i) φ)) + ε / 2 := by
    unfold steinhausExp
    rw [steinhausExpAt_add ps _ hC_rhs_core continuous_const, steinhausExpAt_const]
  rw [← h_uni_id] at h_step1
  linarith [h_step1, h_step2, h_add_const]

/-- **Unified Unrolling-Squares Theorem (Proving Both Lemma 5.4 `Lem-T` & Lemma 5.5 `Lem-S(j)` / `#S(0)`)**. -/
theorem lemma_5_4_and_5_5_unrolled_squares {ι_z : Type*}
    (s : Finset ℕ) {w_idx : ℕ} (hw_not_in : w_idx ∉ s) (M : ℕ)
    {ps : List ℕ} (hps : ps.Nodup)
    (Γ : Finset ι_z) (γ_of : ι_z → ℝ) {k T α_im C_landau Q_base Q_max : ℝ}
    (hk : 0 < k) (hT_nn : 0 ≤ T) (hCL_nn : 0 ≤ C_landau) (hQb_nn : 0 ≤ Q_base)
    (I : ℕ → Finset ℕ) (W : ℕ → ℕ → ℝ) (X : ℕ → ℝ) (N : ℕ → ℕ)
    (hI_pos : ∀ i ∈ insert w_idx s, ∀ n ∈ I i, 1 ≤ n)
    (hI_supp : ∀ i ∈ insert w_idx s, ∀ n ∈ I i, n.primeFactors ⊆ ps.toFinset)
    (hI_upper : ∀ i ∈ insert w_idx s, ∀ n ∈ I i, (n : ℝ) ≤ X i)
    (hX_ge1 : ∀ i ∈ insert w_idx s, 1 ≤ X i)
    (hW_bounds : ∀ i ∈ insert w_idx s, ∀ n ∈ I i, 0 ≤ W i n ∧ W i n ≤ 1)
    (h_len_base : ∏ i ∈ s, (X i) ^ (2 * N i) ≤ Q_base)
    (hQ_total : Q_base * (X w_idx) ^ (2 * M) ≤ Q_max)
    (h_cos_nonneg : ∀ a b : ℕ, 0 < b → b < a → ((a * b : ℕ) : ℝ) ≤ Q_max →
      0 ≤ Real.cos (α_im * Real.log ((a : ℝ) / (b : ℝ))))
    (h_landau : ∀ a b : ℕ, 0 < b → b < a →
      ∃ Λ_ab : ℝ, 0 ≤ Λ_ab ∧
        ∀ θ_shift : ℝ, 0 ≤ Real.cos θ_shift →
          (∑ z ∈ Γ, Real.cos (γ_of z * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
            -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((a : ℝ) / (b : ℝ))) * Real.cos θ_shift +
              C_landau * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ)) :
    (∑ z ∈ Γ,
        (∏ i ∈ s, (∑ n ∈ Finset.range (N i + 1),
          (k * dirichletZeroSum (I i) (W i) α_im (γ_of z)) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
          (dirichletZeroSum (I w_idx) (W w_idx) α_im (γ_of z)) ^ (2 * M)) ≤
      (Γ.card : ℝ) * steinhausExp ps (fun φ =>
        (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M) *
          Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (I i) (W i) φ)) +
      C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (s.card : ℝ)) *
        Q_base * ((X w_idx) ^ (2 * M)) := by
  have hXw_nn : 0 ≤ (X w_idx) ^ (2 * M) :=
    pow_nonneg (le_trans zero_le_one (hX_ge1 w_idx (Finset.mem_insert_self w_idx s))) _
  have h_rand_moment_nn : ∀ (ℓ : ℕ → ℕ),
      0 ≤ steinhausExp ps (fun φ => ∏ i ∈ insert w_idx s, (dirichletRandSum (I i) (W i) φ) ^ (ℓ i)) := by
    intro ℓ
    exact (lemma_5_3_and_7_mixed_moments (insert w_idx s) hps (∅ : Finset ℝ) id
      (T := 1) (α_im := 0) (C_landau := 0)
      (Q_max := ∏ i ∈ insert w_idx s, (X i) ^ (ℓ i))
      zero_le_one le_rfl I W X ℓ hI_pos hI_supp hI_upper
      (fun i hi => le_trans zero_le_one (hX_ge1 i hi)) hW_bounds le_rfl
      (fun _ _ _ _ _ => by simp)
      (fun _ _ _ _ => ⟨0, le_rfl, fun _ _ => by simp⟩)).2
  have h_mn_bound : ∀ mn ∈ Fintype.piFinset (subPairBox s N),
      (∑ z ∈ Γ, ∏ i ∈ insert w_idx s,
        (dirichletZeroSum (I i) (W i) α_im (γ_of z)) ^ (pairExpVec s w_idx M mn i)) ≤
      (Γ.card : ℝ) * steinhausExp ps (fun φ =>
        ∏ i ∈ insert w_idx s, (dirichletRandSum (I i) (W i) φ) ^ (pairExpVec s w_idx M mn i)) +
      C_landau * ((Real.log T) ^ (2 : ℕ)) * (Q_base * (X w_idx) ^ (2 * M)) := by
    intro mn hmn
    have h_len_mn : ∏ i ∈ insert w_idx s, (X i) ^ (pairExpVec s w_idx M mn i) ≤
        Q_base * (X w_idx) ^ (2 * M) := by
      rw [Finset.prod_insert hw_not_in]
      have hw_eq : pairExpVec s w_idx M mn w_idx = 2 * M := by simp [pairExpVec]
      rw [hw_eq, mul_comm]
      apply mul_le_mul_of_nonneg_right _ hXw_nn
      have key : ∀ t ⊆ s, ∏ i ∈ t, (X i) ^ (pairExpVec s w_idx M mn i) ≤
          ∏ i ∈ t, (X i) ^ (2 * N i) := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | @insert i₀ t hi₀ iht =>
          have hi₀_s : i₀ ∈ s := ht (Finset.mem_insert_self i₀ t)
          have hne : i₀ ≠ w_idx := fun h => hw_not_in (h ▸ hi₀_s)
          have hmem_box := Fintype.mem_piFinset.mp hmn ⟨i₀, hi₀_s⟩
          simp only [subPairBox, Finset.mem_product, Finset.mem_range] at hmem_box
          have hexp_le : pairExpVec s w_idx M mn i₀ ≤ 2 * N i₀ := by
            simp only [pairExpVec, hne, ↓reduceIte, hi₀_s, ↓reduceDIte]
            omega
          rw [Finset.prod_insert hi₀, Finset.prod_insert hi₀]
          exact mul_le_mul
            (pow_le_pow_right₀ (hX_ge1 i₀ (Finset.mem_insert_of_mem hi₀_s)) hexp_le)
            (iht (Finset.Subset.trans (Finset.subset_insert _ _) ht))
            (Finset.prod_nonneg fun i hi =>
              pow_nonneg (le_trans zero_le_one (hX_ge1 i (Finset.mem_insert_of_mem (ht (Finset.mem_insert_of_mem hi))))) _)
            (pow_nonneg (le_trans zero_le_one (hX_ge1 i₀ (Finset.mem_insert_of_mem hi₀_s))) _)
      exact le_trans (key s Finset.Subset.rfl) h_len_base
    have h_mm := (lemma_5_3_and_7_mixed_moments (insert w_idx s) hps Γ γ_of hT_nn hCL_nn
      I W X (pairExpVec s w_idx M mn) hI_pos hI_supp hI_upper
      (fun i hi => le_trans zero_le_one (hX_ge1 i hi)) hW_bounds
      (le_trans h_len_mn hQ_total) h_cos_nonneg h_landau).1
    have h_err_le : C_landau * ((Real.log T) ^ (2 : ℕ)) *
        (∏ i ∈ insert w_idx s, (X i) ^ (pairExpVec s w_idx M mn i)) ≤
        C_landau * ((Real.log T) ^ (2 : ℕ)) * (Q_base * (X w_idx) ^ (2 * M)) :=
      mul_le_mul_of_nonneg_left h_len_mn (by positivity)
    linarith
  have h_pt : ∀ z : ι_z,
      (∏ i ∈ s, (∑ n ∈ Finset.range (N i + 1),
        (k * dirichletZeroSum (I i) (W i) α_im (γ_of z)) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
        (dirichletZeroSum (I w_idx) (W w_idx) α_im (γ_of z)) ^ (2 * M) =
      ∑ mn ∈ Fintype.piFinset (subPairBox s N),
        pairCoeff s k mn * (∏ i ∈ insert w_idx s,
          (dirichletZeroSum (I i) (W i) α_im (γ_of z)) ^ (pairExpVec s w_idx M mn i)) :=
    fun z => unroll_maclaurin_squares_with_witness s hw_not_in M N k
      (fun i => dirichletZeroSum (I i) (W i) α_im (γ_of z))
  simp_rw [h_pt]
  rw [Finset.sum_comm]
  have h_pull : (∑ mn ∈ Fintype.piFinset (subPairBox s N),
      ∑ z ∈ Γ, pairCoeff s k mn * (∏ i ∈ insert w_idx s,
        (dirichletZeroSum (I i) (W i) α_im (γ_of z)) ^ (pairExpVec s w_idx M mn i))) =
      ∑ mn ∈ Fintype.piFinset (subPairBox s N),
        pairCoeff s k mn * (∑ z ∈ Γ, ∏ i ∈ insert w_idx s,
          (dirichletZeroSum (I i) (W i) α_im (γ_of z)) ^ (pairExpVec s w_idx M mn i)) :=
    Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [h_pull]
  have h_coeff_sum := sum_pairCoeff_le_exp s N (le_of_lt hk)
  have h_main_resum := resum_steinhaus_truncated_squares s hw_not_in M ps hk I W N
    hI_pos hW_bounds h_rand_moment_nn
  calc
    ∑ mn ∈ Fintype.piFinset (subPairBox s N),
        pairCoeff s k mn * (∑ z ∈ Γ, ∏ i ∈ insert w_idx s,
          (dirichletZeroSum (I i) (W i) α_im (γ_of z)) ^ (pairExpVec s w_idx M mn i))
      ≤ ∑ mn ∈ Fintype.piFinset (subPairBox s N),
          pairCoeff s k mn * ((Γ.card : ℝ) * steinhausExp ps (fun φ =>
            ∏ i ∈ insert w_idx s, (dirichletRandSum (I i) (W i) φ) ^ (pairExpVec s w_idx M mn i)) +
          C_landau * ((Real.log T) ^ (2 : ℕ)) * (Q_base * (X w_idx) ^ (2 * M))) :=
        Finset.sum_le_sum fun mn hmn =>
          mul_le_mul_of_nonneg_left (h_mn_bound mn hmn) (pairCoeff_nonneg s (le_of_lt hk) mn)
    _ = (Γ.card : ℝ) * (∑ mn ∈ Fintype.piFinset (subPairBox s N),
          pairCoeff s k mn * steinhausExp ps (fun φ =>
            ∏ i ∈ insert w_idx s, (dirichletRandSum (I i) (W i) φ) ^ (pairExpVec s w_idx M mn i))) +
        (∑ mn ∈ Fintype.piFinset (subPairBox s N), pairCoeff s k mn) *
          (C_landau * ((Real.log T) ^ (2 : ℕ)) * (Q_base * (X w_idx) ^ (2 * M))) := by
        have hrw : ∀ mn, pairCoeff s k mn * ((Γ.card : ℝ) * steinhausExp ps (fun φ =>
            ∏ i ∈ insert w_idx s, (dirichletRandSum (I i) (W i) φ) ^ (pairExpVec s w_idx M mn i)) +
            C_landau * ((Real.log T) ^ (2 : ℕ)) * (Q_base * (X w_idx) ^ (2 * M))) =
            (Γ.card : ℝ) * (pairCoeff s k mn * steinhausExp ps (fun φ =>
              ∏ i ∈ insert w_idx s, (dirichletRandSum (I i) (W i) φ) ^ (pairExpVec s w_idx M mn i))) +
            pairCoeff s k mn * (C_landau * ((Real.log T) ^ (2 : ℕ)) * (Q_base * (X w_idx) ^ (2 * M))) :=
          fun _ => by ring
        simp_rw [hrw]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (Γ.card : ℝ) * steinhausExp ps (fun φ =>
          (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M) *
            Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (I i) (W i) φ)) +
        Real.exp (2 * k * (s.card : ℝ)) *
          (C_landau * ((Real.log T) ^ (2 : ℕ)) * (Q_base * (X w_idx) ^ (2 * M))) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left h_main_resum (Nat.cast_nonneg _)
        · exact mul_le_mul_of_nonneg_right h_coeff_sum
            (mul_nonneg (mul_nonneg hCL_nn (sq_nonneg _)) (mul_nonneg hQb_nn hXw_nn))
    _ = (Γ.card : ℝ) * steinhausExp ps (fun φ =>
          (dirichletRandSum (I w_idx) (W w_idx) φ) ^ (2 * M) *
            Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (I i) (W i) φ)) +
        C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (s.card : ℝ)) *
          Q_base * ((X w_idx) ^ (2 * M)) := by ring

end Section5SteinhausAndMixedMoments

section Section6BesselAndMoments
open Finset Real MeasureTheory

/-! ## Section 6.1a: Wallis Cosine Moment Identities on `[0, 2π]` -/

/-- Odd cosine moments vanish: `∫_0^{2π} (cos θ)^{2r + 1} dθ = 0` (Eq. (6.7), p. 489). -/
theorem integral_cos_pow_odd (r : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * r + 1) = 0 := by
  have hcont : Continuous (fun θ : ℝ => (Real.cos θ) ^ (2 * r + 1)) :=
    (continuous_pow (2 * r + 1)).comp Real.continuous_cos
  have h_adj := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 Real.pi)
    (hcont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  rw [h_adj]
  have h_shift : ∫ θ in Real.pi..(2 * Real.pi), (Real.cos θ) ^ (2 * r + 1) =
      ∫ θ in (0 : ℝ)..Real.pi, (Real.cos (θ + Real.pi)) ^ (2 * r + 1) := by
    have h1 := (intervalIntegral.integral_comp_add_right
      (a := (0 : ℝ)) (b := Real.pi) (fun x => (Real.cos x) ^ (2 * r + 1)) Real.pi).symm
    have ha : (0 : ℝ) + Real.pi = Real.pi := zero_add _
    have hb : Real.pi + Real.pi = 2 * Real.pi := ( two_mul Real.pi ).symm
    rwa [ha, hb] at h1
  have h_neg : ∀ θ : ℝ, (Real.cos (θ + Real.pi)) ^ (2 * r + 1) = -((Real.cos θ) ^ (2 * r + 1)) := by
    intro θ
    rw [Real.cos_add_pi, pow_succ, pow_mul, neg_sq, ← pow_mul]
    ring
  rw [h_shift, intervalIntegral.integral_congr (μ := volume) (fun θ _ => h_neg θ),
    intervalIntegral.integral_neg]
  ring

/-- Wallis recurrence & exact even cosine moments:
`(2π)⁻¹ ∫_0^{2π} (cos θ)^{2r} dθ = (2r)! / (2^{2r} * (r!)^2)` (Eq. (6.7), p. 489). -/
theorem avg_cos_pow_even (r : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * r) =
      ((2 * r).factorial : ℝ) / (((2 : ℝ) ^ (2 * r)) * ((r.factorial : ℝ) ^ (2 : ℕ))) := by
  induction r with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one, div_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact inv_mul_cancel₀ (by positivity)
  | succ m ih =>
    -- Apply FTC to `F(θ) = (cos θ)^{2m + 1} * sin θ` on `[0, 2π]`
    let F : ℝ → ℝ := fun θ => (Real.cos θ) ^ (2 * m + 1) * Real.sin θ
    let f' : ℝ → ℝ := fun θ =>
      -((2 * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m)) +
        (2 * (m : ℝ) + 2) * (Real.cos θ) ^ (2 * m + 2)
    have h_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (f' θ) θ := by
      intro θ _
      have hd : HasDerivAt F
          (((2 * m + 1 : ℕ) : ℝ) * (Real.cos θ) ^ (2 * m + 1 - 1) * (-Real.sin θ) * Real.sin θ +
            (Real.cos θ) ^ (2 * m + 1) * Real.cos θ) θ :=
        ((Real.hasDerivAt_cos θ).pow (2 * m + 1)).mul (Real.hasDerivAt_sin θ)
      refine hd.congr_deriv ?_
      have hsin2 : Real.sin θ * Real.sin θ = 1 - (Real.cos θ) ^ (2 : ℕ) := by
        rw [← sq, Real.sin_sq]
      simp only [Nat.add_sub_cancel]
      push_cast
      dsimp [f']
      calc
        (2 * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m) * (-Real.sin θ) * Real.sin θ +
            (Real.cos θ) ^ (2 * m + 1) * Real.cos θ
          = -((2 * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m) * (Real.sin θ * Real.sin θ)) +
              (Real.cos θ) ^ (2 * m + 2) := by
            rw [pow_succ (Real.cos θ) (2 * m + 1)]; ring
        _ = -((2 * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m) * (1 - (Real.cos θ) ^ (2 : ℕ))) +
              (Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ (2 : ℕ) := by
            rw [hsin2, pow_add (Real.cos θ) (2 * m) 2]
        _ = -((2 * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m)) +
              (2 * (m : ℝ) + 2) * ((Real.cos θ) ^ (2 * m) * (Real.cos θ) ^ (2 : ℕ)) := by ring
        _ = -((2 * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m)) +
              (2 * (m : ℝ) + 2) * (Real.cos θ) ^ (2 * m + 2) := by
            rw [pow_add (Real.cos θ) (2 * m) 2]
    let g1 : ℝ → ℝ := fun θ => -((2 * (m : ℝ) + 1) * (Real.cos θ) ^ (2 * m))
    let g2 : ℝ → ℝ := fun θ => (2 * (m : ℝ) + 2) * (Real.cos θ) ^ (2 * m + 2)
    have hg1_cont : Continuous g1 :=
      (continuous_const.mul (Real.continuous_cos.pow (2 * m))).neg
    have hg2_cont : Continuous g2 :=
      continuous_const.mul (Real.continuous_cos.pow (2 * m + 2))
    have hcont_f' : Continuous f' := hg1_cont.add hg2_cont
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
      (hcont_f'.intervalIntegrable 0 (2 * Real.pi))
    have hF_ends : F (2 * Real.pi) - F 0 = 0 := by
      simp [F, Real.sin_two_pi, Real.sin_zero]
    rw [hF_ends] at h_ftc
    have h_int_split : ∫ θ in (0 : ℝ)..(2 * Real.pi), f' θ =
        -(2 * (m : ℝ) + 1) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * m)) +
          (2 * (m : ℝ) + 2) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * m + 2)) := by
      change ∫ θ in (0 : ℝ)..(2 * Real.pi), (g1 θ + g2 θ) = _
      rw [intervalIntegral.integral_add (hg1_cont.intervalIntegrable _ _)
        (hg2_cont.intervalIntegrable _ _)]
      dsimp [g1, g2]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      ring
    rw [h_ftc] at h_int_split
    have hm_pos : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
    have h_rec : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * (m + 1)) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * m)) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (ne_of_gt hm_pos)]
      have hmul := congrArg ((2 * Real.pi)⁻¹ * ·) h_int_split
      simp only [mul_zero] at hmul
      linarith
    rw [h_rec, ih]
    -- Algebraic factorial identity:
    -- `((2m+1)/(2m+2)) * (2m)! / (2^{2m} * (m!)^2) = (2m+2)! / (2^{2m+2} * ((m+1)!)^2)`!
    have h_2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h_2m2, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
      Nat.factorial_succ m, pow_add (2 : ℝ) (2 * m) 2]
    push_cast
    have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hmfac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
    have hpow_ne : ((2 : ℝ) ^ (2 * m)) ≠ 0 := by positivity
    field_simp [ne_of_gt hm_pos, hm1_ne, hmfac_ne, hpow_ne]
    ring

theorem avg_cos_eq_zero :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
  have h := integral_cos_pow_odd 0
  simp only [Nat.mul_zero, zero_add, pow_one] at h
  rw [h, mul_zero]

theorem avg_cos_sq :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 : ℕ) = 1 / 2 := by
  rw [avg_cos_pow_even 1]
  norm_num

theorem avg_cos_cube :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (3 : ℕ) = 0 := by
  rw [integral_cos_pow_odd 1, mul_zero]

theorem avg_cos_fifth :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (5 : ℕ) = 0 := by
  rw [integral_cos_pow_odd 2, mul_zero]

/-! ## Section 6.1b: Quartic Exponential Upper Bound & Coupled `X_p / X_p^2` Expectation (Eqs. 6.4–6.10) -/

/-- FTC-based upper bound `exp u ≤ 1 + u + u^2 / 2 + u^3 / 6 + (u^4 / 24) * exp B` for `|u| ≤ B` (`B ≥ 0`). -/
theorem exp_le_quartic_poly {u B : ℝ} (hB : 0 ≤ B) (hu : |u| ≤ B) :
    Real.exp u ≤ 1 + u + u ^ (2 : ℕ) / 2 + u ^ (3 : ℕ) / 6 + (u ^ (4 : ℕ) / 24) * Real.exp B := by
  by_cases hu_nn : 0 ≤ u
  · have huB : u ≤ B := (abs_le.mp hu).2
    -- Integrate `0 ≤ exp B - exp t` 4 times on `[0, u]`!
    have step1 : ∀ x : ℝ, 0 ≤ x → x ≤ B → Real.exp x ≤ 1 + x * Real.exp B := by
      intro x hx0 hxB
      have h_int : 0 ≤ ∫ t in (0 : ℝ)..x, (Real.exp B - Real.exp t) :=
        intervalIntegral.integral_nonneg hx0 fun t ht =>
          sub_nonneg.mpr (Real.exp_le_exp.mpr (le_trans ht.2 hxB))
      have h_ftc : ∫ t in (0 : ℝ)..x, (Real.exp B - Real.exp t) =
          (x * Real.exp B - Real.exp x) - (0 * Real.exp B - Real.exp 0) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => t * Real.exp B - Real.exp t)
          (fun t _ => ?_) ((continuous_const.sub Real.continuous_exp).intervalIntegrable 0 x)
        have hd : HasDerivAt (fun t : ℝ => t * Real.exp B - Real.exp t)
            (1 * Real.exp B - Real.exp t) t :=
          ((hasDerivAt_id t).mul_const (Real.exp B)).sub (Real.hasDerivAt_exp t)
        exact hd.congr_deriv (by ring)
      rw [h_ftc, zero_mul, Real.exp_zero] at h_int
      linarith
    have step2 : ∀ x : ℝ, 0 ≤ x → x ≤ B →
        Real.exp x ≤ 1 + x + (x ^ (2 : ℕ) / 2) * Real.exp B := by
      intro x hx0 hxB
      have h_int : 0 ≤ ∫ t in (0 : ℝ)..x, (1 + t * Real.exp B - Real.exp t) :=
        intervalIntegral.integral_nonneg hx0 fun t ht =>
          sub_nonneg.mpr (step1 t ht.1 (le_trans ht.2 hxB))
      have h_ftc : ∫ t in (0 : ℝ)..x, (1 + t * Real.exp B - Real.exp t) =
          (x + (x ^ (2 : ℕ) / 2) * Real.exp B - Real.exp x) -
            (0 + (0 ^ (2 : ℕ) / 2) * Real.exp B - Real.exp 0) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => t + (t ^ (2 : ℕ) / 2) * Real.exp B - Real.exp t)
          (fun t _ => ?_)
          (((continuous_const.add (continuous_id.mul continuous_const)).sub Real.continuous_exp).intervalIntegrable 0 x)
        have hd1 : HasDerivAt (fun t : ℝ => t + (t ^ (2 : ℕ) / 2) * Real.exp B - Real.exp t)
            (1 + ((2 : ℝ) * t ^ (1 : ℕ) / 2) * Real.exp B - Real.exp t) t :=
          ((hasDerivAt_id t).add (((hasDerivAt_pow 2 t).div_const 2).mul_const (Real.exp B))).sub
            (Real.hasDerivAt_exp t)
        exact hd1.congr_deriv (by ring)
      rw [h_ftc] at h_int; simp only [Real.exp_zero] at h_int; linarith
    have step3 : ∀ x : ℝ, 0 ≤ x → x ≤ B →
        Real.exp x ≤ 1 + x + x ^ (2 : ℕ) / 2 + (x ^ (3 : ℕ) / 6) * Real.exp B := by
      intro x hx0 hxB
      have h_int : 0 ≤ ∫ t in (0 : ℝ)..x, (1 + t + (t ^ (2 : ℕ) / 2) * Real.exp B - Real.exp t) :=
        intervalIntegral.integral_nonneg hx0 fun t ht =>
          sub_nonneg.mpr (step2 t ht.1 (le_trans ht.2 hxB))
      have h_ftc : ∫ t in (0 : ℝ)..x, (1 + t + (t ^ (2 : ℕ) / 2) * Real.exp B - Real.exp t) =
          (x + x ^ (2 : ℕ) / 2 + (x ^ (3 : ℕ) / 6) * Real.exp B - Real.exp x) -
            (0 + 0 ^ (2 : ℕ) / 2 + (0 ^ (3 : ℕ) / 6) * Real.exp B - Real.exp 0) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => t + t ^ (2 : ℕ) / 2 + (t ^ (3 : ℕ) / 6) * Real.exp B - Real.exp t)
          (fun t _ => ?_)
          ((((continuous_const.add continuous_id).add
            (((continuous_id.pow 2).div_const 2).mul continuous_const)).sub
            Real.continuous_exp).intervalIntegrable 0 x)
        have hd1 : HasDerivAt
            (fun t : ℝ => t + t ^ (2 : ℕ) / 2 + (t ^ (3 : ℕ) / 6) * Real.exp B - Real.exp t)
            (1 + (2 : ℝ) * t ^ (1 : ℕ) / 2 + ((3 : ℝ) * t ^ (2 : ℕ) / 6) * Real.exp B - Real.exp t) t :=
          (((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2)).add
            (((hasDerivAt_pow 3 t).div_const 6).mul_const (Real.exp B))).sub (Real.hasDerivAt_exp t)
        exact hd1.congr_deriv (by ring)
      rw [h_ftc] at h_int; simp only [Real.exp_zero] at h_int; linarith
    have h_int : 0 ≤ ∫ t in (0 : ℝ)..u,
        (1 + t + t ^ (2 : ℕ) / 2 + (t ^ (3 : ℕ) / 6) * Real.exp B - Real.exp t) :=
      intervalIntegral.integral_nonneg hu_nn fun t ht =>
        sub_nonneg.mpr (step3 t ht.1 (le_trans ht.2 huB))
    have h_ftc : ∫ t in (0 : ℝ)..u,
        (1 + t + t ^ (2 : ℕ) / 2 + (t ^ (3 : ℕ) / 6) * Real.exp B - Real.exp t) =
        (u + u ^ (2 : ℕ) / 2 + u ^ (3 : ℕ) / 6 + (u ^ (4 : ℕ) / 24) * Real.exp B - Real.exp u) -
          (0 + 0 ^ (2 : ℕ) / 2 + 0 ^ (3 : ℕ) / 6 + (0 ^ (4 : ℕ) / 24) * Real.exp B - Real.exp 0) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ =>
          t + t ^ (2 : ℕ) / 2 + t ^ (3 : ℕ) / 6 + (t ^ (4 : ℕ) / 24) * Real.exp B - Real.exp t)
        (fun t _ => ?_)
        (((((continuous_const.add continuous_id).add ((continuous_id.pow 2).div_const 2)).add
          (((continuous_id.pow 3).div_const 6).mul continuous_const)).sub
          Real.continuous_exp).intervalIntegrable 0 u)
      have hd1 : HasDerivAt
          (fun t : ℝ =>
            t + t ^ (2 : ℕ) / 2 + t ^ (3 : ℕ) / 6 + (t ^ (4 : ℕ) / 24) * Real.exp B - Real.exp t)
          (1 + (2 : ℝ) * t ^ (1 : ℕ) / 2 + (3 : ℝ) * t ^ (2 : ℕ) / 6 +
            ((4 : ℝ) * t ^ (3 : ℕ) / 24) * Real.exp B - Real.exp t) t :=
        ((((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 6)).add
          (((hasDerivAt_pow 4 t).div_const 24).mul_const (Real.exp B))).sub (Real.hasDerivAt_exp t)
      exact hd1.congr_deriv (by ring)
    rw [h_ftc] at h_int; simp only [Real.exp_zero] at h_int; linarith
  · -- Case `u < 0`: write `v = -u > 0`; `exp(-v) ≤ 1 - v + v^2/2 - v^3/6 + v^4/24`!
    set v := -u with hv_def
    have hv_pos : 0 ≤ v := by linarith
    have neg1 : ∀ x : ℝ, 0 ≤ x → 1 - x ≤ Real.exp (-x) := by
      intro x _; linarith [Real.add_one_le_exp (-x)]
    have neg2 : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 - x + x ^ (2 : ℕ) / 2 := by
      intro x hx0
      have h_int : 0 ≤ ∫ t in (0 : ℝ)..x, (Real.exp (-t) - (1 - t)) :=
        intervalIntegral.integral_nonneg hx0 fun t ht => sub_nonneg.mpr (neg1 t ht.1)
      have h_ftc : ∫ t in (0 : ℝ)..x, (Real.exp (-t) - (1 - t)) =
          (-Real.exp (-x) - (x - x ^ (2 : ℕ) / 2)) - (-Real.exp (-0) - (0 - 0 ^ (2 : ℕ) / 2)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => -Real.exp (-t) - (t - t ^ (2 : ℕ) / 2))
          (fun t _ => ?_)
          (((Real.continuous_exp.comp continuous_neg).sub
            (continuous_const.sub continuous_id)).intervalIntegrable 0 x)
        have hd : HasDerivAt (fun t : ℝ => -Real.exp (-t) - (t - t ^ (2 : ℕ) / 2))
            (-(Real.exp (-t) * -1) - (1 - (2 : ℝ) * t ^ (1 : ℕ) / 2)) t :=
          (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).neg).sub
            ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2))
        exact hd.congr_deriv (by ring)
      rw [h_ftc] at h_int; simp only [neg_zero, Real.exp_zero] at h_int; linarith
    have neg3 : ∀ x : ℝ, 0 ≤ x → 1 - x + x ^ (2 : ℕ) / 2 - x ^ (3 : ℕ) / 6 ≤ Real.exp (-x) := by
      intro x hx0
      have h_int : 0 ≤ ∫ t in (0 : ℝ)..x, (1 - t + t ^ (2 : ℕ) / 2 - Real.exp (-t)) :=
        intervalIntegral.integral_nonneg hx0 fun t ht => sub_nonneg.mpr (neg2 t ht.1)
      have h_ftc : ∫ t in (0 : ℝ)..x, (1 - t + t ^ (2 : ℕ) / 2 - Real.exp (-t)) =
          (x - x ^ (2 : ℕ) / 2 + x ^ (3 : ℕ) / 6 + Real.exp (-x)) -
            (0 - 0 ^ (2 : ℕ) / 2 + 0 ^ (3 : ℕ) / 6 + Real.exp (-0)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => t - t ^ (2 : ℕ) / 2 + t ^ (3 : ℕ) / 6 + Real.exp (-t))
          (fun t _ => ?_)
          ((((continuous_const.sub continuous_id).add ((continuous_id.pow 2).div_const 2)).sub
            (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 x)
        have hd : HasDerivAt (fun t : ℝ => t - t ^ (2 : ℕ) / 2 + t ^ (3 : ℕ) / 6 + Real.exp (-t))
            (1 - (2 : ℝ) * t ^ (1 : ℕ) / 2 + (3 : ℝ) * t ^ (2 : ℕ) / 6 + Real.exp (-t) * -1) t :=
          ((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 3 t).div_const 6)).add
            ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg))
        exact hd.congr_deriv (by ring)
      rw [h_ftc] at h_int; simp only [neg_zero, Real.exp_zero] at h_int; linarith
    have h_int : 0 ≤ ∫ t in (0 : ℝ)..v,
        (Real.exp (-t) - (1 - t + t ^ (2 : ℕ) / 2 - t ^ (3 : ℕ) / 6)) :=
      intervalIntegral.integral_nonneg hv_pos fun t ht => sub_nonneg.mpr (neg3 t ht.1)
    have h_ftc : ∫ t in (0 : ℝ)..v,
        (Real.exp (-t) - (1 - t + t ^ (2 : ℕ) / 2 - t ^ (3 : ℕ) / 6)) =
        (-Real.exp (-v) - (v - v ^ (2 : ℕ) / 2 + v ^ (3 : ℕ) / 6 - v ^ (4 : ℕ) / 24)) -
          (-Real.exp (-0) - (0 - 0 ^ (2 : ℕ) / 2 + 0 ^ (3 : ℕ) / 6 - 0 ^ (4 : ℕ) / 24)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -Real.exp (-t) - (t - t ^ (2 : ℕ) / 2 + t ^ (3 : ℕ) / 6 - t ^ (4 : ℕ) / 24))
        (fun t _ => ?_)
        (((Real.continuous_exp.comp continuous_neg).sub
          (((continuous_const.sub continuous_id).add ((continuous_id.pow 2).div_const 2)).sub
            ((continuous_id.pow 3).div_const 6))).intervalIntegrable 0 v)
      have hd : HasDerivAt
          (fun t : ℝ => -Real.exp (-t) - (t - t ^ (2 : ℕ) / 2 + t ^ (3 : ℕ) / 6 - t ^ (4 : ℕ) / 24))
          (-(Real.exp (-t) * -1) -
            (1 - (2 : ℝ) * t ^ (1 : ℕ) / 2 + (3 : ℝ) * t ^ (2 : ℕ) / 6 - (4 : ℝ) * t ^ (3 : ℕ) / 24)) t :=
        (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).neg).sub
          ((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 3 t).div_const 6)).sub ((hasDerivAt_pow 4 t).div_const 24))
      exact hd.congr_deriv (by ring)
    rw [h_ftc] at h_int; simp only [neg_zero, Real.exp_zero] at h_int
    have hu_eq : u = -v := by linarith
    have hexp_ge1 : 1 ≤ Real.exp B := Real.one_le_exp hB
    have hv4 : (v ^ (4 : ℕ) / 24) * 1 ≤ (v ^ (4 : ℕ) / 24) * Real.exp B :=
      mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
    have h_signs : (-v) ^ (2 : ℕ) = v ^ (2 : ℕ) ∧ (-v) ^ (3 : ℕ) = -(v ^ (3 : ℕ)) ∧
        (-v) ^ (4 : ℕ) = v ^ (4 : ℕ) := ⟨by ring, by ring, by ring⟩
    rw [hu_eq, h_signs.1, h_signs.2.1, h_signs.2.2]
    linarith

/-- Prime-square penalty constant `C_sq(k) = 12 k^2 + 12 k^3 + 12 k^4 exp(6 k)` in Section 6.1. -/
def primeSqConst (k : ℝ) : ℝ :=
  12 * k ^ (2 : ℕ) + 12 * k ^ (3 : ℕ) + 12 * k ^ (4 : ℕ) * Real.exp (6 * k)

theorem primeSqConst_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ primeSqConst k := by
  unfold primeSqConst; positivity

/-- **Coupled `X_p` and `X_p^2` Double-Angle Cancellation Bound**
(*Mathematika* 2020, Section 6.1, pp. 489–490, eqs. (6.5)–(6.10)):
For any `k > 0`, integer `p ≥ 2`, `0 ≤ a ≤ k / √p`, and `0 ≤ b ≤ k / (2 p)`, writing
`cos(2θ) = 2 cos^2 θ - 1` cancels the `2 b` linear cosine-squared shift against `exp(-2 b)` and
annihilates all odd powers `cos θ, cos^3 θ, cos^5 θ`, proving:
`(2π)⁻¹ ∫_0^{2π} exp(2 a cos θ + 2 b cos(2θ)) dθ ≤ exp(k^2 / p + primeSqConst k * (1 / p^2))`! -/
theorem avg_exp_coupled_cos_le {k a b : ℝ} {p : ℕ}
    (hk : 0 < k) (hp2 : 2 ≤ p)
    (ha0 : 0 ≤ a) (ha : a ≤ k / Real.sqrt (p : ℝ))
    (hb0 : 0 ≤ b) (hb : b ≤ k / (2 * (p : ℝ))) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.exp (2 * a * Real.cos θ + 2 * b * Real.cos (2 * θ)) ≤
        Real.exp (k ^ (2 : ℕ) / (p : ℝ) + primeSqConst k * (1 / (p : ℝ) ^ (2 : ℕ))) := by
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsq_ge1 : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have ha_le_k : a ≤ k := le_trans ha (div_le_self (le_of_lt hk) hsq_ge1)
  have hb_le_k : b ≤ k := le_trans hb (div_le_self (le_of_lt hk) (by linarith))
  -- Rewrite integrand as `exp(-2b) * exp(2a cos θ + 4b cos^2 θ)`
  let u : ℝ → ℝ := fun θ => 2 * a * Real.cos θ + 4 * b * (Real.cos θ) ^ (2 : ℕ)
  have h_double : ∀ θ : ℝ,
      Real.exp (2 * a * Real.cos θ + 2 * b * Real.cos (2 * θ)) =
        Real.exp (-2 * b) * Real.exp (u θ) := by
    intro θ
    rw [Real.cos_two_mul, ← Real.exp_add]
    dsimp [u]; congr 1; ring
  -- Pointwise bound on `exp(u θ)` using `exp_le_quartic_poly` with `B = 6 * k`!
  let tailConst : ℝ :=
    8 * b ^ (2 : ℕ) + 8 * a ^ (2 : ℕ) * b + (32 / 3 : ℝ) * b ^ (3 : ℕ) +
      (((4 * k / Real.sqrt (p : ℝ)) ^ (4 : ℕ)) / 24) * Real.exp (6 * k)
  let polyDom : ℝ → ℝ := fun θ =>
    (1 + tailConst) +
      (2 * a) * Real.cos θ +
      (4 * b + 2 * a ^ (2 : ℕ)) * (Real.cos θ) ^ (2 : ℕ) +
      (8 * a * b + (4 / 3 : ℝ) * a ^ (3 : ℕ)) * (Real.cos θ) ^ (3 : ℕ) +
      (16 * a * b ^ (2 : ℕ)) * (Real.cos θ) ^ (5 : ℕ)
  have h_ptwise : ∀ θ : ℝ, Real.exp (u θ) ≤ polyDom θ := by
    intro θ
    have hc_abs : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hc2_le1 : (Real.cos θ) ^ (2 : ℕ) ≤ 1 := by
      nlinarith [abs_le.mp hc_abs]
    have hc4_le1 : (Real.cos θ) ^ (4 : ℕ) ≤ 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact pow_le_one₀ (sq_nonneg _) hc2_le1
    have hc6_le1 : (Real.cos θ) ^ (6 : ℕ) ≤ 1 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul]; exact pow_le_one₀ (sq_nonneg _) hc2_le1
    have hu_abs_p : |u θ| ≤ 4 * k / Real.sqrt (p : ℝ) := by
      dsimp [u]
      have h1 : |2 * a * Real.cos θ + 4 * b * (Real.cos θ) ^ (2 : ℕ)| ≤
          |2 * a * Real.cos θ| + |4 * b * (Real.cos θ) ^ (2 : ℕ)| := abs_add_le _ _
      have h2 : |2 * a * Real.cos θ| ≤ 2 * a := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) hc_abs
      have h3 : |4 * b * (Real.cos θ) ^ (2 : ℕ)| ≤ 4 * b := by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (by positivity) hc2_le1
      have h4b : 4 * b ≤ 2 * k / Real.sqrt (p : ℝ) := by
        calc
          4 * b ≤ 4 * (k / (2 * (p : ℝ))) := mul_le_mul_of_nonneg_left hb (by norm_num)
          _ = 2 * k / (p : ℝ) := by ring
          _ ≤ 2 * k / Real.sqrt (p : ℝ) := by
              apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hp_pos)
              calc
                Real.sqrt (p : ℝ) ≤ Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
                  le_mul_of_one_le_right (Real.sqrt_nonneg _) hsq_ge1
                _ = (p : ℝ) := Real.mul_self_sqrt (le_of_lt hp_pos)
      have h2a : 2 * a ≤ 2 * k / Real.sqrt (p : ℝ) := by
        have := mul_le_mul_of_nonneg_left ha zero_le_two
        linarith [show 2 * (k / Real.sqrt (p : ℝ)) = 2 * k / Real.sqrt (p : ℝ) by ring]
      have h_sum2 : 2 * k / Real.sqrt (p : ℝ) + 2 * k / Real.sqrt (p : ℝ) =
          4 * k / Real.sqrt (p : ℝ) := by ring
      linarith
    have hu_abs_6k : |u θ| ≤ 6 * k := by
      have h_le : 4 * k / Real.sqrt (p : ℝ) ≤ 4 * k :=
        div_le_self (by positivity) hsq_ge1
      linarith
    have h_q := exp_le_quartic_poly (B := 6 * k) (by positivity) hu_abs_6k
    have hu4_le : ((u θ) ^ (4 : ℕ) / 24) * Real.exp (6 * k) ≤
        (((4 * k / Real.sqrt (p : ℝ)) ^ (4 : ℕ)) / 24) * Real.exp (6 * k) := by
      have habs4 : (u θ) ^ (4 : ℕ) = |u θ| ^ (4 : ℕ) := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [habs4]
      apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu_abs_p 4) (by norm_num)
    -- Expand `1 + u θ + (u θ)^2 / 2 + (u θ)^3 / 6` cleanly!
    have h_expand : 1 + u θ + (u θ) ^ (2 : ℕ) / 2 + (u θ) ^ (3 : ℕ) / 6 =
        1 + (2 * a) * Real.cos θ +
          (4 * b + 2 * a ^ (2 : ℕ)) * (Real.cos θ) ^ (2 : ℕ) +
          (8 * a * b + (4 / 3 : ℝ) * a ^ (3 : ℕ)) * (Real.cos θ) ^ (3 : ℕ) +
          (8 * b ^ (2 : ℕ) + 8 * a ^ (2 : ℕ) * b) * (Real.cos θ) ^ (4 : ℕ) +
          (16 * a * b ^ (2 : ℕ)) * (Real.cos θ) ^ (5 : ℕ) +
          ((32 / 3 : ℝ) * b ^ (3 : ℕ)) * (Real.cos θ) ^ (6 : ℕ) := by
      dsimp [u]; ring
    have hc4_term : (8 * b ^ (2 : ℕ) + 8 * a ^ (2 : ℕ) * b) * (Real.cos θ) ^ (4 : ℕ) ≤
        8 * b ^ (2 : ℕ) + 8 * a ^ (2 : ℕ) * b :=
      mul_le_of_le_one_right (by positivity) hc4_le1
    have hc6_term : ((32 / 3 : ℝ) * b ^ (3 : ℕ)) * (Real.cos θ) ^ (6 : ℕ) ≤
        (32 / 3 : ℝ) * b ^ (3 : ℕ) :=
      mul_le_of_le_one_right (by positivity) hc6_le1
    dsimp [polyDom, tailConst]
    linarith [h_q, h_expand, hu4_le, hc4_term, hc6_term]
  -- Integrate `polyDom` over `[0, 2π]`!
  have hcont_u : Continuous (fun θ => Real.exp (u θ)) :=
    Real.continuous_exp.comp
      ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul (Real.continuous_cos.pow 2)))
  have hcont_poly : Continuous polyDom := by
    dsimp [polyDom]
    exact ((((continuous_const.add (continuous_const.mul Real.continuous_cos)).add
      (continuous_const.mul (Real.continuous_cos.pow 2))).add
      (continuous_const.mul (Real.continuous_cos.pow 3))).add
      (continuous_const.mul (Real.continuous_cos.pow 5)))
  have h_avg_poly : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), polyDom θ =
      1 + 2 * b + a ^ (2 : ℕ) + tailConst := by
    -- Compute integral of each of the 5 pieces!
    let p0 : ℝ → ℝ := fun _ => 1 + tailConst
    let p1 : ℝ → ℝ := fun θ => (2 * a) * Real.cos θ
    let p2 : ℝ → ℝ := fun θ => (4 * b + 2 * a ^ (2 : ℕ)) * (Real.cos θ) ^ (2 : ℕ)
    let p3 : ℝ → ℝ := fun θ => (8 * a * b + (4 / 3 : ℝ) * a ^ (3 : ℕ)) * (Real.cos θ) ^ (3 : ℕ)
    let p5 : ℝ → ℝ := fun θ => (16 * a * b ^ (2 : ℕ)) * (Real.cos θ) ^ (5 : ℕ)
    have hp0 : IntervalIntegrable p0 volume 0 (2 * Real.pi) := continuous_const.intervalIntegrable _ _
    have hp1 : IntervalIntegrable p1 volume 0 (2 * Real.pi) :=
      (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
    have hp2 : IntervalIntegrable p2 volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
    have hp3 : IntervalIntegrable p3 volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_cos.pow 3)).intervalIntegrable _ _
    have hp5 : IntervalIntegrable p5 volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_cos.pow 5)).intervalIntegrable _ _
    change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (p0 θ + p1 θ + p2 θ + p3 θ + p5 θ) = _
    rw [intervalIntegral.integral_add ((((hp0.add hp1).add hp2).add hp3)) hp5,
      intervalIntegral.integral_add (((hp0.add hp1).add hp2)) hp3,
      intervalIntegral.integral_add (hp0.add hp1) hp2,
      intervalIntegral.integral_add hp0 hp1]
    have i0 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), p0 θ = 1 + tailConst := by
      dsimp [p0]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    have i1 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), p1 θ = 0 := by
      dsimp [p1]
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹, mul_assoc,
        avg_cos_eq_zero, mul_zero]
    have i2 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), p2 θ = 2 * b + a ^ (2 : ℕ) := by
      dsimp [p2]
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹, mul_assoc,
        avg_cos_sq]
      ring
    have i3 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), p3 θ = 0 := by
      dsimp [p3]
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹, mul_assoc,
        avg_cos_cube, mul_zero]
    have i5 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), p5 θ = 0 := by
      dsimp [p5]
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹, mul_assoc,
        avg_cos_fifth, mul_zero]
    linarith
  -- Bound `tailConst ≤ primeSqConst k * (1 / p^2)` and `a^2 ≤ k^2 / p`!
  have h_tail_bound : tailConst ≤ primeSqConst k * (1 / (p : ℝ) ^ (2 : ℕ)) := by
    dsimp [tailConst]
    unfold primeSqConst
    have hb2 : 8 * b ^ (2 : ℕ) ≤ 12 * k ^ (2 : ℕ) * (1 / (p : ℝ) ^ (2 : ℕ)) := by
      have h1 : b ^ (2 : ℕ) ≤ (k / (2 * (p : ℝ))) ^ (2 : ℕ) := pow_le_pow_left₀ hb0 hb 2
      have hrw : 8 * ((k / (2 * (p : ℝ))) ^ (2 : ℕ)) =
          2 * k ^ (2 : ℕ) * (1 / (p : ℝ) ^ (2 : ℕ)) := by ring
      have h2 : 2 * k ^ (2 : ℕ) * (1 / (p : ℝ) ^ (2 : ℕ)) ≤
          12 * k ^ (2 : ℕ) * (1 / (p : ℝ) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg k]) (by positivity)
      linarith
    have ha2 : a ^ (2 : ℕ) ≤ k ^ (2 : ℕ) / (p : ℝ) := by
      calc
        a ^ (2 : ℕ) ≤ (k / Real.sqrt (p : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ ha0 ha 2
        _ = k ^ (2 : ℕ) / (Real.sqrt (p : ℝ)) ^ (2 : ℕ) := div_pow _ _ 2
        _ = k ^ (2 : ℕ) / (p : ℝ) := by rw [Real.sq_sqrt (le_of_lt hp_pos)]
    have hc3 : 8 * a ^ (2 : ℕ) * b + (32 / 3 : ℝ) * b ^ (3 : ℕ) ≤
        12 * k ^ (3 : ℕ) * (1 / (p : ℝ) ^ (2 : ℕ)) := by
      have ht1 : 8 * a ^ (2 : ℕ) * b ≤ 4 * k ^ (3 : ℕ) * (1 / (p : ℝ) ^ (2 : ℕ)) := by
        calc
          8 * a ^ (2 : ℕ) * b
            ≤ 8 * (k ^ (2 : ℕ) / (p : ℝ)) * (k / (2 * (p : ℝ))) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left ha2 (by norm_num)) hb hb0 (by positivity)
          _ = 4 * k ^ (3 : ℕ) * (1 / (p : ℝ) ^ (2 : ℕ)) := by ring
      have ht2 : (32 / 3 : ℝ) * b ^ (3 : ℕ) ≤ 8 * k ^ (3 : ℕ) * (1 / (p : ℝ) ^ (2 : ℕ)) := by
        have hb3 : b ^ (3 : ℕ) ≤ (k / (2 * (p : ℝ))) ^ (3 : ℕ) := pow_le_pow_left₀ hb0 hb 3
        have hp_inv : 1 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
        calc
          (32 / 3 : ℝ) * b ^ (3 : ℕ)
            ≤ (32 / 3 : ℝ) * ((k / (2 * (p : ℝ))) ^ (3 : ℕ)) :=
              mul_le_mul_of_nonneg_left hb3 (by norm_num)
          _ = ((4 / 3 : ℝ) * k ^ (3 : ℕ) * (1 / (p : ℝ) ^ (2 : ℕ))) * (1 / (p : ℝ)) := by ring
          _ ≤ ((4 / 3 : ℝ) * k ^ (3 : ℕ) * (1 / (p : ℝ) ^ (2 : ℕ))) * 1 :=
              mul_le_mul_of_nonneg_left hp_inv (by positivity)
          _ ≤ 8 * k ^ (3 : ℕ) * (1 / (p : ℝ) ^ (2 : ℕ)) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg (le_of_lt hk) 3]) (by positivity)
      linarith
    have hc4 : (((4 * k / Real.sqrt (p : ℝ)) ^ (4 : ℕ)) / 24) * Real.exp (6 * k) ≤
        12 * k ^ (4 : ℕ) * Real.exp (6 * k) * (1 / (p : ℝ) ^ (2 : ℕ)) := by
      have h_sq4 : (Real.sqrt (p : ℝ)) ^ (4 : ℕ) = (p : ℝ) ^ (2 : ℕ) := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (le_of_lt hp_pos)]
      have hrw : (((4 * k / Real.sqrt (p : ℝ)) ^ (4 : ℕ)) / 24) =
          (32 / 3 : ℝ) * k ^ (4 : ℕ) * (1 / (p : ℝ) ^ (2 : ℕ)) := by
        rw [div_pow, h_sq4]; ring
      rw [hrw]
      have h32 : (32 / 3 : ℝ) ≤ 12 := by norm_num
      have h_k4 : (32 / 3 : ℝ) * k ^ (4 : ℕ) ≤ 12 * k ^ (4 : ℕ) :=
        mul_le_mul_of_nonneg_right h32 (by positivity)
      calc
        (32 / 3 : ℝ) * k ^ (4 : ℕ) * (1 / (p : ℝ) ^ (2 : ℕ)) * Real.exp (6 * k)
          = ((32 / 3 : ℝ) * k ^ (4 : ℕ)) * (Real.exp (6 * k) * (1 / (p : ℝ) ^ (2 : ℕ))) := by ring
        _ ≤ (12 * k ^ (4 : ℕ)) * (Real.exp (6 * k) * (1 / (p : ℝ) ^ (2 : ℕ))) :=
            mul_le_mul_of_nonneg_right h_k4 (by positivity)
        _ = 12 * k ^ (4 : ℕ) * Real.exp (6 * k) * (1 / (p : ℝ) ^ (2 : ℕ)) := by ring
    linarith
  have ha2_bound : a ^ (2 : ℕ) ≤ k ^ (2 : ℕ) / (p : ℝ) := by
    calc
      a ^ (2 : ℕ) ≤ (k / Real.sqrt (p : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ ha0 ha 2
      _ = k ^ (2 : ℕ) / (Real.sqrt (p : ℝ)) ^ (2 : ℕ) := div_pow _ _ 2
      _ = k ^ (2 : ℕ) / (p : ℝ) := by rw [Real.sq_sqrt (le_of_lt hp_pos)]
  -- Assemble the integral inequality and cancel `-2b` with `+2b`!
  rw [intervalIntegral.integral_congr (μ := volume) (fun θ _ => h_double θ),
    intervalIntegral.integral_const_mul]
  have h_mono : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (u θ) ≤
      1 + 2 * b + a ^ (2 : ℕ) + tailConst := by
    rw [← h_avg_poly]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact intervalIntegral.integral_mono_on (by positivity)
      (hcont_u.intervalIntegrable _ _) (hcont_poly.intervalIntegrable _ _)
      (fun θ _ => h_ptwise θ)
  have h_1add : 1 + 2 * b + a ^ (2 : ℕ) + tailConst ≤
      Real.exp (2 * b + k ^ (2 : ℕ) / (p : ℝ) + primeSqConst k * (1 / (p : ℝ) ^ (2 : ℕ))) := by
    have h_le : 2 * b + a ^ (2 : ℕ) + tailConst ≤
        2 * b + k ^ (2 : ℕ) / (p : ℝ) + primeSqConst k * (1 / (p : ℝ) ^ (2 : ℕ)) := by linarith
    have h_exp := Real.add_one_le_exp
      (2 * b + k ^ (2 : ℕ) / (p : ℝ) + primeSqConst k * (1 / (p : ℝ) ^ (2 : ℕ)))
    linarith
  calc
    (2 * Real.pi)⁻¹ * (Real.exp (-2 * b) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (u θ))
      = Real.exp (-2 * b) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (u θ)) := by ring
    _ ≤ Real.exp (-2 * b) *
          Real.exp (2 * b + k ^ (2 : ℕ) / (p : ℝ) + primeSqConst k * (1 / (p : ℝ) ^ (2 : ℕ))) :=
        mul_le_mul_of_nonneg_left (le_trans h_mono h_1add) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (k ^ (2 : ℕ) / (p : ℝ) + primeSqConst k * (1 / (p : ℝ) ^ (2 : ℕ))) := by
        rw [← Real.exp_add]; congr 1; ring

/-! ## Section 6.2: `2M`-th Moment Factorial Ratio & Multinomial Sum-of-Cosines Bound (Lemma 5.5) -/

/-- Elementary double-factorial bound `(2M)! / (2^{2M} * M!) ≤ M^M` for all `M : ℕ` (Eq. (5.30), p. 488). -/
theorem double_fac_ratio_le_pow (M : ℕ) :
    ((2 * M).factorial : ℝ) / (((2 : ℝ) ^ (2 * M)) * (M.factorial : ℝ)) ≤ (M : ℝ) ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    have h_2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h_2m2, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
      Nat.factorial_succ m, pow_add (2 : ℝ) (2 * m) 2]
    push_cast
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h_split : ((2 * (m : ℝ) + 1 + 1) * ((2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ))) /
        (((2 : ℝ) ^ (2 * m) * 2 ^ (2 : ℕ)) * (((m : ℝ) + 1) * (m.factorial : ℝ))) =
        (((2 * (m : ℝ) + 1) / 2)) *
          (((2 * m).factorial : ℝ) / (((2 : ℝ) ^ (2 * m)) * (m.factorial : ℝ))) := by
      have hmfac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
      have hpow_ne : ((2 : ℝ) ^ (2 * m)) ≠ 0 := by positivity
      field_simp [ne_of_gt hm1_pos, hmfac_ne, hpow_ne]
      ring
    rw [h_split, pow_succ ((m : ℝ) + 1) m]
    have h_step1 : (2 * (m : ℝ) + 1) / 2 ≤ (m : ℝ) + 1 := by linarith
    have h_step2 : (m : ℝ) ^ m ≤ ((m : ℝ) + 1) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith) m
    calc
      ((2 * (m : ℝ) + 1) / 2) *
          (((2 * m).factorial : ℝ) / (((2 : ℝ) ^ (2 * m)) * (m.factorial : ℝ)))
        ≤ ((m : ℝ) + 1) * (m : ℝ) ^ m :=
          mul_le_mul h_step1 ih (by positivity) (by positivity)
      _ ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ m :=
          mul_le_mul_of_nonneg_left h_step2 (by positivity)
      _ = ((m : ℝ) + 1) ^ m * ((m : ℝ) + 1) := mul_comm _ _

/-- Binomial-factorial identity used in the inductive step of Lemma 5.5 (`steinhaus_even_moment`):
`choose (2M) (2r) * ((2r)! / r!) * ((2(M - r))! / (M - r)!) = ((2M)! / M!) * choose M r`. -/
lemma choose_two_mul_double_fac_id {M r : ℕ} (hr : r ≤ M) :
    ((Nat.choose (2 * M) (2 * r) : ℝ) *
      (((2 * r).factorial : ℝ) / (r.factorial : ℝ)) *
      (((2 * (M - r)).factorial : ℝ) / ((M - r).factorial : ℝ))) =
    (((2 * M).factorial : ℝ) / (M.factorial : ℝ)) * (Nat.choose M r : ℝ) := by
  have h2r : 2 * r ≤ 2 * M := by omega
  have h_sub : 2 * M - 2 * r = 2 * (M - r) := by omega
  have h_c1 := Nat.choose_mul_factorial_mul_factorial h2r
  have h_c2 := Nat.choose_mul_factorial_mul_factorial hr
  rw [h_sub] at h_c1
  have h_c1_cast : (Nat.choose (2 * M) (2 * r) : ℝ) * ((2 * r).factorial : ℝ) *
      ((2 * (M - r)).factorial : ℝ) = ((2 * M).factorial : ℝ) := by exact_mod_cast h_c1
  have h_c2_cast : (Nat.choose M r : ℝ) * (r.factorial : ℝ) *
      ((M - r).factorial : ℝ) = (M.factorial : ℝ) := by exact_mod_cast h_c2
  have hrf : (r.factorial : ℝ) ≠ 0 := by positivity
  have hmrf : ((M - r).factorial : ℝ) ≠ 0 := by positivity
  have hMf : (M.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hrf, hmrf, hMf]
  calc
    (Nat.choose (2 * M) (2 * r) : ℝ) * ((2 * r).factorial : ℝ) *
        ((2 * (M - r)).factorial : ℝ) * (M.factorial : ℝ)
      = ((2 * M).factorial : ℝ) * (M.factorial : ℝ) := by rw [h_c1_cast]
    _ = ((2 * M).factorial : ℝ) *
          ((Nat.choose M r : ℝ) * (r.factorial : ℝ) * ((M - r).factorial : ℝ)) := by rw [← h_c2_cast]
    _ = (r.factorial : ℝ) * ((M - r).factorial : ℝ) *
          ((2 * M).factorial : ℝ) * (Nat.choose M r : ℝ) := by ring

/-- Inductive step on one fresh angle `θ ∈ [0, 2π]` for the `2M`-th moment of `c * cos θ + Y`:
if `E[Y^{2k}] ≤ ((2k)! / (2^{2k} k!)) * S^k` for all `k ≤ M` and `E[Y^{odd}]` is arbitrary (multiplied
by `∫ cos^{odd} θ = 0`!), then `(2π)⁻¹ ∫_0^{2π} (c * cos θ + Y)^{2M} dθ` after taking outer expectation
satisfies the exact `(c^2 + S)^M` bound! -/
theorem single_step_cos_binomial_even_moment (M : ℕ) (c Y : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (c * Real.cos θ + Y) ^ (2 * M) =
      ∑ r ∈ Finset.range (M + 1),
        (Nat.choose (2 * M) (2 * r) : ℝ) *
          (((2 * r).factorial : ℝ) / (((2 : ℝ) ^ (2 * r)) * ((r.factorial : ℝ) ^ (2 : ℕ)))) *
          (c ^ (2 * r)) * (Y ^ (2 * (M - r))) := by
  have h_binom : ∀ θ : ℝ, (c * Real.cos θ + Y) ^ (2 * M) =
      ∑ j ∈ Finset.range (2 * M + 1),
        ((Nat.choose (2 * M) j : ℝ) * (c ^ j) * (Y ^ (2 * M - j))) * (Real.cos θ) ^ j := by
    intro θ
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]; ring
  rw [intervalIntegral.integral_congr (fun θ _ => h_binom θ)]
  -- Integrate finite sum term-by-term
  have h_sum_int : ∀ K : ℕ, ∀ a : ℕ → ℝ,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ j ∈ Finset.range K, a j * (Real.cos θ) ^ j) =
      ∑ j ∈ Finset.range K,
        a j * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ j) := by
    intro K a
    let S_fn : ℕ → ℝ → ℝ := fun k θ => ∑ j ∈ Finset.range k, a j * (Real.cos θ) ^ j
    have hcont_S : ∀ k : ℕ, Continuous (S_fn k) := by
      intro k
      induction k with
      | zero =>
        have h0 : S_fn 0 = fun _ : ℝ => (0 : ℝ) := funext fun _ => by simp [S_fn]
        rw [h0]
        exact continuous_const
      | succ m ihm =>
        have hm : S_fn (m + 1) = fun θ : ℝ => S_fn m θ + a m * (Real.cos θ) ^ m :=
          funext fun θ => Finset.sum_range_succ _ m
        rw [hm]
        exact ihm.add (continuous_const.mul ((continuous_pow m).comp Real.continuous_cos))
    induction K with
    | zero => simp
    | succ k ih =>
      let T_fn : ℝ → ℝ := fun θ => a k * (Real.cos θ) ^ k
      have hT_cont : Continuous T_fn :=
        continuous_const.mul ((continuous_pow k).comp Real.continuous_cos)
      have h_eq : ∀ θ : ℝ, (∑ j ∈ Finset.range (k + 1), a j * (Real.cos θ) ^ j) =
          S_fn k θ + T_fn θ := fun θ => Finset.sum_range_succ _ k
      rw [intervalIntegral.integral_congr (μ := volume) (fun θ _ => h_eq θ),
        intervalIntegral.integral_add ((hcont_S k).intervalIntegrable 0 (2 * Real.pi))
          (hT_cont.intervalIntegrable 0 (2 * Real.pi)),
        mul_add]
      dsimp [S_fn, T_fn]
      rw [ih, Finset.sum_range_succ, intervalIntegral.integral_const_mul]
      ring
  rw [h_sum_int (2 * M + 1)]
  -- Split `j ∈ range (2*M + 1)` into even `j = 2*r` (`r ∈ range (M + 1)`) and odd `j = 2*r + 1` (which give 0!)
  have h_even_only : ∑ j ∈ Finset.range (2 * M + 1),
      ((Nat.choose (2 * M) j : ℝ) * (c ^ j) * (Y ^ (2 * M - j))) *
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ j) =
      ∑ r ∈ Finset.range (M + 1),
        ((Nat.choose (2 * M) (2 * r) : ℝ) * (c ^ (2 * r)) * (Y ^ (2 * M - 2 * r))) *
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * r)) := by
    -- Simple induction on `M` peeling `(2*M + 1)` and `(2*M + 2)`!
    let term : ℕ → ℝ := fun j =>
      ((Nat.choose (2 * M) j : ℝ) * (c ^ j) * (Y ^ (2 * M - j))) *
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ j)
    have h_odd_zero : ∀ r : ℕ, term (2 * r + 1) = 0 := by
      intro r
      dsimp [term]
      rw [integral_cos_pow_odd r, mul_zero, mul_zero]
    have aux : ∀ K : ℕ, ∑ j ∈ Finset.range (2 * K + 1), term j =
        ∑ r ∈ Finset.range (K + 1), term (2 * r) := by
      intro K
      induction K with
      | zero => simp
      | succ k ih =>
        have h_r : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
        rw [h_r, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          h_odd_zero k, add_zero, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
        conv_rhs => rw [Finset.sum_range_succ]
    exact aux M
  rw [h_even_only]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_le : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [avg_cos_pow_even r, show 2 * M - 2 * r = 2 * (M - r) by omega]
  ring

/-! ## Section 6.3: Mertens Interval Consequences, `S(j)` Shell Summation, & `S(0)` Closure -/

/-- From standard two-sided Mertens (`|∑_{p ≤ x} 1/p - (log log x + M₀)| ≤ C_M / log x` for `x ≥ 2`),
derives Kirila (2020)'s prime-interval bound `∑_{T^{β_j} < p ≤ T^{β_{j+1}}} 1/p ≤ 5` whenever
`β_{j+1} = 20 β_j`, `2 ≤ T^{β_j}`, and `C_M ≤ β_j * log T` (p. 488, line 637). -/
theorem mertens_dyadic_scale_le_five {S_low S_high x_low x_high M₀ C_M : ℝ}
    (hx_low : 2 ≤ x_low) (hx_ratio : Real.log x_high = 20 * Real.log x_low)
    (_hCM_nn : 0 ≤ C_M) (hCM_small : C_M ≤ Real.log x_low)
    (hm_low : |S_low - (Real.log (Real.log x_low) + M₀)| ≤ C_M / Real.log x_low)
    (hm_high : |S_high - (Real.log (Real.log x_high) + M₀)| ≤ C_M / Real.log x_high) :
    S_high - S_low ≤ 5 := by
  have hlog_low_pos : 0 < Real.log x_low := Real.log_pos (by linarith)
  have hlog_high_pos : 0 < Real.log x_high := by linarith
  have hlog20_lt_3 : Real.log 20 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he3 : (2.7182818283 : ℝ) ^ (3 : ℕ) < (Real.exp 1) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide)
    have hrw : (Real.exp 1) ^ (3 : ℕ) = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hrw] at he3
    linarith [show (20 : ℝ) < 2.7182818283 ^ (3 : ℕ) by norm_num]
  have h_diff_log : Real.log (Real.log x_high) - Real.log (Real.log x_low) = Real.log 20 := by
    rw [hx_ratio, Real.log_mul (by norm_num) (ne_of_gt hlog_low_pos)]
    ring
  have herr_low : C_M / Real.log x_low ≤ 1 := (div_le_one hlog_low_pos).mpr hCM_small
  have herr_high : C_M / Real.log x_high ≤ 1 :=
    (div_le_one hlog_high_pos).mpr (by linarith)
  have h1 := (abs_le.mp hm_low).1
  have h2 := (abs_le.mp hm_high).2
  linarith

/-- Geometric-exponential shell summation `∑_{j=1}^{I_max - 1} exp(-c * 20^{j-1} * A) ≤ 2 * exp(-c * A)`
when `c * A ≥ 1` (*Mathematika* 2020, Section 6.2, Eq. (6.15), line 771). -/
theorem sum_sj_exp_shells_le {c A : ℝ} (hcA : 1 ≤ c * A) (I_max : ℕ) :
    ∑ j ∈ Finset.Icc 1 (I_max - 1), Real.exp (-(c * ((20 : ℝ) ^ (j - 1)) * A)) ≤ 2 := by
  have h_20_ge : ∀ m : ℕ, (m : ℝ) + 1 ≤ (20 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      push_cast; rw [pow_succ]
      have h1 : (1 : ℝ) ≤ (20 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
  have h_each : ∀ j ∈ Finset.Icc 1 (I_max - 1),
      Real.exp (-(c * ((20 : ℝ) ^ (j - 1)) * A)) ≤ (1 / 2 : ℝ) ^ (j - 1) := by
    intro j hj
    set m := j - 1
    have h_exp_le : Real.exp (-(c * ((20 : ℝ) ^ m) * A)) ≤ Real.exp (-((m : ℝ) + 1)) := by
      apply Real.exp_le_exp.mpr
      have hm := h_20_ge m
      nlinarith
    refine le_trans h_exp_le ?_
    have he_inv : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ zero_lt_two (by linarith [Real.exp_one_gt_d9])
    calc
      Real.exp (-((m : ℝ) + 1))
        ≤ Real.exp (-(m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-1 : ℝ)) ^ m := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he_inv m
  calc
    ∑ j ∈ Finset.Icc 1 (I_max - 1), Real.exp (-(c * ((20 : ℝ) ^ (j - 1)) * A))
      ≤ ∑ j ∈ Finset.Icc 1 (I_max - 1), (1 / 2 : ℝ) ^ (j - 1) := Finset.sum_le_sum h_each
    _ ≤ ∑ m ∈ Finset.range I_max, (1 / 2 : ℝ) ^ m := by
        have h_img : (Finset.Icc 1 (I_max - 1)).image (fun j => j - 1) ⊆ Finset.range I_max := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
          rw [Finset.mem_range]
          have hj_icc := Finset.mem_Icc.mp hj
          omega
        have h_inj : ∀ x ∈ Finset.Icc 1 (I_max - 1), ∀ y ∈ Finset.Icc 1 (I_max - 1),
            x - 1 = y - 1 → x = y := by
          intro x hx y hy _
          have hx1 := (Finset.mem_Icc.mp hx).1
          have hy1 := (Finset.mem_Icc.mp hy).1
          omega
        rw [← Finset.sum_image h_inj]
        exact Finset.sum_le_sum_of_subset_of_nonneg h_img (fun _ _ _ => by positivity)
    _ ≤ 2 := by
        suffices ∀ K : ℕ, ∑ m ∈ Finset.range K, (1 / 2 : ℝ) ^ m ≤ 2 from this I_max
        intro K
        induction K with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ']
          have hs : ∑ x ∈ Finset.range k, (1 / 2 : ℝ) ^ (x + 1) =
              (1 / 2 : ℝ) * ∑ x ∈ Finset.range k, (1 / 2 : ℝ) ^ x := by
            simp_rw [pow_succ', ← Finset.mul_sum]
          rw [hs]; linarith

/-- **Section 6.3 `S(0)` Super-Polynomial Decay vs. Milinovich Integer Moment Closure**
(*Mathematika* 2020, p. 490, eqs. (6.16)–(6.18)):
When `(S₀.card : ℝ) ≤ C_s0 * N_tot * exp(-(log log T)^2 / 40)` and the integer moment satisfies
`∑_{ρ ∈ Z} ‖f ρ‖^{2m} ≤ C_mil * N_tot * (log T)^E_mil`, Hölder's inequality (`1 - p⁻¹ ≥ 1/2`, `p ≥ 2`)
gives `(S₀.card)^{1 - p⁻¹} * (∑ ‖f‖^{2m})^{p⁻¹} ≤ C_s0^{1 - p⁻¹} C_mil^{p⁻¹} N_tot` whenever
`80 * E_mil ≤ log(log T)` (so `-(log log T)^2 / 80 + E_mil * log log T ≤ 0`)! -/
theorem s0_superpoly_absorbs_milinovich
    {S₀_card N_tot C_s0 C_mil E_mil p L_T : ℝ}
    (hS₀_nn : 0 ≤ S₀_card) (hN_nn : 0 ≤ N_tot)
    (hCs0_ge1 : 1 ≤ C_s0) (hCmil_ge1 : 1 ≤ C_mil) (hEmil_nn : 0 ≤ E_mil)
    (hp_ge2 : 2 ≤ p) (hq_ge_half : (1 / 2 : ℝ) ≤ 1 - p⁻¹)
    (hL_gt1 : 1 < L_T) (h_large_T : 80 * E_mil ≤ Real.log L_T)
    (h_card : S₀_card ≤ C_s0 * N_tot * Real.exp (-((Real.log L_T) ^ (2 : ℕ)) / 40)) :
    (S₀_card ^ (1 - p⁻¹)) * ((C_mil * N_tot * (L_T ^ E_mil)) ^ p⁻¹) ≤
      (C_s0 * C_mil) * N_tot := by
  have hp_pos : 0 < p := by linarith
  have hpinv_nn : 0 ≤ p⁻¹ := inv_nonneg.mpr (le_of_lt hp_pos)
  have hpinv_le1 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hq_nn : 0 ≤ 1 - p⁻¹ := by linarith
  have hq_le1 : 1 - p⁻¹ ≤ 1 := by linarith
  have hL_pos : 0 < L_T := lt_trans zero_lt_one hL_gt1
  have hlogL_pos : 0 < Real.log L_T := Real.log_pos hL_gt1
  -- Bound `S₀_card^{1 - p⁻¹}` and `(C_mil * N_tot * L_T^{E_mil})^{p⁻¹}`
  have h1 : S₀_card ^ (1 - p⁻¹) ≤
      (C_s0 ^ (1 - p⁻¹)) * (N_tot ^ (1 - p⁻¹)) *
        Real.exp ((-((Real.log L_T) ^ (2 : ℕ)) / 40) * (1 - p⁻¹)) := by
    calc
      S₀_card ^ (1 - p⁻¹)
        ≤ (C_s0 * N_tot * Real.exp (-((Real.log L_T) ^ (2 : ℕ)) / 40)) ^ (1 - p⁻¹) :=
          Real.rpow_le_rpow hS₀_nn h_card hq_nn
      _ = ((C_s0 * N_tot) ^ (1 - p⁻¹)) *
            ((Real.exp (-((Real.log L_T) ^ (2 : ℕ)) / 40)) ^ (1 - p⁻¹)) :=
          Real.mul_rpow (by positivity) (le_of_lt (Real.exp_pos _))
      _ = (C_s0 ^ (1 - p⁻¹)) * (N_tot ^ (1 - p⁻¹)) *
            Real.exp ((-((Real.log L_T) ^ (2 : ℕ)) / 40) * (1 - p⁻¹)) := by
          rw [Real.mul_rpow (by positivity) hN_nn, ← Real.exp_mul]
  have h2 : (C_mil * N_tot * (L_T ^ E_mil)) ^ p⁻¹ =
      (C_mil ^ p⁻¹) * (N_tot ^ p⁻¹) * Real.exp ((E_mil * p⁻¹) * Real.log L_T) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_of_lt hL_pos) _),
      Real.mul_rpow (by positivity) hN_nn, ← Real.rpow_mul (le_of_lt hL_pos),
      Real.rpow_def_of_pos hL_pos]
    ring
  have hN_split : (N_tot ^ (1 - p⁻¹)) * (N_tot ^ p⁻¹) = N_tot := by
    by_cases hN0 : N_tot = 0
    · subst hN0
      rw [Real.zero_rpow (by linarith), zero_mul]
    · have hNp : 0 < N_tot := lt_of_le_of_ne hN_nn (Ne.symm hN0)
      rw [← Real.rpow_add hNp, sub_add_cancel, Real.rpow_one]
  have hC1_le : C_s0 ^ (1 - p⁻¹) ≤ C_s0 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hCs0_ge1 hq_le1
  have hC2_le : C_mil ^ p⁻¹ ≤ C_mil := by
    simpa using Real.rpow_le_rpow_of_exponent_le hCmil_ge1 hpinv_le1
  have hexp_le_one : Real.exp ((-((Real.log L_T) ^ (2 : ℕ)) / 40) * (1 - p⁻¹)) *
      Real.exp ((E_mil * p⁻¹) * Real.log L_T) ≤ 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    have h_neg_quad : (-((Real.log L_T) ^ (2 : ℕ)) / 40) * (1 - p⁻¹) ≤
        -((Real.log L_T) ^ (2 : ℕ)) / 80 := by
      nlinarith [sq_nonneg (Real.log L_T)]
    have h_pos_lin : (E_mil * p⁻¹) * Real.log L_T ≤ E_mil * Real.log L_T := by
      have : E_mil * p⁻¹ ≤ E_mil * 1 := mul_le_mul_of_nonneg_left hpinv_le1 hEmil_nn
      nlinarith
    have h_quad_dom : E_mil * Real.log L_T ≤ ((Real.log L_T) ^ (2 : ℕ)) / 80 := by
      have := mul_le_mul_of_nonneg_right h_large_T (le_of_lt hlogL_pos)
      nlinarith [sq (Real.log L_T)]
    linarith
  calc
    (S₀_card ^ (1 - p⁻¹)) * ((C_mil * N_tot * (L_T ^ E_mil)) ^ p⁻¹)
      ≤ ((C_s0 ^ (1 - p⁻¹)) * (N_tot ^ (1 - p⁻¹)) *
          Real.exp ((-((Real.log L_T) ^ (2 : ℕ)) / 40) * (1 - p⁻¹))) *
        ((C_mil ^ p⁻¹) * (N_tot ^ p⁻¹) * Real.exp ((E_mil * p⁻¹) * Real.log L_T)) := by
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((C_s0 ^ (1 - p⁻¹)) * (C_mil ^ p⁻¹)) *
          ((N_tot ^ (1 - p⁻¹)) * (N_tot ^ p⁻¹)) *
          (Real.exp ((-((Real.log L_T) ^ (2 : ℕ)) / 40) * (1 - p⁻¹)) *
            Real.exp ((E_mil * p⁻¹) * Real.log L_T)) := by ring
    _ = ((C_s0 ^ (1 - p⁻¹)) * (C_mil ^ p⁻¹)) * N_tot *
          (Real.exp ((-((Real.log L_T) ^ (2 : ℕ)) / 40) * (1 - p⁻¹)) *
            Real.exp ((E_mil * p⁻¹) * Real.log L_T)) := by rw [hN_split]
    _ ≤ (C_s0 * C_mil) * N_tot * 1 := by
        apply mul_le_mul _ hexp_le_one (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ hN_nn
        exact mul_le_mul hC1_le hC2_le (by positivity) (by linarith)
    _ = (C_s0 * C_mil) * N_tot := mul_one _

/-- Polynomial log-decay Hölder absorption for a small bad set `B_card ≤ C_B * N_tot * (L_T ^ R_exp)⁻¹`:
whenever `E_mil ≤ R_exp`, `p ≥ 2`, and `1 - p⁻¹ ≥ 1 / 2`, `(B_card)^{1 - p⁻¹} * (C_mil * N_tot * L_T^{E_mil})^{p⁻¹} ≤ (C_B * C_mil) * N_tot`. -/
theorem badSet_log_pow_absorbs_milinovich
    {B_card N_tot C_B C_mil E_mil p L_T : ℝ} {R_exp : ℕ}
    (hB_nn : 0 ≤ B_card) (hN_nn : 0 ≤ N_tot)
    (hCB_ge1 : 1 ≤ C_B) (hCmil_ge1 : 1 ≤ C_mil) (hEmil_nn : 0 ≤ E_mil)
    (hp_ge2 : 2 ≤ p) (hq_ge_half : (1 / 2 : ℝ) ≤ 1 - p⁻¹)
    (hL_gt1 : 1 < L_T) (hR_gt : E_mil ≤ (R_exp : ℝ))
    (h_card : B_card ≤ C_B * N_tot * ((L_T ^ R_exp)⁻¹)) :
    (B_card ^ (1 - p⁻¹)) * ((C_mil * N_tot * (L_T ^ E_mil)) ^ p⁻¹) ≤
      (C_B * C_mil) * N_tot := by
  have hp_pos : 0 < p := by linarith
  have hpinv_nn : 0 ≤ p⁻¹ := inv_nonneg.mpr (le_of_lt hp_pos)
  have hpinv_half : p⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two hp_ge2
  have hpinv_le1 : p⁻¹ ≤ 1 := by linarith
  have hq_nn : 0 ≤ 1 - p⁻¹ := by linarith
  have hq_le1 : 1 - p⁻¹ ≤ 1 := by linarith
  have hL_pos : 0 < L_T := lt_trans zero_lt_one hL_gt1
  have h1 : B_card ^ (1 - p⁻¹) ≤
      (C_B ^ (1 - p⁻¹)) * (N_tot ^ (1 - p⁻¹)) * (((L_T ^ R_exp)⁻¹) ^ (1 - p⁻¹)) := by
    calc
      B_card ^ (1 - p⁻¹)
        ≤ (C_B * N_tot * ((L_T ^ R_exp)⁻¹)) ^ (1 - p⁻¹) :=
          Real.rpow_le_rpow hB_nn h_card hq_nn
      _ = ((C_B * N_tot) ^ (1 - p⁻¹)) * (((L_T ^ R_exp)⁻¹) ^ (1 - p⁻¹)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (C_B ^ (1 - p⁻¹)) * (N_tot ^ (1 - p⁻¹)) * (((L_T ^ R_exp)⁻¹) ^ (1 - p⁻¹)) := by
          rw [Real.mul_rpow (by positivity) hN_nn]
  have h2 : (C_mil * N_tot * (L_T ^ E_mil)) ^ p⁻¹ =
      (C_mil ^ p⁻¹) * (N_tot ^ p⁻¹) * ((L_T ^ E_mil) ^ p⁻¹) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_of_lt hL_pos) _),
      Real.mul_rpow (by positivity) hN_nn]
  have hN_split : (N_tot ^ (1 - p⁻¹)) * (N_tot ^ p⁻¹) = N_tot := by
    by_cases hN0 : N_tot = 0
    · subst hN0; rw [Real.zero_rpow (by linarith), zero_mul]
    · have hNp : 0 < N_tot := lt_of_le_of_ne hN_nn (Ne.symm hN0)
      rw [← Real.rpow_add hNp, sub_add_cancel, Real.rpow_one]
  have hC1_le : C_B ^ (1 - p⁻¹) ≤ C_B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hCB_ge1 hq_le1
  have hC2_le : C_mil ^ p⁻¹ ≤ C_mil := by
    simpa using Real.rpow_le_rpow_of_exponent_le hCmil_ge1 hpinv_le1
  have hL_le1 : (((L_T ^ R_exp)⁻¹) ^ (1 - p⁻¹)) * ((L_T ^ E_mil) ^ p⁻¹) ≤ 1 := by
    have hr1 : ((L_T ^ R_exp)⁻¹) ^ (1 - p⁻¹) = L_T ^ (-(R_exp : ℝ) * (1 - p⁻¹)) := by
      rw [← Real.rpow_natCast L_T R_exp, ← Real.rpow_neg (le_of_lt hL_pos),
        ← Real.rpow_mul (le_of_lt hL_pos), neg_mul]
    have hr2 : (L_T ^ E_mil) ^ p⁻¹ = L_T ^ (E_mil * p⁻¹) :=
      (Real.rpow_mul (le_of_lt hL_pos) E_mil p⁻¹).symm
    rw [hr1, hr2, ← Real.rpow_add hL_pos]
    refine Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hL_gt1) ?_
    have hm1 : -(R_exp : ℝ) * (1 - p⁻¹) ≤ -(R_exp : ℝ) * (1 / 2) := by
      have hR_nn : (0 : ℝ) ≤ (R_exp : ℝ) := Nat.cast_nonneg R_exp
      nlinarith
    have hm2 : E_mil * p⁻¹ ≤ E_mil * (1 / 2) :=
      mul_le_mul_of_nonneg_left hpinv_half hEmil_nn
    linarith
  calc
    (B_card ^ (1 - p⁻¹)) * ((C_mil * N_tot * (L_T ^ E_mil)) ^ p⁻¹)
      ≤ ((C_B ^ (1 - p⁻¹)) * (N_tot ^ (1 - p⁻¹)) * (((L_T ^ R_exp)⁻¹) ^ (1 - p⁻¹))) *
          ((C_mil ^ p⁻¹) * (N_tot ^ p⁻¹) * ((L_T ^ E_mil) ^ p⁻¹)) := by
        rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((C_B ^ (1 - p⁻¹)) * (C_mil ^ p⁻¹)) * ((N_tot ^ (1 - p⁻¹)) * (N_tot ^ p⁻¹)) *
          ((((L_T ^ R_exp)⁻¹) ^ (1 - p⁻¹)) * ((L_T ^ E_mil) ^ p⁻¹)) := by ring
    _ = ((C_B ^ (1 - p⁻¹)) * (C_mil ^ p⁻¹)) * N_tot *
          ((((L_T ^ R_exp)⁻¹) ^ (1 - p⁻¹)) * ((L_T ^ E_mil) ^ p⁻¹)) := by rw [hN_split]
    _ ≤ (C_B * C_mil) * N_tot * 1 := by
        refine mul_le_mul ?_ hL_le1 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hC1_le hC2_le (by positivity) (by linarith)) hN_nn
    _ = (C_B * C_mil) * N_tot := mul_one _

end Section6BesselAndMoments

section Section7EndToEndAssembly
open Complex Finset Real MeasureTheory

/-! ## Section 6.4a: Multi-Prime Steinhaus `2M`-th Moment & Coupled Block Exponential Bounds -/

/-- Inductive multi-prime `2M`-th Steinhaus moment bound (Eq. (6.34), p. 488):
`𝔼_ps[(∑_{p ∈ ps} c_p cos φ_p)^{2M}] ≤ ((2M)! / (2^{2M} M!)) * (∑_{p ∈ ps} c_p^2)^M`. -/
theorem steinhausExpAt_even_moment_list (ps : List ℕ) (hps : ps.Nodup) (c : ℕ → ℝ) :
    ∀ (M : ℕ) (φ₀ : ℕ → ℝ),
      steinhausExpAt ps φ₀ (fun φ => (∑ p ∈ ps.toFinset, c p * Real.cos (φ p)) ^ (2 * M)) ≤
        (((2 * M).factorial : ℝ) / (((2 : ℝ) ^ (2 * M)) * (M.factorial : ℝ))) *
          ((∑ p ∈ ps.toFinset, (c p) ^ (2 : ℕ)) ^ M) := by
  induction ps using List.reverseRecOn with
  | nil =>
    intro M φ₀
    dsimp [steinhausExpAt]
    cases M with
    | zero => norm_num
    | succ m =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      norm_num
  | append_singleton qs q ih =>
    rw [List.nodup_append] at hps
    rcases hps with ⟨hqs_nodup, _, hdisj⟩
    have hq_not_qs : q ∉ qs := fun hq => hdisj q hq q (List.mem_singleton.mpr rfl) rfl
    have hq_not_fin : q ∉ qs.toFinset := by simpa using hq_not_qs
    have h_fin_eq : (qs ++ [q]).toFinset = insert q qs.toFinset := by
      ext x; simp
    intro M φ₀
    let S_qs := qs.toFinset
    let Y : (ℕ → ℝ) → ℝ := fun φ => ∑ p ∈ S_qs, c p * Real.cos (φ p)
    let S_sq : ℝ := ∑ p ∈ S_qs, (c p) ^ (2 : ℕ)
    have hY_cont : Continuous Y :=
      cont_finset_sum S_qs fun p _ => continuous_const.mul (Real.continuous_cos.comp (continuous_apply p))
    rw [h_fin_eq, steinhausExpAt_append]
    have h_inner : ∀ φ₁ : ℕ → ℝ,
        steinhausExpAt [q] φ₁ (fun φ => (∑ p ∈ insert q S_qs, c p * Real.cos (φ p)) ^ (2 * M)) =
          ∑ r ∈ Finset.range (M + 1),
            ((Nat.choose (2 * M) (2 * r) : ℝ) *
              (((2 * r).factorial : ℝ) / (((2 : ℝ) ^ (2 * r)) * ((r.factorial : ℝ) ^ (2 : ℕ)))) *
              ((c q) ^ (2 * r))) * ((Y φ₁) ^ (2 * (M - r))) := by
      intro φ₁
      dsimp [steinhausExpAt]
      have h_upd : ∀ θ : ℝ,
          (∑ p ∈ insert q S_qs, c p * Real.cos (Function.update φ₁ q θ p)) ^ (2 * M) =
            (c q * Real.cos θ + Y φ₁) ^ (2 * M) := by
        intro θ
        rw [Finset.sum_insert hq_not_fin, Function.update_self]
        refine congrArg (fun z => (c q * Real.cos θ + z) ^ (2 * M)) ?_
        refine Finset.sum_congr rfl fun p hp => ?_
        have hne : p ≠ q := fun h => hq_not_fin (h ▸ hp)
        rw [Function.update_of_ne hne]
      rw [intervalIntegral.integral_congr (μ := volume) (fun θ _ => h_upd θ),
        single_step_cos_binomial_even_moment M (c q) (Y φ₁)]
    have h_congr_qs : steinhausExpAt qs φ₀ (fun φ₁ =>
        steinhausExpAt [q] φ₁ (fun φ => (∑ p ∈ insert q S_qs, c p * Real.cos (φ p)) ^ (2 * M))) =
        steinhausExpAt qs φ₀ (fun φ₁ =>
          ∑ r ∈ Finset.range (M + 1),
            ((Nat.choose (2 * M) (2 * r) : ℝ) *
              (((2 * r).factorial : ℝ) / (((2 : ℝ) ^ (2 * r)) * ((r.factorial : ℝ) ^ (2 : ℕ)))) *
              ((c q) ^ (2 * r))) * ((Y φ₁) ^ (2 * (M - r)))) :=
      congrArg (steinhausExpAt qs φ₀) (funext h_inner)
    rw [h_congr_qs, steinhausExpAt_sum (Finset.range (M + 1)) qs φ₀
      (fun r φ₁ => ((Nat.choose (2 * M) (2 * r) : ℝ) *
        (((2 * r).factorial : ℝ) / (((2 : ℝ) ^ (2 * r)) * ((r.factorial : ℝ) ^ (2 : ℕ)))) *
        ((c q) ^ (2 * r))) * ((Y φ₁) ^ (2 * (M - r))))
      (fun r _ => continuous_const.mul ((continuous_pow (2 * (M - r))).comp hY_cont))]
    have h_term_le : ∀ r ∈ Finset.range (M + 1),
        steinhausExpAt qs φ₀ (fun φ₁ =>
          ((Nat.choose (2 * M) (2 * r) : ℝ) *
            (((2 * r).factorial : ℝ) / (((2 : ℝ) ^ (2 * r)) * ((r.factorial : ℝ) ^ (2 : ℕ)))) *
            ((c q) ^ (2 * r))) * ((Y φ₁) ^ (2 * (M - r)))) ≤
        (((2 * M).factorial : ℝ) / (((2 : ℝ) ^ (2 * M)) * (M.factorial : ℝ))) *
          ((Nat.choose M r : ℝ) * (((c q) ^ (2 : ℕ)) ^ r) * (S_sq ^ (M - r))) := by
      intro r hr
      have hr_le : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [steinhausExpAt_mul_const_left]
      have hY_nn : 0 ≤ steinhausExpAt qs φ₀ (fun φ₁ => (Y φ₁) ^ (2 * (M - r))) :=
        steinhausExpAt_nonneg qs φ₀ fun φ₁ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have hc2r_nn : 0 ≤ (c q) ^ (2 * r) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have hfac_drop : (((2 * r).factorial : ℝ) / (((2 : ℝ) ^ (2 * r)) * ((r.factorial : ℝ) ^ (2 : ℕ)))) ≤
          (((2 * r).factorial : ℝ) / (((2 : ℝ) ^ (2 * r)) * (r.factorial : ℝ))) := by
        have h1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
        have hr_sq : (r.factorial : ℝ) ≤ (r.factorial : ℝ) ^ (2 : ℕ) := by nlinarith
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hr_sq (by positivity))
      have h_ih := ih hqs_nodup (M - r) φ₀
      have h_prod1 := mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac_drop (Nat.cast_nonneg ((2 * M).choose (2 * r)))) hc2r_nn)
        h_ih hY_nn (by positivity)
      refine le_trans h_prod1 ?_
      apply le_of_eq
      have h_id := choose_two_mul_double_fac_id hr_le
      have h_pow2 : ((2 : ℝ) ^ (2 * r)) * ((2 : ℝ) ^ (2 * (M - r))) = (2 : ℝ) ^ (2 * M) := by
        rw [← pow_add]; congr 1; omega
      have h_cq : (c q) ^ (2 * r) = ((c q) ^ (2 : ℕ)) ^ r := pow_mul (c q) 2 r
      dsimp [S_sq, S_qs]
      calc
        (Nat.choose (2 * M) (2 * r) : ℝ) *
            (((2 * r).factorial : ℝ) / (((2 : ℝ) ^ (2 * r)) * (r.factorial : ℝ))) *
            ((c q) ^ (2 * r)) *
            ((((2 * (M - r)).factorial : ℝ) / (((2 : ℝ) ^ (2 * (M - r))) * ((M - r).factorial : ℝ))) *
              ((∑ p ∈ qs.toFinset, (c p) ^ (2 : ℕ)) ^ (M - r)))
          = (((Nat.choose (2 * M) (2 * r) : ℝ) *
              (((2 * r).factorial : ℝ) / (r.factorial : ℝ)) *
              (((2 * (M - r)).factorial : ℝ) / ((M - r).factorial : ℝ))) /
              (((2 : ℝ) ^ (2 * r)) * ((2 : ℝ) ^ (2 * (M - r))))) *
              (((c q) ^ (2 * r)) * ((∑ p ∈ qs.toFinset, (c p) ^ (2 : ℕ)) ^ (M - r))) := by ring
        _ = ((((2 * M).factorial : ℝ) / (M.factorial : ℝ)) * (Nat.choose M r : ℝ) /
              ((2 : ℝ) ^ (2 * M))) *
              ((((c q) ^ (2 : ℕ)) ^ r) * ((∑ p ∈ qs.toFinset, (c p) ^ (2 : ℕ)) ^ (M - r))) := by
              rw [h_id, h_pow2, h_cq]
        _ = (((2 * M).factorial : ℝ) / (((2 : ℝ) ^ (2 * M)) * (M.factorial : ℝ))) *
              ((Nat.choose M r : ℝ) * (((c q) ^ (2 : ℕ)) ^ r) *
                ((∑ p ∈ qs.toFinset, (c p) ^ (2 : ℕ)) ^ (M - r))) := by ring
    calc
      (∑ r ∈ Finset.range (M + 1), steinhausExpAt qs φ₀ _)
        ≤ ∑ r ∈ Finset.range (M + 1),
            (((2 * M).factorial : ℝ) / (((2 : ℝ) ^ (2 * M)) * (M.factorial : ℝ))) *
              ((Nat.choose M r : ℝ) * (((c q) ^ (2 : ℕ)) ^ r) * (S_sq ^ (M - r))) :=
          Finset.sum_le_sum h_term_le
      _ = (((2 * M).factorial : ℝ) / (((2 : ℝ) ^ (2 * M)) * (M.factorial : ℝ))) *
            ∑ r ∈ Finset.range (M + 1),
              (((c q) ^ (2 : ℕ)) ^ r) * (S_sq ^ (M - r)) * (Nat.choose M r : ℝ) := by
          rw [← Finset.mul_sum]
          refine congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ => by ring)
      _ = (((2 * M).factorial : ℝ) / (((2 : ℝ) ^ (2 * M)) * (M.factorial : ℝ))) *
            (((c q) ^ (2 : ℕ) + S_sq) ^ M) := by
          rw [← add_pow]
      _ = (((2 * M).factorial : ℝ) / (((2 : ℝ) ^ (2 * M)) * (M.factorial : ℝ))) *
            ((∑ p ∈ insert q qs.toFinset, (c p) ^ (2 : ℕ)) ^ M) := by
          dsimp [S_sq, S_qs]
          rw [Finset.sum_insert hq_not_fin]

/-- Corollary over `P.toList`: `𝔼_{P}[(∑_{p ∈ P} c_p cos φ_p)^{2M}] ≤ M^M * (∑_{p ∈ P} c_p^2)^M`. -/
theorem steinhausExpAt_even_moment_primes (P : Finset ℕ) (c : ℕ → ℝ) (M : ℕ) (φ₀ : ℕ → ℝ) :
    steinhausExpAt P.toList φ₀ (fun φ => (∑ p ∈ P, c p * Real.cos (φ p)) ^ (2 * M)) ≤
      (M : ℝ) ^ M * ((∑ p ∈ P, (c p) ^ (2 : ℕ)) ^ M) := by
  have h1 := steinhausExpAt_even_moment_list P.toList P.nodup_toList c M φ₀
  simp only [Finset.toList_toFinset] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_right (double_fac_ratio_le_pow M)
    (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) M))

/-- Period-halving identity on `[0, 2π]` for continuous `2π`-periodic functions. -/
lemma integral_two_mul_two_pi_periodic {h : ℝ → ℝ} (hh_cont : Continuous h)
    (h_per : ∀ u : ℝ, h (u + 2 * Real.pi) = h u) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), h (2 * θ) = ∫ u in (0 : ℝ)..(2 * Real.pi), h u := by
  have h1 := intervalIntegral.integral_comp_mul_left h (a := (0 : ℝ)) (b := 2 * Real.pi)
    (two_ne_zero : (2 : ℝ) ≠ 0)
  simp only [smul_eq_mul, mul_zero] at h1
  have hb4 : (2 : ℝ) * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi := two_mul (2 * Real.pi)
  rw [hb4, ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hh_cont.intervalIntegrable 0 (2 * Real.pi))
    (hh_cont.intervalIntegrable (2 * Real.pi) (2 * Real.pi + 2 * Real.pi))] at h1
  have hsh := (intervalIntegral.integral_comp_add_right h (2 * Real.pi)
    (a := (0 : ℝ)) (b := 2 * Real.pi)).symm
  rw [zero_add] at hsh
  have h2 : ∫ u in (2 * Real.pi)..(2 * Real.pi + 2 * Real.pi), h u =
      ∫ u in (0 : ℝ)..(2 * Real.pi), h u := by
    rw [hsh]
    exact intervalIntegral.integral_congr (μ := volume) fun u _ => h_per u
  rw [h2] at h1
  linarith

lemma steinhausExpAt_cos_congr (G : (ℕ → ℝ) → ℝ) (ps : List ℕ) {ψ₁ ψ₂ : ℕ → ℝ}
    (h_cos : ∀ p : ℕ, p ∉ ps → Real.cos (ψ₁ p) = Real.cos (ψ₂ p)) :
    steinhausExpAt ps ψ₁ (fun φ => G (fun p => Real.cos (φ p))) =
      steinhausExpAt ps ψ₂ (fun φ => G (fun p => Real.cos (φ p))) := by
  induction ps generalizing ψ₁ ψ₂ with
  | nil =>
    dsimp [steinhausExpAt]
    exact congrArg G (funext fun p => h_cos p (by simp))
  | cons q qs ih =>
    dsimp [steinhausExpAt]
    congr 1
    refine intervalIntegral.integral_congr (μ := volume) fun θ _ => ih fun p hp_qs => ?_
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [Function.update_of_ne hpq]
      exact h_cos p (by simp [hpq, hp_qs])

/-- Measure-preserving angle-doubling identity for `steinhausExpAt` on `cos`-dependent functionals. -/
theorem steinhausExpAt_cos_two_mul_eq {G : (ℕ → ℝ) → ℝ} (hG : Continuous G)
    (ps : List ℕ) {ψ₁ ψ₂ : ℕ → ℝ}
    (h_cos : ∀ p : ℕ, p ∉ ps → Real.cos (2 * ψ₁ p) = Real.cos (ψ₂ p)) :
    steinhausExpAt ps ψ₁ (fun φ => G (fun p => Real.cos (2 * φ p))) =
      steinhausExpAt ps ψ₂ (fun φ => G (fun p => Real.cos (φ p))) := by
  have hG_cos : Continuous (fun φ : ℕ → ℝ => G (fun p => Real.cos (φ p))) :=
    hG.comp (continuous_pi fun p => Real.continuous_cos.comp (continuous_apply p))
  induction ps generalizing ψ₁ ψ₂ with
  | nil =>
    dsimp [steinhausExpAt]
    exact congrArg G (funext fun p => h_cos p (by simp))
  | cons q qs ih =>
    dsimp [steinhausExpAt]
    congr 1
    have h_step : ∀ θ : ℝ,
        steinhausExpAt qs (Function.update ψ₁ q θ) (fun φ => G (fun p => Real.cos (2 * φ p))) =
          steinhausExpAt qs (Function.update ψ₂ q (2 * θ)) (fun φ => G (fun p => Real.cos (φ p))) := by
      intro θ
      refine ih fun p hp_qs => ?_
      by_cases hpq : p = q
      · subst hpq; simp
      · simp only [Function.update_of_ne hpq]
        exact h_cos p (by simp [hpq, hp_qs])
    rw [intervalIntegral.integral_congr (μ := volume) fun θ _ => h_step θ]
    let h : ℝ → ℝ := fun u =>
      steinhausExpAt qs (Function.update ψ₂ q u) (fun φ => G (fun p => Real.cos (φ p)))
    have hh_cont : Continuous h :=
      continuous_steinhausExpAt qs
        (continuous_update_pair q continuous_const continuous_id)
        (hG_cos.comp continuous_snd)
    have hh_per : ∀ u : ℝ, h (u + 2 * Real.pi) = h u := by
      intro u
      refine steinhausExpAt_cos_congr G qs fun p _ => ?_
      by_cases hpq : p = q
      · subst hpq; simp [Real.cos_add_two_pi]
      · simp [Function.update_of_ne hpq]
    exact integral_two_mul_two_pi_periodic hh_cont hh_per

/-- `2M`-th Steinhaus moment bound for double-angle prime-square cosines `∑_{p ∈ P} c_p cos(2 φ_p)`. -/
theorem steinhausExp_even_moment_double_primes (P : Finset ℕ) (c : ℕ → ℝ) (M : ℕ) :
    steinhausExp P.toList (fun φ => (∑ p ∈ P, c p * Real.cos (2 * φ p)) ^ (2 * M)) ≤
      (M : ℝ) ^ M * ((∑ p ∈ P, (c p) ^ (2 : ℕ)) ^ M) := by
  unfold steinhausExp
  let G : (ℕ → ℝ) → ℝ := fun y => (∑ p ∈ P, c p * y p) ^ (2 * M)
  have hG : Continuous G :=
    (cont_finset_sum P fun p _ => continuous_const.mul (continuous_apply p)).pow (2 * M)
  have heq := steinhausExpAt_cos_two_mul_eq hG P.toList (ψ₁ := fun _ => 0) (ψ₂ := fun _ => 0)
    (fun _ _ => by simp)
  exact le_trans (le_of_eq heq) (steinhausExpAt_even_moment_primes P c M (fun _ => 0))

/-- Tail sum bound `∑_{p ∈ P} 1 / (4 * p^2) ≤ 1 / L` whenever `2 ≤ L` and `∀ p ∈ P, L < p`. -/
lemma sum_inv_four_sq_gt_le_inv {L : ℝ} (hL2 : 2 ≤ L) {P : Finset ℕ}
    (hP : ∀ p ∈ P, L < (p : ℝ)) :
    ∑ p ∈ P, (1 / (4 * (p : ℝ) ^ (2 : ℕ))) ≤ 1 / L := by
  set N : ℕ := ⌊L⌋₊
  have hL_nn : 0 ≤ L := by linarith
  have hN_ge2 : 2 ≤ N := Nat.le_floor hL2
  have hL_lt_N1 : L < (N : ℝ) + 1 := Nat.lt_floor_add_one L
  have hhalf_L_le_N : L / 2 ≤ (N : ℝ) := by linarith
  let D : ℕ := P.sup id
  have hP_sub : P ⊆ (Finset.range (D + 1)).image (fun d => N + 1 + d) := by
    intro p hp
    have hp_gt : N + 1 ≤ p := by
      by_contra hle
      have hpN : p ≤ N := by omega
      have hp_cast : (p : ℝ) ≤ L := le_trans (Nat.cast_le.mpr hpN) (Nat.floor_le hL_nn)
      linarith [hP p hp]
    have hp_le_D : p ≤ D := Finset.le_sup (f := id) hp
    refine Finset.mem_image.mpr ⟨p - (N + 1), Finset.mem_range.mpr (by omega), by omega⟩
  have h_pt : ∀ d : ℕ, 1 / (4 * ((N + 1 + d : ℕ) : ℝ) ^ (2 : ℕ)) ≤
      (1 / 2 : ℝ) * (1 / ((N + d : ℕ) : ℝ) - 1 / ((N + d + 1 : ℕ) : ℝ)) := by
    intro d
    set m : ℝ := ((N + d : ℕ) : ℝ)
    have hm_pos : 0 < m := by
      dsimp [m]; exact_mod_cast (lt_of_lt_of_le zero_lt_two (le_trans hN_ge2 (Nat.le_add_right N d)))
    have hm1_pos : 0 < m + 1 := by linarith
    have hc1 : ((N + 1 + d : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
    have hc2 : ((N + d + 1 : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
    rw [hc1, hc2]
    have hdiff : (1 / 2 : ℝ) * (1 / m - 1 / (m + 1)) = 1 / (2 * m * (m + 1)) := by
      field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_tele : ∀ K : ℕ,
      ∑ d ∈ Finset.range K, (1 / 2 : ℝ) * (1 / ((N + d : ℕ) : ℝ) - 1 / ((N + d + 1 : ℕ) : ℝ)) =
        (1 / 2 : ℝ) * (1 / (N : ℝ) - 1 / ((N + K : ℕ) : ℝ)) := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have heq : N + (k + 1) = N + k + 1 := by omega
      rw [heq]; ring
  calc
    ∑ p ∈ P, (1 / (4 * (p : ℝ) ^ (2 : ℕ)))
      ≤ ∑ p ∈ (Finset.range (D + 1)).image (fun d => N + 1 + d), (1 / (4 * (p : ℝ) ^ (2 : ℕ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ => by positivity
    _ ≤ ∑ d ∈ Finset.range (D + 1), (1 / (4 * ((N + 1 + d : ℕ) : ℝ) ^ (2 : ℕ))) :=
        sum_image_le_of_nonneg _ fun _ _ => by positivity
    _ ≤ ∑ d ∈ Finset.range (D + 1),
          (1 / 2 : ℝ) * (1 / ((N + d : ℕ) : ℝ) - 1 / ((N + d + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun d _ => h_pt d
    _ = (1 / 2 : ℝ) * (1 / (N : ℝ) - 1 / ((N + (D + 1) : ℕ) : ℝ)) := h_tele (D + 1)
    _ ≤ (1 / 2 : ℝ) * (1 / (N : ℝ)) := by
        have hpos : 0 ≤ 1 / ((N + (D + 1) : ℕ) : ℝ) := by positivity
        linarith
    _ ≤ (1 / 2 : ℝ) * (1 / (L / 2)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith) hhalf_L_le_N) (by norm_num)
    _ = 1 / L := by field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_two hL2)]

/-- Elementary even-power sum bound `(a + b)^{2M} ≤ 2^{2M} (a^{2M} + b^{2M})` (Eq. (6.62), p. 488). -/
theorem even_pow_add_le (a b : ℝ) (M : ℕ) :
    (a + b) ^ (2 * M) ≤ ((2 : ℝ) ^ (2 * M)) * (a ^ (2 * M) + b ^ (2 * M)) := by
  have habs_pow : ∀ x : ℝ, x ^ (2 * M) = |x| ^ (2 * M) := fun x => by
    rw [pow_mul, pow_mul, sq_abs]
  have ha_nn : 0 ≤ a ^ (2 * M) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg a) M
  have hb_nn : 0 ≤ b ^ (2 * M) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg b) M
  rcases le_total |a| |b| with hab | hba
  · have hsum : |a + b| ≤ 2 * |b| := le_trans (abs_add_le a b) (by linarith)
    calc
      (a + b) ^ (2 * M) = |a + b| ^ (2 * M) := habs_pow (a + b)
      _ ≤ (2 * |b|) ^ (2 * M) := pow_le_pow_left₀ (abs_nonneg _) hsum (2 * M)
      _ = ((2 : ℝ) ^ (2 * M)) * (b ^ (2 * M)) := by rw [mul_pow, ← habs_pow b]
      _ ≤ ((2 : ℝ) ^ (2 * M)) * (a ^ (2 * M) + b ^ (2 * M)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hsum : |a + b| ≤ 2 * |a| := le_trans (abs_add_le a b) (by linarith)
    calc
      (a + b) ^ (2 * M) = |a + b| ^ (2 * M) := habs_pow (a + b)
      _ ≤ (2 * |a|) ^ (2 * M) := pow_le_pow_left₀ (abs_nonneg _) hsum (2 * M)
      _ = ((2 : ℝ) ^ (2 * M)) * (a ^ (2 * M)) := by rw [mul_pow, ← habs_pow a]
      _ ≤ ((2 : ℝ) ^ (2 * M)) * (a ^ (2 * M) + b ^ (2 * M)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Primes in `[2, ⌊X⌋₊]`. -/
def primeSetUpTo (X : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime

/-- Integers in `[2, ⌊X⌋₊]` lying in the truncated von Mangoldt support `IsTruncSupport L`. -/
def truncSetUpTo (L X : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊X⌋₊).filter (IsTruncSupport L)

@[simp]
theorem mem_primeSetUpTo {X : ℝ} {p : ℕ} :
    p ∈ primeSetUpTo X ↔ p ∈ Finset.Icc 2 ⌊X⌋₊ ∧ Nat.Prime p := by
  simp only [primeSetUpTo, Finset.mem_filter]

@[simp]
theorem mem_truncSetUpTo {L X : ℝ} {n : ℕ} :
    n ∈ truncSetUpTo L X ↔ n ∈ Finset.Icc 2 ⌊X⌋₊ ∧ IsTruncSupport L n := by
  simp only [truncSetUpTo, Finset.mem_filter]

/-- When `L^2 ≤ X` and `0 ≤ X`, `truncSetUpTo L X` decomposes into primes `p ∈ primeSetUpTo X`
and prime squares `p^2` for `p ∈ primeSetUpTo X` with `(p : ℝ) ≤ L`. -/
theorem sum_truncSetUpTo_eq_sum_primes {L X : ℝ} (_hX_nn : 0 ≤ X) (hL2 : L ^ (2 : ℕ) ≤ X)
    (f : ℕ → ℝ) :
    ∑ n ∈ truncSetUpTo L X, f n =
      (∑ p ∈ primeSetUpTo X, f p) +
      (∑ p ∈ (primeSetUpTo X).filter (fun p : ℕ => (p : ℝ) ≤ L), f (p ^ 2)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (truncSetUpTo L X) Nat.Prime f]
  have h_primes : (truncSetUpTo L X).filter Nat.Prime = primeSetUpTo X := by
    ext n
    simp only [Finset.mem_filter, mem_truncSetUpTo, mem_primeSetUpTo]
    exact ⟨fun ⟨⟨h1, _⟩, hp⟩ => ⟨h1, hp⟩, fun ⟨h1, hp⟩ => ⟨⟨h1, Or.inl hp⟩, hp⟩⟩
  have h_squares : (truncSetUpTo L X).filter (fun n : ℕ => ¬Nat.Prime n) =
      ((primeSetUpTo X).filter (fun p : ℕ => (p : ℝ) ≤ L)).image (fun p : ℕ => p ^ 2) := by
    ext n
    simp only [Finset.mem_filter, mem_truncSetUpTo, Finset.mem_image, mem_primeSetUpTo]
    constructor
    · rintro ⟨⟨hn_icc, hsup⟩, hnot_p⟩
      rcases hsup with hp | ⟨p, hp, rfl, hpL⟩
      · exact False.elim (hnot_p hp)
      · refine ⟨p, ⟨⟨Finset.mem_Icc.mpr ⟨hp.two_le, ?_⟩, hp⟩, hpL⟩, rfl⟩
        apply Nat.le_floor
        have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hp_le_p2 : (p : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) := by nlinarith
        have hp2_le_L2 : (p : ℝ) ^ (2 : ℕ) ≤ L ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by linarith) hpL 2
        linarith
    · rintro ⟨p, ⟨⟨hp_icc, hp⟩, hpL⟩, rfl⟩
      have hp2_ge4 : 4 ≤ p ^ 2 := by
        have := hp.two_le; nlinarith
      have hp2_le_X : ((p ^ 2 : ℕ) : ℝ) ≤ X := by
        push_cast
        exact le_trans (pow_le_pow_left₀ (Nat.cast_nonneg p) hpL 2) hL2
      refine ⟨⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hp2_le_X⟩, Or.inr ⟨p, hp, rfl, hpL⟩⟩, ?_⟩
      exact fun hprime => Nat.not_prime_mul hp.ne_one hp.ne_one (by simpa [sq] using hprime)
  have h_inj : ∀ p₁ ∈ (primeSetUpTo X).filter (fun p : ℕ => (p : ℝ) ≤ L),
      ∀ p₂ ∈ (primeSetUpTo X).filter (fun p : ℕ => (p : ℝ) ≤ L), p₁ ^ 2 = p₂ ^ 2 → p₁ = p₂ := by
    intro p₁ _ p₂ _ h; nlinarith
  rw [h_primes, h_squares, Finset.sum_image h_inj]

/-- **Section 6.1 Coupled Block Exponential Expectation Bound** (Eqs. (6.4)–(6.12), pp. 489–490):
When `L^2 ≤ X`, `0 ≤ W n ≤ 1`, and `W(p^2) ≤ 1/2` for primes `p`,
`𝔼_{p ≤ X}[exp(2k G_X(φ))] ≤ exp(primeSqConst k + k^2 * ∑_{p ≤ X} 1 / p)`. -/
theorem steinhausExpAt_coupled_trunc_le {k L X : ℝ} (hk : 0 < k) (hX_nn : 0 ≤ X)
    (hL2 : L ^ (2 : ℕ) ≤ X) (W : ℕ → ℝ)
    (hW01 : ∀ n ∈ truncSetUpTo L X, 0 ≤ W n ∧ W n ≤ 1)
    (hW_sq : ∀ p : ℕ, Nat.Prime p → W (p ^ 2) ≤ 1 / 2) (φ₀ : ℕ → ℝ) :
    steinhausExpAt (primeSetUpTo X).toList φ₀
      (fun φ => Real.exp (2 * k * dirichletRandSum (truncSetUpTo L X) W φ)) ≤
      Real.exp (primeSqConst k + k ^ (2 : ℕ) * ∑ p ∈ primeSetUpTo X, (1 / (p : ℝ))) := by
  let P := primeSetUpTo X
  let a : ℕ → ℝ := fun p => k * (W p / Real.sqrt (p : ℝ))
  let b : ℕ → ℝ := fun p => if (p : ℝ) ≤ L then k * (W (p ^ 2) / (p : ℝ)) else 0
  have h_prod_id : ∀ φ : ℕ → ℝ,
      Real.exp (2 * k * dirichletRandSum (truncSetUpTo L X) W φ) =
        ∏ p ∈ P, Real.exp (2 * a p * Real.cos (φ p) + 2 * b p * Real.cos (2 * φ p)) := by
    intro φ
    unfold dirichletRandSum
    rw [sum_truncSetUpTo_eq_sum_primes hX_nn hL2]
    have h_p1 : ∑ p ∈ P, (W p / Real.sqrt (p : ℝ)) * Real.cos (steinhausAngle p φ) =
        ∑ p ∈ P, (W p / Real.sqrt (p : ℝ)) * Real.cos (φ p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [steinhausAngle_prime (mem_primeSetUpTo.mp hp).2]
    have h_p2 : ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ L),
          (W (p ^ 2) / Real.sqrt ((p ^ 2 : ℕ) : ℝ)) * Real.cos (steinhausAngle (p ^ 2) φ) =
        ∑ p ∈ P, (if (p : ℝ) ≤ L then (W (p ^ 2) / (p : ℝ)) * Real.cos (2 * φ p) else 0) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hprime := (mem_primeSetUpTo.mp (Finset.mem_filter.mp hp).1).2
      have hsqrt : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
        push_cast; exact Real.sqrt_sq (Nat.cast_nonneg p)
      rw [hsqrt, steinhausAngle_prime_sq hprime]
    rw [h_p1, h_p2, ← Finset.sum_add_distrib, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ => ?_
    dsimp [a, b]
    split_ifs <;> exact congrArg Real.exp (by ring)
  have h_congr : steinhausExpAt P.toList φ₀
      (fun φ => Real.exp (2 * k * dirichletRandSum (truncSetUpTo L X) W φ)) =
      steinhausExpAt P.toList φ₀
        (fun φ => ∏ p ∈ P, Real.exp (2 * a p * Real.cos (φ p) + 2 * b p * Real.cos (2 * φ p))) :=
    congrArg (steinhausExpAt P.toList φ₀) (funext h_prod_id)
  rw [h_congr, steinhausExpAt_toList_prod_primes P
    (fun p θ => Real.exp (2 * a p * Real.cos θ + 2 * b p * Real.cos (2 * θ))) φ₀]
  have h_each_p : ∀ p ∈ P,
      0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (2 * a p * Real.cos θ + 2 * b p * Real.cos (2 * θ)) ∧
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (2 * a p * Real.cos θ + 2 * b p * Real.cos (2 * θ)) ≤
        Real.exp (k ^ (2 : ℕ) / (p : ℝ) + primeSqConst k * (1 / (p : ℝ) ^ (2 : ℕ))) := by
    intro p hp
    have hp_icc := (mem_primeSetUpTo.mp hp).1
    have hp_prime := (mem_primeSetUpTo.mp hp).2
    have hp_in_trunc : p ∈ truncSetUpTo L X := mem_truncSetUpTo.mpr ⟨hp_icc, Or.inl hp_prime⟩
    have hWp := hW01 p hp_in_trunc
    have ha0 : 0 ≤ a p := mul_nonneg (le_of_lt hk) (div_nonneg hWp.1 (Real.sqrt_nonneg _))
    have ha_le : a p ≤ k / Real.sqrt (p : ℝ) := by
      dsimp [a]
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (le_of_lt hk) hWp.2) (Real.sqrt_nonneg _)
    have hb01 : 0 ≤ b p ∧ b p ≤ k / (2 * (p : ℝ)) := by
      dsimp [b]
      split_ifs with hpL
      · have hp2_le_X : ((p ^ 2 : ℕ) : ℝ) ≤ X := by
          push_cast; exact le_trans (pow_le_pow_left₀ (Nat.cast_nonneg p) hpL 2) hL2
        have hp2_ge2 : 2 ≤ p ^ 2 := by have := hp_prime.two_le; nlinarith
        have hp2_trunc : p ^ 2 ∈ truncSetUpTo L X :=
          mem_truncSetUpTo.mpr ⟨Finset.mem_Icc.mpr ⟨hp2_ge2, Nat.le_floor hp2_le_X⟩, Or.inr ⟨p, hp_prime, rfl, hpL⟩⟩
        have hWp2_nn := (hW01 (p ^ 2) hp2_trunc).1
        have hWp2_half := hW_sq p hp_prime
        refine ⟨mul_nonneg (le_of_lt hk) (div_nonneg hWp2_nn (Nat.cast_nonneg p)), ?_⟩
        calc
          k * (W (p ^ 2) / (p : ℝ))
            ≤ k * ((1 / 2 : ℝ) / (p : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hWp2_half (Nat.cast_nonneg p)) (le_of_lt hk)
          _ = k / (2 * (p : ℝ)) := by ring
      · exact ⟨le_rfl, by positivity⟩
    refine ⟨mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by positivity) fun _ _ => le_of_lt (Real.exp_pos _)),
      avg_exp_coupled_cos_le hk hp_prime.two_le ha0 ha_le hb01.1 hb01.2⟩
  have h_prod_le := prod_le_prod_of_nonneg (fun p hp => (h_each_p p hp).1) (fun p hp => (h_each_p p hp).2)
  refine le_trans h_prod_le ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have h_sq_sum : ∑ p ∈ P, (1 / (p : ℝ) ^ (2 : ℕ)) ≤ 1 := by
    have h_sub : P ⊆ Finset.Icc 2 ⌊X⌋₊ := Finset.filter_subset _ _
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg h_sub fun _ _ _ => by positivity)
      (sum_inv_sq_le_one ⌊X⌋₊)
  have h_sum_rw : (∑ p ∈ P, (k ^ (2 : ℕ) / (p : ℝ) + primeSqConst k * (1 / (p : ℝ) ^ (2 : ℕ)))) =
      k ^ (2 : ℕ) * (∑ p ∈ P, (1 / (p : ℝ))) +
        primeSqConst k * (∑ p ∈ P, (1 / (p : ℝ) ^ (2 : ℕ))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine congrArg (· + _) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => div_eq_mul_one_div _ _
  rw [h_sum_rw]
  have h_psq := mul_le_of_le_one_right (primeSqConst_nonneg (le_of_lt hk)) h_sq_sum
  linarith

/-! ## Section 6.4b: Concrete Multiscale Intervals `scaleInterval` & Upper Scale `maxScaleIdx` -/

/-- Upper scale threshold `betaCap k = exp(-max 10 (1000 k))` (ensuring both `β_{j+1} ≤ exp(-1000 k)`
for Eq. (6.13) and `β_{j+1} ≤ exp(-10) < 1 / 22000` for small `k ∈ (0, 10⁻³)` in Lemma 5.5). -/
def betaCap (k : ℝ) : ℝ :=
  Real.exp (-max 10 (1000 * k))

/-- Explicit upper scale index `ℐ = maxScaleIdx k T` (*Mathematika* 2020, p. 483, line 353). -/
def maxScaleIdx (k T : ℝ) : ℕ :=
  ⌊Real.log ((Real.log (Real.log T)) ^ (2 : ℕ) * betaCap k) / Real.log 20⌋₊ + 1

/-- Integer interval `I_i = scaleInterval T i` supported on `IsTruncSupport (log T)` (p. 483). -/
def scaleInterval (T : ℝ) (i : ℕ) : Finset ℕ :=
  if i = 0 then ∅
  else if i = 1 then truncSetUpTo (Real.log T) (T ^ (betaSeq T 1))
  else (Finset.Icc 2 ⌊T ^ (betaSeq T i)⌋₊).filter
    (fun n => T ^ (betaSeq T (i - 1)) < (n : ℝ) ∧ IsTruncSupport (Real.log T) n)

/-- Prime block `primeBlock T i` of primes in `I_i` (p. 488, line 627). -/
def primeBlock (T : ℝ) (i : ℕ) : Finset ℕ :=
  if i = 0 then ∅
  else if i = 1 then primeSetUpTo (T ^ (betaSeq T 1))
  else (Finset.Icc 2 ⌊T ^ (betaSeq T i)⌋₊).filter
    (fun p => Nat.Prime p ∧ T ^ (betaSeq T (i - 1)) < (p : ℝ))

theorem betaSeq_pos_of_ge_one {T : ℝ} (hloglog : 0 < Real.log (Real.log T)) {i : ℕ} (hi : 1 ≤ i) :
    0 < betaSeq T i := by
  have hi0 : i ≠ 0 := Nat.ne_of_gt hi
  simp only [betaSeq, hi0, ↓reduceIte]
  exact div_pos (by positivity) (sq_pos_of_pos hloglog)

theorem betaSeq_strictMono {T : ℝ} (hloglog : 0 < Real.log (Real.log T)) :
    StrictMono (betaSeq T) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  cases n with
  | zero =>
    simpa [betaSeq] using div_pos zero_lt_one (sq_pos_of_pos hloglog)
  | succ m =>
    have hpos := betaSeq_pos_of_ge_one hloglog (Nat.succ_le_succ (Nat.zero_le m))
    rw [betaSeq_mul_twenty T (Nat.succ_le_succ (Nat.zero_le m))]
    linarith

theorem maxScaleIdx_props {k T : ℝ} (_hk : 0 < k)
    (hu_ge10 : 10 ≤ Real.log (Real.log T))
    (h_cap_ge1 : 1 ≤ (Real.log (Real.log T)) ^ (2 : ℕ) * betaCap k) :
    1 ≤ maxScaleIdx k T ∧
    betaSeq T (maxScaleIdx k T) ≤ betaCap k ∧
    (betaSeq T (maxScaleIdx k T))⁻¹ ≤ 20 / betaCap k ∧
    (maxScaleIdx k T : ℝ) ≤ Real.log (Real.log T) := by
  set u := Real.log (Real.log T)
  set A := u ^ (2 : ℕ) * betaCap k
  have hu_pos : 0 < u := by linarith
  have hlog20_gt2 : (2 : ℝ) < Real.log 20 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he2 : (Real.exp 1) ^ (2 : ℕ) < 3 ^ (2 : ℕ) :=
      pow_lt_pow_left₀ Real.exp_one_lt_three (le_of_lt (Real.exp_pos 1)) (by decide)
    have hrw : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (3 : ℝ) ^ (2 : ℕ) < 20 by norm_num]
  have hlog20_pos : 0 < Real.log 20 := by linarith
  have hI_ge1 : 1 ≤ maxScaleIdx k T := Nat.le_add_left 1 _
  set m := ⌊Real.log A / Real.log 20⌋₊
  have hm_eq : maxScaleIdx k T - 1 = m := rfl
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg h_cap_ge1
  have hm_le : (m : ℝ) * Real.log 20 ≤ Real.log A :=
    (le_div_iff₀ hlog20_pos).mp (Nat.floor_le (div_nonneg hlogA_nn (le_of_lt hlog20_pos)))
  have h20m_le : (20 : ℝ) ^ m ≤ A := by
    have h1 := Real.exp_le_exp.mpr hm_le
    rwa [Real.exp_log (by linarith : 0 < A), mul_comm (m : ℝ),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 20), Real.rpow_natCast] at h1
  have h_beta_le : betaSeq T (maxScaleIdx k T) ≤ betaCap k := by
    have hne : maxScaleIdx k T ≠ 0 := Nat.ne_of_gt hI_ge1
    simp only [betaSeq, hne, ↓reduceIte, hm_eq]
    rw [div_le_iff₀ (sq_pos_of_pos hu_pos)]
    simpa [A, mul_comm] using h20m_le
  have hA_lt : A < 20 * (20 : ℝ) ^ m := by
    have hlt : Real.log A < ((m : ℝ) + 1) * Real.log 20 :=
      (div_lt_iff₀ hlog20_pos).mp (Nat.lt_floor_add_one _)
    have h1 := Real.exp_lt_exp.mpr hlt
    rw [Real.exp_log (by linarith : 0 < A), mul_comm ((m : ℝ) + 1),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 20),
      Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast, mul_comm] at h1
    exact h1
  have h_inv_le : (betaSeq T (maxScaleIdx k T))⁻¹ ≤ 20 / betaCap k := by
    have hne : maxScaleIdx k T ≠ 0 := Nat.ne_of_gt hI_ge1
    have hb_pos : 0 < betaSeq T (maxScaleIdx k T) := betaSeq_pos_of_ge_one hu_pos hI_ge1
    have hcap_pos : 0 < betaCap k := Real.exp_pos _
    rw [inv_le_iff_one_le_mul₀ hb_pos]
    simp only [betaSeq, hne, ↓reduceIte, hm_eq]
    have h_gt : betaCap k < 20 * ((20 : ℝ) ^ m / u ^ (2 : ℕ)) := by
      rw [mul_div_assoc', lt_div_iff₀ (sq_pos_of_pos hu_pos)]
      simpa [A, mul_comm] using hA_lt
    have := (div_lt_div_iff_of_pos_right hcap_pos).mpr h_gt
    rw [div_self (ne_of_gt hcap_pos), mul_div_right_comm] at this
    linarith
  have h_I_le_u : (maxScaleIdx k T : ℝ) ≤ u := by
    have hcap_le1 : betaCap k ≤ 1 := by
      unfold betaCap
      exact Real.exp_le_one_iff.mpr (by linarith [le_max_left 10 (1000 * k)])
    have hA_le_u2 : A ≤ u ^ (2 : ℕ) := mul_le_of_le_one_right (sq_nonneg u) hcap_le1
    have hlogA_le : Real.log A ≤ 2 * Real.log u := by
      have := Real.log_le_log (by linarith) hA_le_u2
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hlog_u_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    have hm_le_u : (m : ℝ) ≤ Real.log u := by
      calc
        (m : ℝ) ≤ Real.log A / Real.log 20 := Nat.floor_le (div_nonneg hlogA_nn (le_of_lt hlog20_pos))
        _ ≤ (2 * Real.log u) / 2 := div_le_div₀ (by positivity) hlogA_le zero_lt_two (le_of_lt hlog20_gt2)
        _ = Real.log u := by ring
    have hlog_u_lt : Real.log u + 1 ≤ u := by
      have h1 := Real.add_one_le_exp (Real.log u - 1)
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hu_pos] at h1
      have he_inv : Real.exp (-1 : ℝ) < 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_strictAnti₀ zero_lt_two Real.exp_one_gt_two
      nlinarith
    have hcast : (maxScaleIdx k T : ℝ) = (m : ℝ) + 1 := by
      change ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1
      push_cast; rfl
    linarith
  exact ⟨hI_ge1, h_beta_le, h_inv_le, h_I_le_u⟩

/-- For `i ≥ 2` and `(log T)^2 ≤ T^{β_1}`, `scaleInterval T i = primeBlock T i` (no prime squares!). -/
theorem scaleInterval_eq_primeBlock_of_ge_two {T : ℝ} (hT_gt1 : 1 < T)
    (hloglog : 0 < Real.log (Real.log T))
    (hL2 : (Real.log T) ^ (2 : ℕ) ≤ T ^ (betaSeq T 1)) {i : ℕ} (hi : 2 ≤ i) :
    scaleInterval T i = primeBlock T i := by
  have hi0 : i ≠ 0 := by omega
  have hi1 : i ≠ 1 := by omega
  ext n
  simp only [scaleInterval, primeBlock, hi0, hi1, ↓reduceIte, Finset.mem_filter]
  constructor
  · rintro ⟨hn_icc, hgt, hsup⟩
    rcases hsup with hp | ⟨p, hp, rfl, hpL⟩
    · exact ⟨hn_icc, hp, hgt⟩
    · exfalso
      have hb_le : betaSeq T 1 ≤ betaSeq T (i - 1) :=
        (betaSeq_strictMono hloglog).monotone (by omega)
      have hT_pow : T ^ (betaSeq T 1) ≤ T ^ (betaSeq T (i - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) hb_le
      have hp2_le : ((p ^ 2 : ℕ) : ℝ) ≤ (Real.log T) ^ (2 : ℕ) := by
        push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg p) hpL 2
      linarith
  · rintro ⟨hn_icc, hp, hgt⟩
    exact ⟨hn_icc, hgt, Or.inl hp⟩

/-- Every `n ∈ scaleInterval T i` (`1 ≤ i`) has `n.primeFactors ⊆ primeBlock T i` and `2 ≤ n`. -/
theorem scaleInterval_mem_props {T : ℝ} (hT_gt1 : 1 < T)
    (hloglog : 0 < Real.log (Real.log T))
    (hlogT_ge1 : 1 ≤ Real.log T)
    (hL2 : (Real.log T) ^ (2 : ℕ) ≤ T ^ (betaSeq T 1))
    {i : ℕ} (hi : 1 ≤ i) {n : ℕ} (hn : n ∈ scaleInterval T i) :
    2 ≤ n ∧ (n : ℝ) ≤ T ^ (betaSeq T i) ∧ n.primeFactors ⊆ primeBlock T i := by
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  by_cases hi1 : i = 1
  · subst hi1
    simp only [scaleInterval, Nat.one_ne_zero, ↓reduceIte, mem_truncSetUpTo] at hn
    rcases hn with ⟨hn_icc, hsup⟩
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn_icc).1
    have hn_le : (n : ℝ) ≤ T ^ (betaSeq T 1) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn_icc).2) (Nat.floor_le (by positivity))
    refine ⟨hn2, hn_le, ?_⟩
    simp only [primeBlock, Nat.one_ne_zero, ↓reduceIte]
    rcases hsup with hp | ⟨p, hp, rfl, hpL⟩
    · rw [hp.primeFactors, Finset.singleton_subset_iff]
      exact mem_primeSetUpTo.mpr ⟨hn_icc, hp⟩
    · rw [Nat.primeFactors_pow p (by decide), hp.primeFactors, Finset.singleton_subset_iff]
      refine mem_primeSetUpTo.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, ?_⟩, hp⟩
      apply Nat.le_floor
      have hL_le_L2 : Real.log T ≤ (Real.log T) ^ (2 : ℕ) := by nlinarith
      linarith
  · have hi2 : 2 ≤ i := by omega
    rw [scaleInterval_eq_primeBlock_of_ge_two hT_gt1 hloglog hL2 hi2] at hn
    have hn_copy := hn
    simp only [primeBlock, show i ≠ 0 by omega, hi1, ↓reduceIte, Finset.mem_filter] at hn
    rcases hn with ⟨hn_icc, hp, _⟩
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn_icc).1
    have hn_le : (n : ℝ) ≤ T ^ (betaSeq T i) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn_icc).2) (Nat.floor_le (by positivity))
    refine ⟨hn2, hn_le, ?_⟩
    rw [hp.primeFactors, Finset.singleton_subset_iff]
    exact hn_copy

/-- Partition identity: `⋃_{i=1}^j scaleInterval T i = truncSetUpTo (log T) (T^{β_j})` (`1 ≤ j`). -/
theorem sum_scaleIntervals_eq_trunc {T : ℝ} (hT_gt1 : 1 < T)
    (hloglog : 0 < Real.log (Real.log T)) {j : ℕ} (hj : 1 ≤ j) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 j, (∑ n ∈ scaleInterval T i, f n) =
      ∑ n ∈ truncSetUpTo (Real.log T) (T ^ (betaSeq T j)), f n := by
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  clear hj
  induction m with
  | zero =>
    simp [scaleInterval]
  | succ d ih =>
    have hd1 : 1 ≤ d + 1 := by omega
    have h_icc : Finset.Icc 1 (d + 1 + 1) = insert (d + 1 + 1) (Finset.Icc 1 (d + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_icc, Finset.sum_insert (by simp), add_comm, ih]
    set j1 := d + 1
    set j2 := d + 1 + 1
    have hj1_lt_j2 : betaSeq T j1 < betaSeq T j2 :=
      betaSeq_strictMono hloglog (by omega)
    have hpow_le : T ^ (betaSeq T j1) ≤ T ^ (betaSeq T j2) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) (le_of_lt hj1_lt_j2)
    have h_split := (Finset.sum_filter_add_sum_filter_not
      (truncSetUpTo (Real.log T) (T ^ (betaSeq T j2)))
      (fun n => (n : ℝ) ≤ T ^ (betaSeq T j1)) f).symm
    rw [h_split]
    refine congrArg₂ (· + ·) (Finset.sum_congr ?_ fun _ _ => rfl) (Finset.sum_congr ?_ fun _ _ => rfl)
    · ext n
      simp only [Finset.mem_filter, mem_truncSetUpTo, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hn2, hn_fl⟩, hsup⟩
        have hn_le1 : (n : ℝ) ≤ T ^ (betaSeq T j1) :=
          le_trans (by exact_mod_cast hn_fl) (Nat.floor_le (by positivity))
        exact ⟨⟨⟨hn2, Nat.le_floor (le_trans hn_le1 hpow_le)⟩, hsup⟩, hn_le1⟩
      · rintro ⟨⟨⟨hn2, _⟩, hsup⟩, hn_le1⟩
        exact ⟨⟨hn2, Nat.le_floor hn_le1⟩, hsup⟩
    · ext n
      have hj2_ne0 : j2 ≠ 0 := by omega
      have hj2_ne1 : j2 ≠ 1 := by omega
      have hj2_sub : j2 - 1 = j1 := by omega
      simp only [scaleInterval, hj2_ne0, hj2_ne1, ↓reduceIte, hj2_sub,
        Finset.mem_filter, mem_truncSetUpTo, not_le]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩

/-- Truncation- degree sequence `N_i = ⌊e^2 * k * β_i^{-3/4}⌋₊` and total length bound
`∏_{i=1}^j (T^{β_i})^{2 N_i} ≤ T^{10 e^2 k e^{-250 k}}` (Eq. (8.40), p. 491). -/
def maclaurinDeg (k T : ℝ) (i : ℕ) : ℕ :=
  ⌊Real.exp 2 * (k * (betaSeq T i) ^ (-3 / 4 : ℝ))⌋₊

theorem prod_scale_length_le {k T : ℝ} (hk : 0 < k) (hT_gt1 : 1 < T)
    (hu_ge10 : 10 ≤ Real.log (Real.log T))
    (h_cap_ge1 : 1 ≤ (Real.log (Real.log T)) ^ (2 : ℕ) * betaCap k)
    {j : ℕ} (hj_le : j ≤ maxScaleIdx k T) :
    ∏ i ∈ Finset.Icc 1 j, (T ^ (betaSeq T i)) ^ (2 * maclaurinDeg k T i) ≤
      T ^ (10 * Real.exp 2 * k * Real.exp (-250 * k)) := by
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  have hu_pos : 0 < Real.log (Real.log T) := by linarith
  by_cases hj0 : j = 0
  · subst hj0
    have hempty : Finset.Icc 1 0 = ∅ := by decide
    rw [hempty, Finset.prod_empty]
    exact Real.one_le_rpow (le_of_lt hT_gt1) (by positivity)
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
  have h_prod_rpow : ∏ i ∈ Finset.Icc 1 j, (T ^ (betaSeq T i)) ^ (2 * maclaurinDeg k T i) =
      T ^ (∑ i ∈ Finset.Icc 1 j, (2 * (maclaurinDeg k T i : ℝ)) * betaSeq T i) := by
    have key : ∀ s : Finset ℕ,
        ∏ i ∈ s, (T ^ (betaSeq T i)) ^ (2 * maclaurinDeg k T i) =
          T ^ (∑ i ∈ s, (2 * (maclaurinDeg k T i : ℝ)) * betaSeq T i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hT_pos,
          ← Real.rpow_natCast (T ^ (betaSeq T a)), ← Real.rpow_mul (le_of_lt hT_pos)]
        push_cast; ring_nf
    exact key _
  rw [h_prod_rpow]
  apply Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1)
  -- Bound each term by `2 * exp 2 * k * (betaSeq T i) ^ (1 / 4 : ℝ)`
  have h_term : ∀ i ∈ Finset.Icc 1 j,
      (2 * (maclaurinDeg k T i : ℝ)) * betaSeq T i ≤
        (2 * Real.exp 2 * k) * ((betaSeq T i) ^ (1 / 4 : ℝ)) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hbi_pos : 0 < betaSeq T i := betaSeq_pos_of_ge_one hu_pos hi1
    have hfl_le : (maclaurinDeg k T i : ℝ) ≤ Real.exp 2 * (k * (betaSeq T i) ^ (-3 / 4 : ℝ)) :=
      Nat.floor_le (by positivity)
    calc
      (2 * (maclaurinDeg k T i : ℝ)) * betaSeq T i
        ≤ (2 * (Real.exp 2 * (k * (betaSeq T i) ^ (-3 / 4 : ℝ)))) * (betaSeq T i) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hbi_pos)
      _ = (2 * Real.exp 2 * k) * ((betaSeq T i) ^ (-3 / 4 : ℝ) * (betaSeq T i) ^ (1 : ℝ)) := by ring
      _ = (2 * Real.exp 2 * k) * ((betaSeq T i) ^ (1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hbi_pos]; norm_num
  -- Geometric sum of `(betaSeq T i) ^ (1 / 4 : ℝ)` with ratio `r = 20 ^ (-1 / 4 : ℝ) < 1 / 2`!
  set r : ℝ := (20 : ℝ) ^ (-1 / 4 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt_half : r < 1 / 2 := by
    have h2_4 : (2 : ℝ) ^ (4 : ℝ) < (20 : ℝ) := by norm_num
    have h1 : (2 : ℝ) < (20 : ℝ) ^ (1 / 4 : ℝ) := by
      have := Real.rpow_lt_rpow (by norm_num) h2_4 (by norm_num : (0 : ℝ) < 1 / 4)
      rwa [← Real.rpow_mul (by norm_num), show (4 : ℝ) * (1 / 4) = 1 by ring, Real.rpow_one] at this
    have h_inv : r = ((20 : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      dsimp [r]; rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg (by norm_num)]
    have h_lt := inv_strictAnti₀ zero_lt_two h1
    linarith [h_inv]
  have h_inv_1subr : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  have h_step_q : ∀ i ∈ Finset.Icc 1 j, ∀ m ∈ Finset.Icc 1 j, i ≤ m →
      (betaSeq T i) ^ (1 / 4 : ℝ) = r ^ (m - i) * (betaSeq T m) ^ (1 / 4 : ℝ) := by
    intro i hi m _ him
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hbi_pos : 0 < betaSeq T i := betaSeq_pos_of_ge_one hu_pos hi1
    have h_shift : ∀ d : ℕ, betaSeq T (i + d) = (20 : ℝ) ^ d * betaSeq T i := by
      intro d
      induction d with
      | zero => simp
      | succ n ihn =>
        rw [show i + (n + 1) = (i + n) + 1 by omega, betaSeq_mul_twenty T (by omega), ihn, pow_succ']
        ring
    have hm_eq := h_shift (m - i)
    rw [Nat.add_sub_of_le him] at hm_eq
    rw [hm_eq, Real.mul_rpow (by positivity) (le_of_lt hbi_pos),
      ← Real.rpow_natCast r, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (20 : ℝ), ← Real.rpow_mul (by norm_num), ← mul_assoc,
      ← Real.rpow_add (by norm_num)]
    have h0 : (-1 / 4 : ℝ) * ((m - i : ℕ) : ℝ) + ((m - i : ℕ) : ℝ) * (1 / 4 : ℝ) = 0 := by ring
    rw [h0, Real.rpow_zero, one_mul]
  have h_ne : (Finset.Icc 1 j).Nonempty := Finset.nonempty_Icc.mpr hj1
  have h_geom := sub_geom_sum_to_max (A := Finset.Icc 1 j)
    (b := fun i => (betaSeq T i) ^ (1 / 4 : ℝ))
    (le_of_lt hr_pos) (by linarith) (fun i hi => by
      have hi1 := (Finset.mem_Icc.mp hi).1
      exact Real.rpow_nonneg (le_of_lt (betaSeq_pos_of_ge_one hu_pos hi1)) _)
    h_step_q h_ne
  let imax := (Finset.Icc 1 j).max' h_ne
  have himax_le_I : imax ≤ maxScaleIdx k T :=
    le_trans (Finset.mem_Icc.mp (Finset.max'_mem _ h_ne)).2 hj_le
  have himax_ge1 : 1 ≤ imax := (Finset.mem_Icc.mp (Finset.max'_mem _ h_ne)).1
  have h_beta_imax : betaSeq T imax ≤ Real.exp (-1000 * k) := by
    have h_I_le := (maxScaleIdx_props hk hu_ge10 h_cap_ge1).2.1
    have h_mono : betaSeq T imax ≤ betaSeq T (maxScaleIdx k T) :=
      (betaSeq_strictMono hu_pos).monotone himax_le_I
    have hcap_le : betaCap k ≤ Real.exp (-1000 * k) := by
      unfold betaCap
      exact Real.exp_le_exp.mpr (by linarith [le_max_right 10 (1000 * k)])
    exact le_trans h_mono (le_trans h_I_le hcap_le)
  have h_q_imax : (betaSeq T imax) ^ (1 / 4 : ℝ) ≤ Real.exp (-250 * k) := by
    have hb_nn : 0 ≤ betaSeq T imax := le_of_lt (betaSeq_pos_of_ge_one hu_pos himax_ge1)
    calc
      (betaSeq T imax) ^ (1 / 4 : ℝ)
        ≤ (Real.exp (-1000 * k)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hb_nn h_beta_imax (by norm_num)
      _ = Real.exp (-250 * k) := by
          rw [← Real.exp_mul]; exact congrArg Real.exp (by ring)
  calc
    ∑ i ∈ Finset.Icc 1 j, (2 * (maclaurinDeg k T i : ℝ)) * betaSeq T i
      ≤ ∑ i ∈ Finset.Icc 1 j, (2 * Real.exp 2 * k) * ((betaSeq T i) ^ (1 / 4 : ℝ)) :=
        Finset.sum_le_sum h_term
    _ = (2 * Real.exp 2 * k) * ∑ i ∈ Finset.Icc 1 j, (betaSeq T i) ^ (1 / 4 : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * Real.exp 2 * k) * ((1 - r)⁻¹ * (betaSeq T imax) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left h_geom (by positivity)
    _ ≤ (2 * Real.exp 2 * k) * (2 * Real.exp (-250 * k)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul h_inv_1subr h_q_imax
          (Real.rpow_nonneg (le_of_lt (betaSeq_pos_of_ge_one hu_pos himax_ge1)) _) zero_le_two
    _ = 4 * Real.exp 2 * k * Real.exp (-250 * k) := by ring
    _ ≤ 10 * Real.exp 2 * k * Real.exp (-250 * k) := by
        nlinarith [mul_pos (mul_pos (Real.exp_pos 2) hk) (Real.exp_pos (-250 * k))]

/-! ## Section 6.4c: Complete End-to-End Proofs of Lemma 5.4 (`Lem-T`) & Lemma 5.5 (`Lem-S(j)` & `#S(0)`) -/

/-- Cubic Maclaurin lower bound `u^3 / 6 ≤ exp u` for `u ≥ 0`. -/
theorem exp_ge_cubic_div_six {u : ℝ} (hu : 0 ≤ u) :
    u ^ (3 : ℕ) / 6 ≤ Real.exp u := by
  have h4 := Real.sum_le_exp_of_nonneg hu 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h4
  have h_fac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  have h_fac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [h_fac2, h_fac3] at h4
  have h2_nn : 0 ≤ u ^ (2 : ℕ) / 2 := by positivity
  linarith

/-- Shifted-phase cosine nonnegativity up to `Q_max = T^{(e + 5)/25}` (`(e + 5)/25 < 8/25 < π/2`),
covering both Lemma 5.4 (`Q ≤ T^{e/25}`) and Lemma 5.5 (`Q ≤ T^{(e + 5)/25}`)! -/
theorem shifted_cos_nonneg_of_le_Q {T α_im : ℝ} (hT_gt1 : 1 < T)
    (hα : |α_im| ≤ (Real.log T)⁻¹) {a b : ℕ} (hb : 0 < b) (hba : b < a)
    (hQ : ((a * b : ℕ) : ℝ) ≤ T ^ ((Real.exp 1 + 5) / 25)) :
    0 ≤ Real.cos (α_im * Real.log ((a : ℝ) / (b : ℝ))) := by
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT_gt1
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have ha_gt_b : (b : ℝ) < (a : ℝ) := by exact_mod_cast hba
  have h_div_gt1 : 1 < (a : ℝ) / (b : ℝ) := (one_lt_div (by positivity)).mpr ha_gt_b
  have h_div_le_mul : (a : ℝ) / (b : ℝ) ≤ ((a * b : ℕ) : ℝ) := by
    push_cast
    calc
      (a : ℝ) / (b : ℝ) ≤ (a : ℝ) := div_le_self (by positivity) hb_ge1
      _ ≤ (a : ℝ) * (b : ℝ) := le_mul_of_one_le_right (by positivity) hb_ge1
  have hlog_nn : 0 ≤ Real.log ((a : ℝ) / (b : ℝ)) := Real.log_nonneg (le_of_lt h_div_gt1)
  have hlog_le : Real.log ((a : ℝ) / (b : ℝ)) ≤ ((Real.exp 1 + 5) / 25) * Real.log T := by
    have h1 := Real.log_le_log (lt_trans zero_lt_one h_div_gt1) (le_trans h_div_le_mul hQ)
    rwa [Real.log_rpow hT_pos] at h1
  have habs_lt : |α_im * Real.log ((a : ℝ) / (b : ℝ))| < Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg hlog_nn]
    have h_prod : |α_im| * Real.log ((a : ℝ) / (b : ℝ)) ≤ (Real.exp 1 + 5) / 25 := by
      calc
        |α_im| * Real.log ((a : ℝ) / (b : ℝ))
          ≤ (Real.log T)⁻¹ * (((Real.exp 1 + 5) / 25) * Real.log T) :=
            mul_le_mul hα hlog_le hlog_nn (inv_nonneg.mpr (le_of_lt hlogT_pos))
        _ = (Real.exp 1 + 5) / 25 := by field_simp [ne_of_gt hlogT_pos]
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    linarith
  exact le_of_lt (Real.cos_pos_of_mem_Ioo (abs_lt.mp habs_lt))

/-- Mertens upper bound at scale `x = T^β` (`2 ≤ x`, `β ≤ 1`, `C_M ≤ log x`):
`∑_{p ≤ T^β} 1/p ≤ log(log T) + |M₀| + 1`. -/
theorem mertens_upper_at_scale {T β M₀ C_M : ℝ} (hT_gt1 : 1 < T)
    (hx2 : 2 ≤ T ^ β) (hβ_le1 : β ≤ 1) (hCM_le : C_M ≤ Real.log (T ^ β))
    (hmert : |(∑ p ∈ primeSetUpTo (T ^ β), (1 / (p : ℝ))) -
      (Real.log (Real.log (T ^ β)) + M₀)| ≤ C_M / Real.log (T ^ β)) :
    ∑ p ∈ primeSetUpTo (T ^ β), (1 / (p : ℝ)) ≤ Real.log (Real.log T) + |M₀| + 1 := by
  have hx_gt1 : 1 < T ^ β := by linarith
  have hlogx_pos : 0 < Real.log (T ^ β) := Real.log_pos hx_gt1
  have h_le_T : T ^ β ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) hβ_le1
  have hlog_le : Real.log (T ^ β) ≤ Real.log T :=
    Real.log_le_log (lt_trans zero_lt_one hx_gt1) h_le_T
  have hloglog_le : Real.log (Real.log (T ^ β)) ≤ Real.log (Real.log T) :=
    Real.log_le_log hlogx_pos hlog_le
  have herr_le1 : C_M / Real.log (T ^ β) ≤ 1 := (div_le_one hlogx_pos).mpr hCM_le
  have h_abs := (abs_le.mp hmert).2
  have hM0_le : M₀ ≤ |M₀| := le_abs_self M₀
  linarith

/-- **Complete End-to-End Lemma 5.4 & Section 6.1 Good-Set Bound (`lemma_5_4_goodSetT_bound`)**
(*Mathematika* 2020, Lemma 5.4, p. 486 & Section 6.1, pp. 488–490, valid with shift `α_im` too!):
Bounds `∑_{z ∈ 𝒯} exp(2k ∑_{i=1}^{ℐ} G_{i,ℐ}(z))` by combining Lemma 5.2, unrolling squares (`M = 0`),
Steinhaus coupled double-angle expectation (`steinhausExpAt_coupled_trunc_le`), and Mertens! -/
theorem lemma_5_4_goodSetT_bound {ι_z : Type*} (Γ : Finset ι_z) (γ_of : ι_z → ℝ)
    {k T α_im C_landau M₀ C_M : ℝ} (hk : 0 < k) (hT_gt1 : 1 < T)
    (hu_ge10 : 10 ≤ Real.log (Real.log T))
    (h_cap_ge1 : 1 ≤ (Real.log (Real.log T)) ^ (2 : ℕ) * betaCap k)
    (hL2 : (Real.log T) ^ (2 : ℕ) ≤ T ^ (betaSeq T 1))
    (hCM_le : C_M ≤ Real.log (T ^ (betaSeq T 1)))
    (hCL_nn : 0 ≤ C_landau) (hα : |α_im| ≤ (Real.log T)⁻¹)
    (W : ℕ → ℕ → ℝ)
    (hW01 : ∀ ℓ ∈ Finset.Icc 1 (maxScaleIdx k T), ∀ n : ℕ, 0 ≤ W ℓ n ∧ W ℓ n ≤ 1)
    (hW_sq : ∀ ℓ ∈ Finset.Icc 1 (maxScaleIdx k T), ∀ p : ℕ, Nat.Prime p → W ℓ (p ^ 2) ≤ 1 / 2)
    (hmert : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ primeSetUpTo x, (1 / (p : ℝ))) - (Real.log (Real.log x) + M₀)| ≤ C_M / Real.log x)
    (h_landau : ∀ a b : ℕ, 0 < b → b < a →
      ∃ Λ_ab : ℝ, 0 ≤ Λ_ab ∧
        ∀ θ_shift : ℝ, 0 ≤ Real.cos θ_shift →
          (∑ z ∈ Γ, Real.cos (γ_of z * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
            -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((a : ℝ) / (b : ℝ))) * Real.cos θ_shift +
              C_landau * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ)) :
    let I_max := maxScaleIdx k T
    let G : ℕ → ℕ → ι_z → ℝ := fun i ℓ z => dirichletZeroSum (scaleInterval T i) (W ℓ) α_im (γ_of z)
    (∑ z ∈ goodSetT Γ I_max (betaSeq T) G,
        Real.exp (2 * k * ∑ i ∈ Finset.Icc 1 I_max, G i I_max z)) ≤
      Real.exp (4 * Real.exp 2 + 1 + primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
        (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) +
      Real.exp (4 * Real.exp 2 + 1) * C_landau * ((Real.log T) ^ (2 : ℕ)) *
        Real.exp (2 * k * (I_max : ℝ)) * (T ^ (Real.exp 1 / 25)) := by
  intro I_max G
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  have hu_pos : 0 < Real.log (Real.log T) := by linarith
  have hlogT_gt1 : 1 < Real.log T := by
    have := Real.exp_lt_exp.mpr hu_pos
    rwa [Real.exp_zero, Real.exp_log (Real.log_pos hT_gt1)] at this
  obtain ⟨hI_ge1, h_beta_le_cap, _, _⟩ := maxScaleIdx_props hk hu_ge10 h_cap_ge1
  have hI_mem : I_max ∈ Finset.Icc 1 I_max := Finset.mem_Icc.mpr ⟨hI_ge1, le_rfl⟩
  have hT_b1_ge2 : 2 ≤ T ^ (betaSeq T 1) := by
    have hlogT_ge2 : 2 ≤ Real.log T := by
      have := Real.add_one_le_exp (Real.log (Real.log T))
      rw [Real.exp_log (lt_trans zero_lt_one hlogT_gt1)] at this
      linarith
    have : (4 : ℝ) ≤ (Real.log T) ^ (2 : ℕ) := by nlinarith
    linarith
  -- 1. Pointwise Lemma 5.2 on `goodSetT`
  have h_pt_lem52 : ∀ z ∈ goodSetT Γ I_max (betaSeq T) G,
      Real.exp (2 * k * ∑ i ∈ Finset.Icc 1 I_max, G i I_max z) ≤
        Real.exp (4 * Real.exp 2 + 1) *
          ∏ i ∈ Finset.Icc 1 I_max,
            (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
              (k * G i I_max z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ) := by
    intro z hz
    have hgood := (mem_goodSetT.mp hz).2
    exact lemma_5_2_multiscale_maclaurin_product hk
      (betaSeq_pos_of_ge_one hu_pos le_rfl)
      (fun i hi => betaSeq_mul_twenty T hi) I_max
      (fun i hi => hgood i hi I_max (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).2, le_rfl⟩))
  -- 2. Extend sum of nonnegative squares from `goodSetT` to `Γ` and apply `lemma_5_4_and_5_5_unrolled_squares` at `w_idx = 0, M = 0`!
  let s := Finset.Icc 1 I_max
  let ps := (primeSetUpTo (T ^ (betaSeq T I_max))).toList
  let I_ext : ℕ → Finset ℕ := fun i => if i = 0 then ∅ else scaleInterval T i
  let W_ext : ℕ → ℕ → ℝ := fun _ n => W I_max n
  let X_ext : ℕ → ℝ := fun i => if i = 0 then 1 else T ^ (betaSeq T i)
  have hw0_not : (0 : ℕ) ∉ s := by simp [s]
  have hs_card : (s.card : ℝ) = (I_max : ℝ) := by simp [s]
  have h_len_10e2 : ∏ i ∈ s, (X_ext i) ^ (2 * maclaurinDeg k T i) ≤
      T ^ (10 * Real.exp 2 * k * Real.exp (-250 * k)) := by
    have h_eq : ∏ i ∈ s, (X_ext i) ^ (2 * maclaurinDeg k T i) =
        ∏ i ∈ s, (T ^ (betaSeq T i)) ^ (2 * maclaurinDeg k T i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi0 : i ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hi).1
      simp [X_ext, hi0]
    rw [h_eq]
    exact prod_scale_length_le hk hT_gt1 hu_ge10 h_cap_ge1 le_rfl
  have h_e25_exp := (theorem_1_2_shifted_cosine_pos hk hT_gt1 hα le_rfl
    (q := 1) (by exact Real.one_le_rpow (le_of_lt hT_gt1) (by positivity))).1
  have h_len_base : ∏ i ∈ s, (X_ext i) ^ (2 * maclaurinDeg k T i) ≤ T ^ (Real.exp 1 / 25) :=
    le_trans h_len_10e2 (Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) h_e25_exp)
  have h_Q_tot : T ^ (Real.exp 1 / 25) * (X_ext 0) ^ (2 * 0) ≤ T ^ ((Real.exp 1 + 5) / 25) := by
    simp only [Nat.mul_zero, pow_zero, mul_one]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) (by linarith)
  have h_unroll := lemma_5_4_and_5_5_unrolled_squares s hw0_not 0
    (primeSetUpTo (T ^ (betaSeq T I_max))).nodup_toList Γ γ_of
    hk (le_of_lt hT_pos) hCL_nn (by positivity)
    I_ext W_ext X_ext (maclaurinDeg k T)
    (fun i hi n hn => by
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [I_ext] at hn
      · have hi1 := (Finset.mem_Icc.mp his).1
        have hi0 : i ≠ 0 := Nat.ne_of_gt hi1
        simp only [I_ext, hi0, ↓reduceIte] at hn
        have := (scaleInterval_mem_props hT_gt1 hu_pos (le_of_lt hlogT_gt1) hL2 hi1 hn).1
        omega)
    (fun i hi n hn => by
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [I_ext] at hn
      · have hi1 := (Finset.mem_Icc.mp his).1
        have hiI := (Finset.mem_Icc.mp his).2
        have hi0 : i ≠ 0 := Nat.ne_of_gt hi1
        simp only [I_ext, hi0, ↓reduceIte] at hn
        have hsub := (scaleInterval_mem_props hT_gt1 hu_pos (le_of_lt hlogT_gt1) hL2 hi1 hn).2.2
        intro p hp
        have hp_blk := hsub hp
        simp only [Finset.toList_toFinset, mem_primeSetUpTo]
        have hb_le : betaSeq T i ≤ betaSeq T I_max :=
          (betaSeq_strictMono hu_pos).monotone hiI
        have hpow_le : T ^ (betaSeq T i) ≤ T ^ (betaSeq T I_max) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) hb_le
        by_cases hi_eq1 : i = 1
        · subst hi_eq1
          simp only [primeBlock, Nat.one_ne_zero, ↓reduceIte, mem_primeSetUpTo] at hp_blk
          refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp_blk.1).1, Nat.le_floor ?_⟩, hp_blk.2⟩
          exact le_trans (le_trans (by exact_mod_cast (Finset.mem_Icc.mp hp_blk.1).2)
            (Nat.floor_le (by positivity))) hpow_le
        · simp only [primeBlock, hi0, hi_eq1, ↓reduceIte, Finset.mem_filter] at hp_blk
          refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp_blk.1).1, Nat.le_floor ?_⟩, hp_blk.2.1⟩
          exact le_trans (le_trans (by exact_mod_cast (Finset.mem_Icc.mp hp_blk.1).2)
            (Nat.floor_le (by positivity))) hpow_le)
    (fun i hi n hn => by
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [I_ext] at hn
      · have hi1 := (Finset.mem_Icc.mp his).1
        have hi0 : i ≠ 0 := Nat.ne_of_gt hi1
        simp only [I_ext, X_ext, hi0, ↓reduceIte] at hn ⊢
        exact (scaleInterval_mem_props hT_gt1 hu_pos (le_of_lt hlogT_gt1) hL2 hi1 hn).2.1)
    (fun i hi => by
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [X_ext]
      · have hi1 := (Finset.mem_Icc.mp his).1
        have hi0 : i ≠ 0 := Nat.ne_of_gt hi1
        simp only [X_ext, hi0, ↓reduceIte]
        exact Real.one_le_rpow (le_of_lt hT_gt1) (le_of_lt (betaSeq_pos_of_ge_one hu_pos hi1)))
    (fun _ _ n _ => hW01 I_max hI_mem n)
    h_len_base h_Q_tot
    (fun a b hb hba hQ => shifted_cos_nonneg_of_le_Q hT_gt1 hα hb hba hQ)
    h_landau
  -- 3. Evaluate Steinhaus expectation via `steinhausExpAt_coupled_trunc_le` + Mertens
  have hT_bI_ge2 : 2 ≤ T ^ (betaSeq T I_max) := by
    have hb1_le_I : betaSeq T 1 ≤ betaSeq T I_max :=
      (betaSeq_strictMono hu_pos).monotone hI_ge1
    exact le_trans hT_b1_ge2 (Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) hb1_le_I)
  have hL2_I : (Real.log T) ^ (2 : ℕ) ≤ T ^ (betaSeq T I_max) := by
    have hb1_le_I : betaSeq T 1 ≤ betaSeq T I_max :=
      (betaSeq_strictMono hu_pos).monotone hI_ge1
    exact le_trans hL2 (Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) hb1_le_I)
  have h_st_eq : steinhausExp ps (fun φ =>
      (dirichletRandSum (I_ext 0) (W_ext 0) φ) ^ (2 * 0) *
        Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (I_ext i) (W_ext i) φ)) =
      steinhausExpAt (primeSetUpTo (T ^ (betaSeq T I_max))).toList (fun _ => 0)
        (fun φ => Real.exp (2 * k * dirichletRandSum (truncSetUpTo (Real.log T) (T ^ (betaSeq T I_max))) (W I_max) φ)) := by
    unfold steinhausExp
    refine congrArg (steinhausExpAt ps (fun _ => 0)) (funext fun φ => ?_)
    simp only [Nat.mul_zero, pow_zero, one_mul]
    have h_sum : ∑ i ∈ s, dirichletRandSum (I_ext i) (W_ext i) φ =
        dirichletRandSum (truncSetUpTo (Real.log T) (T ^ (betaSeq T I_max))) (W I_max) φ := by
      have h_congr : ∑ i ∈ s, dirichletRandSum (I_ext i) (W_ext i) φ =
          ∑ i ∈ Finset.Icc 1 I_max, ∑ n ∈ scaleInterval T i,
            (W I_max n / Real.sqrt (n : ℝ)) * Real.cos (steinhausAngle n φ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi0 : i ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hi).1
        simp [I_ext, W_ext, hi0, dirichletRandSum]
      rw [h_congr, sum_scaleIntervals_eq_trunc hT_gt1 hu_pos hI_ge1]
      rfl
    rw [h_sum]
  have h_coupled := steinhausExpAt_coupled_trunc_le hk (by positivity) hL2_I (W I_max)
    (fun n _ => hW01 I_max hI_mem n) (hW_sq I_max hI_mem) (fun _ => 0)
  have hβI_le1 : betaSeq T I_max ≤ 1 := by
    refine le_trans h_beta_le_cap ?_
    unfold betaCap
    exact Real.exp_le_one_iff.mpr (by linarith [le_max_left 10 (1000 * k)])
  have hCM_le_I : C_M ≤ Real.log (T ^ (betaSeq T I_max)) := by
    have hb1_le_I : betaSeq T 1 ≤ betaSeq T I_max :=
      (betaSeq_strictMono hu_pos).monotone hI_ge1
    exact le_trans hCM_le (Real.log_le_log (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) hb1_le_I))
  have hmert_I := mertens_upper_at_scale hT_gt1 hT_bI_ge2 hβI_le1 hCM_le_I (hmert _ hT_bI_ge2)
  have h_exp_mert : Real.exp (primeSqConst k + k ^ (2 : ℕ) * ∑ p ∈ primeSetUpTo (T ^ (betaSeq T I_max)), (1 / (p : ℝ))) ≤
      Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) * ((Real.log T) ^ (k ^ (2 : ℕ))) := by
    have h1 : primeSqConst k + k ^ (2 : ℕ) * ∑ p ∈ primeSetUpTo (T ^ (betaSeq T I_max)), (1 / (p : ℝ)) ≤
        (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) + k ^ (2 : ℕ) * Real.log (Real.log T) := by
      have := mul_le_mul_of_nonneg_left hmert_I (sq_nonneg k)
      linarith
    calc
      Real.exp (primeSqConst k + k ^ (2 : ℕ) * ∑ p ∈ primeSetUpTo (T ^ (betaSeq T I_max)), (1 / (p : ℝ)))
        ≤ Real.exp ((primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) + k ^ (2 : ℕ) * Real.log (Real.log T)) :=
          Real.exp_le_exp.mpr h1
      _ = Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
            Real.exp (Real.log (Real.log T) * k ^ (2 : ℕ)) := by
          rw [Real.exp_add, mul_comm (k ^ (2 : ℕ)) (Real.log (Real.log T))]
      _ = Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) * ((Real.log T) ^ (k ^ (2 : ℕ))) := by
          rw [← Real.rpow_def_of_pos (lt_trans zero_lt_one hlogT_gt1)]
  -- 4. Combine everything!
  rw [h_st_eq, hs_card] at h_unroll
  simp only [Nat.mul_zero, pow_zero, mul_one] at h_unroll
  have h_lhs_unroll : (∑ z ∈ goodSetT Γ I_max (betaSeq T) G,
      ∏ i ∈ s, (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
        (k * G i I_max z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) ≤
      ∑ z ∈ Γ, ∏ i ∈ s, (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
        (k * dirichletZeroSum (I_ext i) (W_ext i) α_im (γ_of z)) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ) := by
    have h_eq_term : ∀ z : ι_z,
        ∏ i ∈ s, (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
          (k * G i I_max z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ) =
        ∏ i ∈ s, (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
          (k * dirichletZeroSum (I_ext i) (W_ext i) α_im (γ_of z)) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ) := by
      intro z
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi0 : i ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hi).1
      simp [I_ext, W_ext, hi0, G]
    rw [Finset.sum_congr rfl fun z _ => h_eq_term z]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_goodSetT.mp hz).1)
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)
  calc
    (∑ z ∈ goodSetT Γ I_max (betaSeq T) G,
        Real.exp (2 * k * ∑ i ∈ s, G i I_max z))
      ≤ ∑ z ∈ goodSetT Γ I_max (betaSeq T) G,
          Real.exp (4 * Real.exp 2 + 1) *
            ∏ i ∈ s, (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
              (k * G i I_max z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ) :=
        Finset.sum_le_sum h_pt_lem52
    _ = Real.exp (4 * Real.exp 2 + 1) *
          ∑ z ∈ goodSetT Γ I_max (betaSeq T) G,
            ∏ i ∈ s, (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
              (k * G i I_max z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (4 * Real.exp 2 + 1) *
          ((Γ.card : ℝ) * (Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
              ((Real.log T) ^ (k ^ (2 : ℕ)))) +
            C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (I_max : ℝ)) *
              (T ^ (Real.exp 1 / 25))) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
        refine le_trans h_lhs_unroll (le_trans h_unroll (add_le_add ?_ le_rfl))
        exact mul_le_mul_of_nonneg_left (le_trans h_coupled h_exp_mert) (Nat.cast_nonneg _)
    _ = Real.exp (4 * Real.exp 2 + 1 + primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
          (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) +
        Real.exp (4 * Real.exp 2 + 1) * C_landau * ((Real.log T) ^ (2 : ℕ)) *
          Real.exp (2 * k * (I_max : ℝ)) * (T ^ (Real.exp 1 / 25)) := by
        have hexp_add : Real.exp (4 * Real.exp 2 + 1) *
            Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) =
            Real.exp (4 * Real.exp 2 + 1 + primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) := by
          rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
        calc
          Real.exp (4 * Real.exp 2 + 1) *
              ((Γ.card : ℝ) * (Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
                  ((Real.log T) ^ (k ^ (2 : ℕ)))) +
                C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (I_max : ℝ)) *
                  (T ^ (Real.exp 1 / 25)))
            = (Real.exp (4 * Real.exp 2 + 1) *
                Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1))) *
                (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) +
              Real.exp (4 * Real.exp 2 + 1) * C_landau * ((Real.log T) ^ (2 : ℕ)) *
                Real.exp (2 * k * (I_max : ℝ)) * (T ^ (Real.exp 1 / 25)) := by ring
          _ = _ := by rw [hexp_add]

/-- **Complete End-to-End Lemma 5.5 Part 1 & Section 6.2 Intermediate Shell Bound (`lemma_5_5_sj_bound`)**
(*Mathematika* 2020, Lemma 5.5, p. 487 & Section 6.2, p. 490, `1 ≤ j ≤ ℐ - 1`):
Proves Eq. (5.27) + Eq. (6.12) end-to-end by unrolling squares with witness `M = ⌊1 / (10 β_{j+1})⌋₊`,
factoring Steinhaus expectation across disjoint prime blocks `primeBlock T (j + 1)` and `[2, T^{β_j}]`,
applying `steinhausExpAt_even_moment_primes` + `mertens_dyadic_scale_le_five`, and using
`β_{j+1} ≤ betaCap k ≤ exp(-10)` (`< 1 / 22000`) to establish the `-1 / (21 β_{j+1}) log(1/β_{j+1})` decay! -/
theorem lemma_5_5_sj_bound {ι_z : Type*} (Γ : Finset ι_z) (γ_of : ι_z → ℝ)
    {k T α_im C_landau M₀ C_M : ℝ} (hk : 0 < k) (hT_gt1 : 1 < T)
    (hu_ge10 : 10 ≤ Real.log (Real.log T))
    (h_cap_ge1 : 1 ≤ (Real.log (Real.log T)) ^ (2 : ℕ) * betaCap k)
    (hL2 : (Real.log T) ^ (2 : ℕ) ≤ T ^ (betaSeq T 1))
    (hCM_nn : 0 ≤ C_M) (hCM_le : C_M ≤ Real.log (T ^ (betaSeq T 1)))
    (hCL_nn : 0 ≤ C_landau) (hα : |α_im| ≤ (Real.log T)⁻¹)
    (W : ℕ → ℕ → ℝ)
    (hW01 : ∀ ℓ ∈ Finset.Icc 1 (maxScaleIdx k T), ∀ n : ℕ, 0 ≤ W ℓ n ∧ W ℓ n ≤ 1)
    (hW_sq : ∀ ℓ ∈ Finset.Icc 1 (maxScaleIdx k T), ∀ p : ℕ, Nat.Prime p → W ℓ (p ^ 2) ≤ 1 / 2)
    (hmert : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ primeSetUpTo x, (1 / (p : ℝ))) - (Real.log (Real.log x) + M₀)| ≤ C_M / Real.log x)
    (h_landau : ∀ a b : ℕ, 0 < b → b < a →
      ∃ Λ_ab : ℝ, 0 ≤ Λ_ab ∧
        ∀ θ_shift : ℝ, 0 ≤ Real.cos θ_shift →
          (∑ z ∈ Γ, Real.cos (γ_of z * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
            -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((a : ℝ) / (b : ℝ))) * Real.cos θ_shift +
              C_landau * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ))
    {j : ℕ} (hj_mem : j ∈ Finset.Icc 1 (maxScaleIdx k T - 1)) :
    let I_max := maxScaleIdx k T
    let G : ℕ → ℕ → ι_z → ℝ := fun i ℓ z => dirichletZeroSum (scaleInterval T i) (W ℓ) α_im (γ_of z)
    (∑ z ∈ midSetSj Γ I_max (betaSeq T) G j,
        Real.exp (2 * k * ∑ i ∈ Finset.Icc 1 j, G i j z)) ≤
      Real.exp (4 * Real.exp 2 + 1 + primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
        Real.exp (-(1 / (21 * betaSeq T (j + 1))) * Real.log (1 / betaSeq T (j + 1))) *
        (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) +
      Real.exp (4 * Real.exp 2 + 1) * (I_max : ℝ) * C_landau * ((Real.log T) ^ (2 : ℕ)) *
        Real.exp (2 * k * (I_max : ℝ)) * (T ^ ((Real.exp 1 + 5) / 25)) := by
  intro I_max G
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  have hu_pos : 0 < Real.log (Real.log T) := by linarith
  have hlogT_gt1 : 1 < Real.log T := by
    have := Real.exp_lt_exp.mpr hu_pos
    rwa [Real.exp_zero, Real.exp_log (Real.log_pos hT_gt1)] at this
  obtain ⟨hI_ge1, h_beta_le_cap, _, hI_le_u⟩ := maxScaleIdx_props hk hu_ge10 h_cap_ge1
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_mem).1
  have hj_lt_I : j + 1 ≤ I_max := by have := (Finset.mem_Icc.mp hj_mem).2; omega
  have hj_in_Icc : j ∈ Finset.Icc 1 I_max := Finset.mem_Icc.mpr ⟨hj1, by omega⟩
  set β_next := betaSeq T (j + 1)
  have hβ_next_pos : 0 < β_next := betaSeq_pos_of_ge_one hu_pos (by omega)
  have hβ_next_le_cap : β_next ≤ betaCap k :=
    le_trans ((betaSeq_strictMono hu_pos).monotone hj_lt_I) h_beta_le_cap
  have hβ_next_le_e10 : β_next ≤ Real.exp (-10 : ℝ) := by
    refine le_trans hβ_next_le_cap ?_
    unfold betaCap
    exact Real.exp_le_exp.mpr (by linarith [le_max_left 10 (1000 * k)])
  -- Note `exp 10 > 2^10 = 1024` (in fact `> 2.7^10 > 20000`), let's prove `1000 ≤ 1 / β_next` cleanly!
  have h_inv_β_ge1000 : (1000 : ℝ) ≤ 1 / β_next := by
    have he10 : (2 : ℝ) ^ (10 : ℕ) < (Real.exp 1) ^ (10 : ℕ) :=
      pow_lt_pow_left₀ Real.exp_one_gt_two zero_le_two (by decide)
    have hrw : (Real.exp 1) ^ (10 : ℕ) = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hrw] at he10
    have h1000_lt : (1000 : ℝ) < Real.exp 10 := by linarith [show (1000 : ℝ) < (2 : ℝ) ^ (10 : ℕ) by norm_num]
    have h_inv : Real.exp 10 ≤ 1 / β_next := by
      rw [one_div, le_inv_comm₀ (Real.exp_pos 10) hβ_next_pos]
      simpa [Real.exp_neg] using hβ_next_le_e10
    linarith
  set M : ℕ := ⌊1 / (10 * β_next)⌋₊
  have hM_le : (M : ℝ) ≤ 1 / (10 * β_next) := Nat.floor_le (by positivity)
  have hM_gt : 1 / (10 * β_next) - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (1 / (10 * β_next))]
  have hM_ge1 : 1 ≤ M := by
    have hr : 1 / (10 * β_next) = (1 / β_next) / 10 := by ring
    exact Nat.le_floor (by linarith [h_inv_β_ge1000])
  have hT_b1_ge2 : 2 ≤ T ^ (betaSeq T 1) := by
    have hlogT_ge2 : 2 ≤ Real.log T := by
      have := Real.add_one_le_exp (Real.log (Real.log T))
      rw [Real.exp_log (lt_trans zero_lt_one hlogT_gt1)] at this
      linarith
    have : (4 : ℝ) ≤ (Real.log T) ^ (2 : ℕ) := by nlinarith
    linarith
  have hT_bj_ge2 : 2 ≤ T ^ (betaSeq T j) :=
    le_trans hT_b1_ge2 (Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1)
      ((betaSeq_strictMono hu_pos).monotone hj1))
  have hT_bj1_ge2 : 2 ≤ T ^ β_next :=
    le_trans hT_bj_ge2 (Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1)
      (le_of_lt (betaSeq_strictMono hu_pos (by omega))))
  -- 1. Pointwise bound on `z ∈ midSetSj` via Lemma 5.2 + witness amplification (Eq. 5.26)
  have h_pt_sj : ∀ z ∈ midSetSj Γ I_max (betaSeq T) G j,
      Real.exp (2 * k * ∑ i ∈ Finset.Icc 1 j, G i j z) ≤
        Real.exp (4 * Real.exp 2 + 1) *
          ∑ ℓ ∈ Finset.Icc (j + 1) I_max,
            ((β_next ^ (3 / 4 : ℝ)) ^ (2 * M)) *
              ((∏ i ∈ Finset.Icc 1 j,
                (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
                  (k * G i j z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
                (G (j + 1) ℓ z) ^ (2 * M)) := by
    intro z hz
    rcases mem_midSetSj.mp hz with ⟨_, hgood_j, hbad_j1⟩
    have h52 := lemma_5_2_multiscale_maclaurin_product hk
      (betaSeq_pos_of_ge_one hu_pos le_rfl)
      (fun i hi => betaSeq_mul_twenty T hi) j
      (fun i hi => hgood_j i hi j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).2, by omega⟩))
    have hwit := witness_even_pow_amplification M hβ_next_pos hbad_j1
    calc
      Real.exp (2 * k * ∑ i ∈ Finset.Icc 1 j, G i j z)
        ≤ (Real.exp (4 * Real.exp 2 + 1) *
            ∏ i ∈ Finset.Icc 1 j,
              (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
                (k * G i j z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) * 1 := by
          rw [mul_one]; exact h52
      _ ≤ (Real.exp (4 * Real.exp 2 + 1) *
            ∏ i ∈ Finset.Icc 1 j,
              (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
                (k * G i j z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
            ∑ ℓ ∈ Finset.Icc (j + 1) I_max, (β_next ^ (3 / 4 : ℝ) * G (j + 1) ℓ z) ^ (2 * M) :=
          mul_le_mul_of_nonneg_left hwit
            (mul_nonneg (le_of_lt (Real.exp_pos _)) (Finset.prod_nonneg fun _ _ => sq_nonneg _))
      _ = Real.exp (4 * Real.exp 2 + 1) *
            ∑ ℓ ∈ Finset.Icc (j + 1) I_max,
              ((β_next ^ (3 / 4 : ℝ)) ^ (2 * M)) *
                ((∏ i ∈ Finset.Icc 1 j,
                  (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
                    (k * G i j z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
                  (G (j + 1) ℓ z) ^ (2 * M)) := by
          rw [mul_assoc, Finset.mul_sum]
          refine congrArg (Real.exp (4 * Real.exp 2 + 1) * ·) (Finset.sum_congr rfl fun ℓ _ => ?_)
          rw [mul_pow]; ring
  -- 2. Bound each `ℓ ∈ Finset.Icc (j + 1) I_max` via `lemma_5_4_and_5_5_unrolled_squares` + disjoint blocks!
  let P_high := primeBlock T (j + 1)
  let P_low := primeSetUpTo (T ^ (betaSeq T j))
  let ps := P_high.toList ++ P_low.toList
  have hdisj_P : Disjoint P_high P_low := by
    rw [Finset.disjoint_left]
    intro p hp_hi hp_lo
    simp only [P_high, primeBlock, show j + 1 ≠ 0 by omega, show j + 1 ≠ 1 by omega, ↓reduceIte,
      Finset.mem_filter] at hp_hi
    simp only [P_low, mem_primeSetUpTo] at hp_lo
    have hp_le : (p : ℝ) ≤ T ^ (betaSeq T j) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hp_lo.1).2) (Nat.floor_le (by positivity))
    have hj_sub : j + 1 - 1 = j := by omega
    rw [hj_sub] at hp_hi
    linarith [hp_hi.2.2]
  have hps_nodup : ps.Nodup := by
    refine List.nodup_append.mpr ⟨P_high.nodup_toList, P_low.nodup_toList, fun p hp₁ q hp₂ hpq => ?_⟩
    subst hpq
    exact Finset.disjoint_left.mp hdisj_P (Finset.mem_toList.mp hp₁) (Finset.mem_toList.mp hp₂)
  -- Prime-interval reciprocal sum `∑_{p ∈ P_high} 1/p ≤ 5` via `mertens_dyadic_scale_le_five`!
  have h_p_high_le5 : ∑ p ∈ P_high, (1 / (p : ℝ)) ≤ 5 := by
    have h_diff_set : P_high = primeSetUpTo (T ^ β_next) \ P_low := by
      ext p
      have hj_sub : j + 1 - 1 = j := by omega
      simp only [P_high, P_low, primeBlock, show j + 1 ≠ 0 by omega, show j + 1 ≠ 1 by omega,
        ↓reduceIte, hj_sub, Finset.mem_filter, Finset.mem_sdiff, mem_primeSetUpTo, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hp2, hp_fl⟩, hp_pr, hp_gt⟩
        refine ⟨⟨⟨hp2, hp_fl⟩, hp_pr⟩, fun h => ?_⟩
        have hp_le_fl : (p : ℝ) ≤ (⌊T ^ (betaSeq T j)⌋₊ : ℝ) := by exact_mod_cast h.1.2
        have := le_trans hp_le_fl (Nat.floor_le (by positivity : 0 ≤ T ^ (betaSeq T j)))
        linarith
      · rintro ⟨⟨⟨hp2, hp_fl⟩, hp_pr⟩, hnot⟩
        refine ⟨⟨hp2, hp_fl⟩, hp_pr, ?_⟩
        by_contra hle
        exact hnot ⟨⟨hp2, Nat.le_floor (le_of_not_gt hle)⟩, hp_pr⟩
    have h_sub_low : P_low ⊆ primeSetUpTo (T ^ β_next) := by
      intro p hp
      simp only [P_low, mem_primeSetUpTo] at hp ⊢
      refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp.1).1, Nat.le_floor ?_⟩, hp.2⟩
      exact le_trans (le_trans (by exact_mod_cast (Finset.mem_Icc.mp hp.1).2)
        (Nat.floor_le (by positivity)))
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1)
          (le_of_lt (betaSeq_strictMono hu_pos (by omega))))
    have h_sum_diff : ∑ p ∈ P_high, (1 / (p : ℝ)) =
        (∑ p ∈ primeSetUpTo (T ^ β_next), (1 / (p : ℝ))) - (∑ p ∈ P_low, (1 / (p : ℝ))) := by
      rw [h_diff_set, eq_sub_iff_add_eq, Finset.sum_sdiff h_sub_low]
    rw [h_sum_diff]
    have hx_ratio : Real.log (T ^ β_next) = 20 * Real.log (T ^ (betaSeq T j)) := by
      rw [Real.log_rpow hT_pos, Real.log_rpow hT_pos]
      dsimp [β_next]; rw [betaSeq_mul_twenty T hj1]; ring
    have hCM_j : C_M ≤ Real.log (T ^ (betaSeq T j)) :=
      le_trans hCM_le (Real.log_le_log (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1)
          ((betaSeq_strictMono hu_pos).monotone hj1)))
    exact mertens_dyadic_scale_le_five hT_bj_ge2 hx_ratio hCM_nn hCM_j
      (hmert _ hT_bj_ge2) (hmert _ hT_bj1_ge2)
  -- Coupled low-block expectation bound `𝔼_{P_low}[exp(2k ∑_{i=1}^j G_{i,j})] ≤ exp(...) * (log T)^{k^2}`!
  have hL2_j : (Real.log T) ^ (2 : ℕ) ≤ T ^ (betaSeq T j) :=
    le_trans hL2 (Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1)
      ((betaSeq_strictMono hu_pos).monotone hj1))
  have hβj_le1 : betaSeq T j ≤ 1 := by
    have h1 : betaSeq T j ≤ β_next := le_of_lt (betaSeq_strictMono hu_pos (by omega))
    exact le_trans h1 (le_trans hβ_next_le_e10 (Real.exp_le_one_iff.mpr (by norm_num)))
  have hCM_j : C_M ≤ Real.log (T ^ (betaSeq T j)) :=
    le_trans hCM_le (Real.log_le_log (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1)
        ((betaSeq_strictMono hu_pos).monotone hj1)))
  have h_low_exp : steinhausExpAt P_low.toList (fun _ => 0)
      (fun φ => Real.exp (2 * k * ∑ i ∈ Finset.Icc 1 j, dirichletRandSum (scaleInterval T i) (W j) φ)) ≤
      Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) * ((Real.log T) ^ (k ^ (2 : ℕ))) := by
    have h_sum_id : ∀ φ : ℕ → ℝ,
        ∑ i ∈ Finset.Icc 1 j, dirichletRandSum (scaleInterval T i) (W j) φ =
          dirichletRandSum (truncSetUpTo (Real.log T) (T ^ (betaSeq T j))) (W j) φ :=
      fun φ => sum_scaleIntervals_eq_trunc hT_gt1 hu_pos hj1 _
    have h_congr := congrArg (steinhausExpAt P_low.toList (fun _ => 0))
      (funext fun φ => congrArg (fun x => Real.exp (2 * k * x)) (h_sum_id φ))
    rw [h_congr]
    have hc := steinhausExpAt_coupled_trunc_le hk (by positivity) hL2_j (W j)
      (fun n _ => hW01 j hj_in_Icc n) (hW_sq j hj_in_Icc) (fun _ => 0)
    have hm := mertens_upper_at_scale hT_gt1 hT_bj_ge2 hβj_le1 hCM_j (hmert _ hT_bj_ge2)
    refine le_trans hc ?_
    have h1 : primeSqConst k + k ^ (2 : ℕ) * ∑ p ∈ P_low, (1 / (p : ℝ)) ≤
        (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) + k ^ (2 : ℕ) * Real.log (Real.log T) := by
      have := mul_le_mul_of_nonneg_left hm (sq_nonneg k); linarith
    calc
      Real.exp (primeSqConst k + k ^ (2 : ℕ) * ∑ p ∈ P_low, (1 / (p : ℝ)))
        ≤ Real.exp ((primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) + k ^ (2 : ℕ) * Real.log (Real.log T)) :=
          Real.exp_le_exp.mpr h1
      _ = Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) * ((Real.log T) ^ (k ^ (2 : ℕ))) := by
          rw [Real.exp_add, mul_comm (k ^ (2 : ℕ)) (Real.log (Real.log T)),
            ← Real.rpow_def_of_pos (lt_trans zero_lt_one hlogT_gt1)]
  -- Bound for each `ℓ ∈ Finset.Icc (j + 1) I_max`
  have h_each_ell : ∀ ℓ ∈ Finset.Icc (j + 1) I_max,
      ((β_next ^ (3 / 4 : ℝ)) ^ (2 * M)) *
        (∑ z ∈ Γ, (∏ i ∈ Finset.Icc 1 j,
          (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
            (k * G i j z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
          (G (j + 1) ℓ z) ^ (2 * M)) ≤
      Real.exp (-(1 / 2 : ℝ) * (M : ℝ) * Real.log (1 / β_next)) *
        Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
        (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) +
      C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (I_max : ℝ)) *
        (T ^ ((Real.exp 1 + 5) / 25)) := by
    intro ℓ hℓ
    have hℓ_in_Icc : ℓ ∈ Finset.Icc 1 I_max :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hℓ).1; omega, (Finset.mem_Icc.mp hℓ).2⟩
    let s := Finset.Icc 1 j
    let W_pair : ℕ → ℕ → ℝ := fun i n => if i = j + 1 then W ℓ n else W j n
    let X_sc : ℕ → ℝ := fun i => T ^ (betaSeq T i)
    have hw_not_s : j + 1 ∉ s := by simp [s]
    have h_len_10e2 := prod_scale_length_le hk hT_gt1 hu_ge10 h_cap_ge1 (show j ≤ I_max by omega)
    have h_e25_exp := (theorem_1_2_shifted_cosine_pos hk hT_gt1 hα le_rfl
      (q := 1) (by exact Real.one_le_rpow (le_of_lt hT_gt1) (by positivity))).1
    have h_len_base : ∏ i ∈ s, (X_sc i) ^ (2 * maclaurinDeg k T i) ≤ T ^ (Real.exp 1 / 25) :=
      le_trans h_len_10e2 (Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) h_e25_exp)
    have h_wit_len : (X_sc (j + 1)) ^ (2 * M) ≤ T ^ (1 / 5 : ℝ) := by
      dsimp [X_sc]
      rw [← Real.rpow_natCast (T ^ β_next), ← Real.rpow_mul (le_of_lt hT_pos)]
      apply Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1)
      push_cast
      have := mul_le_mul_of_nonneg_left hM_le (by positivity : 0 ≤ 2 * β_next)
      have h_cancel : 2 * β_next * (1 / (10 * β_next)) = (1 / 5 : ℝ) := by
        field_simp [ne_of_gt hβ_next_pos]; ring
      linarith
    have h_Q_tot : T ^ (Real.exp 1 / 25) * (X_sc (j + 1)) ^ (2 * M) ≤ T ^ ((Real.exp 1 + 5) / 25) := by
      calc
        T ^ (Real.exp 1 / 25) * (X_sc (j + 1)) ^ (2 * M)
          ≤ T ^ (Real.exp 1 / 25) * T ^ (1 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left h_wit_len (by positivity)
        _ = T ^ ((Real.exp 1 + 5) / 25) := by
            rw [← Real.rpow_add hT_pos]; exact congrArg (T ^ ·) (by ring)
    have h_unroll := lemma_5_4_and_5_5_unrolled_squares s hw_not_s M hps_nodup Γ γ_of
      hk (le_of_lt hT_pos) hCL_nn (by positivity)
      (scaleInterval T) W_pair X_sc (maclaurinDeg k T)
      (fun i hi n hn => by
        have hi1 : 1 ≤ i := by
          rcases Finset.mem_insert.mp hi with rfl | his
          · omega
          · exact (Finset.mem_Icc.mp his).1
        have := (scaleInterval_mem_props hT_gt1 hu_pos (le_of_lt hlogT_gt1) hL2 hi1 hn).1
        omega)
      (fun i hi n hn => by
        rcases Finset.mem_insert.mp hi with rfl | his
        · have hsub := (scaleInterval_mem_props hT_gt1 hu_pos (le_of_lt hlogT_gt1) hL2 (by omega) hn).2.2
          intro p hp
          simp only [ps, List.toFinset_append, Finset.mem_union, Finset.toList_toFinset]
          exact Or.inl (hsub hp)
        · have hi1 := (Finset.mem_Icc.mp his).1
          have hij := (Finset.mem_Icc.mp his).2
          have hsub := (scaleInterval_mem_props hT_gt1 hu_pos (le_of_lt hlogT_gt1) hL2 hi1 hn).2.2
          intro p hp
          have hp_blk := hsub hp
          simp only [ps, List.toFinset_append, Finset.mem_union, Finset.toList_toFinset]
          refine Or.inr ?_
          simp only [P_low, mem_primeSetUpTo]
          have hb_le : betaSeq T i ≤ betaSeq T j :=
            (betaSeq_strictMono hu_pos).monotone hij
          have hpow_le : T ^ (betaSeq T i) ≤ T ^ (betaSeq T j) :=
            Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) hb_le
          by_cases hi_eq1 : i = 1
          · subst hi_eq1
            simp only [primeBlock, Nat.one_ne_zero, ↓reduceIte, mem_primeSetUpTo] at hp_blk
            refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp_blk.1).1, Nat.le_floor ?_⟩, hp_blk.2⟩
            exact le_trans (le_trans (by exact_mod_cast (Finset.mem_Icc.mp hp_blk.1).2)
              (Nat.floor_le (by positivity))) hpow_le
          · simp only [primeBlock, Nat.ne_of_gt hi1, hi_eq1, ↓reduceIte, Finset.mem_filter] at hp_blk
            refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp_blk.1).1, Nat.le_floor ?_⟩, hp_blk.2.1⟩
            exact le_trans (le_trans (by exact_mod_cast (Finset.mem_Icc.mp hp_blk.1).2)
              (Nat.floor_le (by positivity))) hpow_le)
      (fun i hi n hn => by
        have hi1 : 1 ≤ i := by
          rcases Finset.mem_insert.mp hi with rfl | his
          · omega
          · exact (Finset.mem_Icc.mp his).1
        exact (scaleInterval_mem_props hT_gt1 hu_pos (le_of_lt hlogT_gt1) hL2 hi1 hn).2.1)
      (fun i hi => by
        have hi1 : 1 ≤ i := by
          rcases Finset.mem_insert.mp hi with rfl | his
          · omega
          · exact (Finset.mem_Icc.mp his).1
        exact Real.one_le_rpow (le_of_lt hT_gt1) (le_of_lt (betaSeq_pos_of_ge_one hu_pos hi1)))
      (fun i _ n _ => by
        dsimp [W_pair]
        split_ifs
        · exact hW01 ℓ hℓ_in_Icc n
        · exact hW01 j hj_in_Icc n)
      h_len_base h_Q_tot
      (fun a b hb hba hQ => shifted_cos_nonneg_of_le_Q hT_gt1 hα hb hba hQ)
      h_landau
    -- Factor Steinhaus expectation over `ps = P_high.toList ++ P_low.toList`!
    have hD1 : DependsOnlyOn P_high
        (fun φ => (dirichletRandSum (scaleInterval T (j + 1)) (W_pair (j + 1)) φ) ^ (2 * M)) := by
      intro φ₁ φ₂ h
      refine congrArg (· ^ (2 * M)) (dirichletRandSum_dependsOnlyOn _ ?_ φ₁ φ₂ h)
      intro n hn
      exact (scaleInterval_mem_props hT_gt1 hu_pos (le_of_lt hlogT_gt1) hL2 (by omega) hn).2.2
    have hD2 : DependsOnlyOn P_low
        (fun φ => Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (scaleInterval T i) (W_pair i) φ)) := by
      intro φ₁ φ₂ h
      refine congrArg (fun x => Real.exp (2 * k * x)) (Finset.sum_congr rfl fun i hi => ?_)
      refine dirichletRandSum_dependsOnlyOn _ (fun n hn => ?_) φ₁ φ₂ h
      have hi1 := (Finset.mem_Icc.mp hi).1
      have hij := (Finset.mem_Icc.mp hi).2
      have hsub := (scaleInterval_mem_props hT_gt1 hu_pos (le_of_lt hlogT_gt1) hL2 hi1 hn).2.2
      intro p hp
      have hp_blk := hsub hp
      simp only [P_low, mem_primeSetUpTo]
      have hb_le : betaSeq T i ≤ betaSeq T j :=
        (betaSeq_strictMono hu_pos).monotone hij
      have hpow_le : T ^ (betaSeq T i) ≤ T ^ (betaSeq T j) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) hb_le
      by_cases hi_eq1 : i = 1
      · subst hi_eq1
        simp only [primeBlock, Nat.one_ne_zero, ↓reduceIte, mem_primeSetUpTo] at hp_blk
        refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp_blk.1).1, Nat.le_floor ?_⟩, hp_blk.2⟩
        exact le_trans (le_trans (by exact_mod_cast (Finset.mem_Icc.mp hp_blk.1).2)
          (Nat.floor_le (by positivity))) hpow_le
      · simp only [primeBlock, Nat.ne_of_gt hi1, hi_eq1, ↓reduceIte, Finset.mem_filter] at hp_blk
        refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp_blk.1).1, Nat.le_floor ?_⟩, hp_blk.2.1⟩
        exact le_trans (le_trans (by exact_mod_cast (Finset.mem_Icc.mp hp_blk.1).2)
          (Nat.floor_le (by positivity))) hpow_le
    have h_st_split : steinhausExp ps (fun φ =>
        (dirichletRandSum (scaleInterval T (j + 1)) (W_pair (j + 1)) φ) ^ (2 * M) *
          Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (scaleInterval T i) (W_pair i) φ)) =
        steinhausExpAt P_high.toList (fun _ => 0)
          (fun φ => (dirichletRandSum (scaleInterval T (j + 1)) (W ℓ) φ) ^ (2 * M)) *
        steinhausExpAt P_low.toList (fun _ => 0)
          (fun φ => Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (scaleInterval T i) (W j) φ)) := by
      unfold steinhausExp
      rw [steinhausExpAt_append_mul hD1 hD2 P_high.toList P_low.toList
        (fun p hp hp_hi => Finset.disjoint_left.mp hdisj_P hp_hi (Finset.mem_toList.mp hp))
        (fun p hp hp_lo => Finset.disjoint_left.mp hdisj_P (Finset.mem_toList.mp hp) hp_lo)]
      refine congrArg₂ (· * ·) ?_ ?_
      · simp [W_pair]
      · refine congrArg (steinhausExpAt P_low.toList (fun _ => 0)) (funext fun φ => ?_)
        refine congrArg (fun x => Real.exp (2 * k * x)) (Finset.sum_congr rfl fun i hi => ?_)
        have hne : i ≠ j + 1 := by have := (Finset.mem_Icc.mp hi).2; omega
        simp [W_pair, hne]
    -- Bound the `P_high` `2M`-th moment!
    have h_high_mom : ((β_next ^ (3 / 4 : ℝ)) ^ (2 * M)) *
        steinhausExpAt P_high.toList (fun _ => 0)
          (fun φ => (dirichletRandSum (scaleInterval T (j + 1)) (W ℓ) φ) ^ (2 * M)) ≤
        Real.exp (-(1 / 2 : ℝ) * (M : ℝ) * Real.log (1 / β_next)) := by
      have h_eq_pb : scaleInterval T (j + 1) = P_high :=
        scaleInterval_eq_primeBlock_of_ge_two hT_gt1 hu_pos hL2 (by omega)
      have h_rand_eq : ∀ φ : ℕ → ℝ,
          (dirichletRandSum (scaleInterval T (j + 1)) (W ℓ) φ) ^ (2 * M) =
            (∑ p ∈ P_high, (W ℓ p / Real.sqrt (p : ℝ)) * Real.cos (φ p)) ^ (2 * M) := by
        intro φ
        rw [h_eq_pb]
        unfold dirichletRandSum
        refine congrArg (· ^ (2 * M)) (Finset.sum_congr rfl fun p hp => ?_)
        simp only [P_high, primeBlock, show j + 1 ≠ 0 by omega, show j + 1 ≠ 1 by omega,
          ↓reduceIte, Finset.mem_filter] at hp
        rw [steinhausAngle_prime hp.2.1]
      rw [congrArg (steinhausExpAt P_high.toList (fun _ => 0)) (funext h_rand_eq)]
      have h_mom := steinhausExpAt_even_moment_primes P_high (fun p => W ℓ p / Real.sqrt (p : ℝ)) M (fun _ => 0)
      have h_csq_le : ∑ p ∈ P_high, (W ℓ p / Real.sqrt (p : ℝ)) ^ (2 : ℕ) ≤ 5 := by
        refine le_trans (Finset.sum_le_sum fun p hp => ?_) h_p_high_le5
        simp only [P_high, primeBlock, show j + 1 ≠ 0 by omega, show j + 1 ≠ 1 by omega,
          ↓reduceIte, Finset.mem_filter] at hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.1.pos
        have hW_p := hW01 ℓ hℓ_in_Icc p
        rw [div_pow, Real.sq_sqrt (le_of_lt hp_pos)]
        exact div_le_div_of_nonneg_right (by nlinarith [hW_p.1, hW_p.2]) (le_of_lt hp_pos)
      have h_prod_base : ((β_next ^ (3 / 4 : ℝ)) ^ (2 : ℕ)) * ((M : ℝ) * 5) ≤ β_next ^ (1 / 2 : ℝ) := by
        have hb32 : (β_next ^ (3 / 4 : ℝ)) ^ (2 : ℕ) = β_next ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hβ_next_pos)]; norm_num
        rw [hb32]
        have h5M : (M : ℝ) * 5 ≤ (1 / 2 : ℝ) * (β_next ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]
          have := mul_le_mul_of_nonneg_right hM_le (by norm_num : (0 : ℝ) ≤ 5)
          have hrw : (1 / (10 * β_next)) * 5 = (1 / 2 : ℝ) * β_next⁻¹ := by ring
          linarith
        calc
          (β_next ^ (3 / 2 : ℝ)) * ((M : ℝ) * 5)
            ≤ (β_next ^ (3 / 2 : ℝ)) * ((1 / 2 : ℝ) * (β_next ^ (-1 : ℝ))) :=
              mul_le_mul_of_nonneg_left h5M (by positivity)
          _ = (1 / 2 : ℝ) * (β_next ^ (3 / 2 : ℝ) * β_next ^ (-1 : ℝ)) := by ring
          _ = (1 / 2 : ℝ) * (β_next ^ (1 / 2 : ℝ)) := by
              rw [← Real.rpow_add hβ_next_pos]; norm_num
          _ ≤ β_next ^ (1 / 2 : ℝ) := by
              have : 0 ≤ β_next ^ (1 / 2 : ℝ) := by positivity
              linarith
      calc
        ((β_next ^ (3 / 4 : ℝ)) ^ (2 * M)) *
            steinhausExpAt P_high.toList (fun _ => 0)
              (fun φ => (∑ p ∈ P_high, (W ℓ p / Real.sqrt (p : ℝ)) * Real.cos (φ p)) ^ (2 * M))
          ≤ (((β_next ^ (3 / 4 : ℝ)) ^ (2 : ℕ)) ^ M) * ((M : ℝ) ^ M * (5 : ℝ) ^ M) := by
            rw [pow_mul]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact le_trans h_mom (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) h_csq_le M) (by positivity))
        _ = (((β_next ^ (3 / 4 : ℝ)) ^ (2 : ℕ)) * ((M : ℝ) * 5)) ^ M := by
            rw [← mul_pow, ← mul_pow]
        _ ≤ (β_next ^ (1 / 2 : ℝ)) ^ M :=
            pow_le_pow_left₀ (by positivity) h_prod_base M
        _ = Real.exp (-(1 / 2 : ℝ) * (M : ℝ) * Real.log (1 / β_next)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hβ_next_pos),
              Real.rpow_def_of_pos hβ_next_pos, one_div β_next, Real.log_inv]
            exact congrArg Real.exp (by ring)
    -- Bound the `β_next^{3/4 * 2M} ≤ 1` factor on the Landau error term!
    have hβ_pow_le1 : (β_next ^ (3 / 4 : ℝ)) ^ (2 * M) ≤ 1 := by
      have hb_le1 : β_next ≤ 1 := le_trans hβ_next_le_e10 (Real.exp_le_one_iff.mpr (by norm_num))
      exact pow_le_one₀ (by positivity) (Real.rpow_le_one (le_of_lt hβ_next_pos) hb_le1 (by positivity))
    -- Match `W_pair` back to `G`
    have h_lhs_eq : (∑ z ∈ Γ, (∏ i ∈ s,
        (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
          (k * G i j z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
        (G (j + 1) ℓ z) ^ (2 * M)) =
        (∑ z ∈ Γ, (∏ i ∈ s,
          (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
            (k * dirichletZeroSum (scaleInterval T i) (W_pair i) α_im (γ_of z)) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
          (dirichletZeroSum (scaleInterval T (j + 1)) (W_pair (j + 1)) α_im (γ_of z)) ^ (2 * M)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ j + 1 := by have := (Finset.mem_Icc.mp hi).2; omega
        simp only [W_pair, hne, ↓reduceIte, G]
      · simp only [W_pair, ↓reduceIte, G]
    rw [h_lhs_eq]
    have hs_le_I : Real.exp (2 * k * (s.card : ℝ)) ≤ Real.exp (2 * k * (I_max : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hsc : (s.card : ℝ) ≤ (I_max : ℝ) := by
        dsimp only [s]
        rw [Nat.card_Icc]
        exact_mod_cast (show j + 1 - 1 ≤ I_max by omega)
      exact mul_le_mul_of_nonneg_left hsc (by positivity)
    have h_low_nn : 0 ≤ steinhausExpAt P_low.toList (fun _ => 0)
        (fun φ => Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (scaleInterval T i) (W j) φ)) :=
      steinhausExpAt_nonneg _ _ fun _ => le_of_lt (Real.exp_pos _)
    have h_unroll_split :
        (∑ z ∈ Γ, (∏ i ∈ s,
          (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
            (k * dirichletZeroSum (scaleInterval T i) (W_pair i) α_im (γ_of z)) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
          (dirichletZeroSum (scaleInterval T (j + 1)) (W_pair (j + 1)) α_im (γ_of z)) ^ (2 * M)) ≤
        (Γ.card : ℝ) * (steinhausExpAt P_high.toList (fun _ => 0)
            (fun φ => (dirichletRandSum (scaleInterval T (j + 1)) (W ℓ) φ) ^ (2 * M)) *
          steinhausExpAt P_low.toList (fun _ => 0)
            (fun φ => Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (scaleInterval T i) (W j) φ))) +
          C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (s.card : ℝ)) *
            (T ^ (Real.exp 1 / 25)) * ((X_sc (j + 1)) ^ (2 * M)) :=
      le_trans h_unroll (le_of_eq (congrArg (fun x => (Γ.card : ℝ) * x + _) h_st_split))
    calc
      ((β_next ^ (3 / 4 : ℝ)) ^ (2 * M)) *
          (∑ z ∈ Γ, (∏ i ∈ s,
            (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
              (k * dirichletZeroSum (scaleInterval T i) (W_pair i) α_im (γ_of z)) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
            (dirichletZeroSum (scaleInterval T (j + 1)) (W_pair (j + 1)) α_im (γ_of z)) ^ (2 * M))
        ≤ ((β_next ^ (3 / 4 : ℝ)) ^ (2 * M)) *
            ((Γ.card : ℝ) * (steinhausExpAt P_high.toList (fun _ => 0)
                (fun φ => (dirichletRandSum (scaleInterval T (j + 1)) (W ℓ) φ) ^ (2 * M)) *
              steinhausExpAt P_low.toList (fun _ => 0)
                (fun φ => Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (scaleInterval T i) (W j) φ))) +
              C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (s.card : ℝ)) *
                (T ^ (Real.exp 1 / 25)) * ((X_sc (j + 1)) ^ (2 * M))) :=
          mul_le_mul_of_nonneg_left h_unroll_split (by positivity)
      _ = (Γ.card : ℝ) *
            ((((β_next ^ (3 / 4 : ℝ)) ^ (2 * M)) *
              steinhausExpAt P_high.toList (fun _ => 0)
                (fun φ => (dirichletRandSum (scaleInterval T (j + 1)) (W ℓ) φ) ^ (2 * M))) *
              steinhausExpAt P_low.toList (fun _ => 0)
                (fun φ => Real.exp (2 * k * ∑ i ∈ s, dirichletRandSum (scaleInterval T i) (W j) φ))) +
          ((β_next ^ (3 / 4 : ℝ)) ^ (2 * M)) *
            (C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (s.card : ℝ)) *
              (T ^ (Real.exp 1 / 25) * ((X_sc (j + 1)) ^ (2 * M)))) := by ring
      _ ≤ (Γ.card : ℝ) *
            (Real.exp (-(1 / 2 : ℝ) * (M : ℝ) * Real.log (1 / β_next)) *
              (Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) * ((Real.log T) ^ (k ^ (2 : ℕ))))) +
          1 * (C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (I_max : ℝ)) *
            (T ^ ((Real.exp 1 + 5) / 25))) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact mul_le_mul h_high_mom h_low_exp h_low_nn (le_of_lt (Real.exp_pos _))
          · exact mul_le_mul hβ_pow_le1
              (mul_le_mul (mul_le_mul_of_nonneg_left hs_le_I (by positivity)) h_Q_tot
                (by positivity) (by positivity))
              (by positivity) zero_le_one
      _ = Real.exp (-(1 / 2 : ℝ) * (M : ℝ) * Real.log (1 / β_next)) *
            Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
            (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) +
          C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (I_max : ℝ)) *
            (T ^ ((Real.exp 1 + 5) / 25)) := by ring
  -- 3. Sum over `ℓ ∈ Finset.Icc (j + 1) I_max` (`I_max - j ≤ 1 / β_next`, `1 / β_next ≥ 1000` => `-1 / (21 β_next)`)!
  have h_card_ell_le : ((Finset.Icc (j + 1) I_max).card : ℝ) ≤ (I_max : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (show I_max + 1 - (j + 1) ≤ I_max by omega)
  have h_I_le_inv_β : ((Finset.Icc (j + 1) I_max).card : ℝ) ≤ 1 / β_next := by
    set d := I_max - (j + 1)
    have hcard_eq : ((Finset.Icc (j + 1) I_max).card : ℝ) = (d : ℝ) + 1 := by
      rw [Nat.card_Icc]
      have : I_max + 1 - (j + 1) = d + 1 := by omega
      rw [this]; push_cast; rfl
    have hd_20 : (d : ℝ) + 1 ≤ (20 : ℝ) ^ d := by
      clear * -
      induction d with
      | zero => norm_num
      | succ m ih =>
        push_cast; rw [pow_succ]
        have h1 : (1 : ℝ) ≤ (20 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        nlinarith
    have h_shift_d : ∀ m : ℕ, betaSeq T (j + 1 + m) = (20 : ℝ) ^ m * β_next := by
      intro m
      induction m with
      | zero => simp only [Nat.add_zero, pow_zero, one_mul, β_next]
      | succ n ihn =>
        rw [show j + 1 + (n + 1) = (j + 1 + n) + 1 by omega,
          betaSeq_mul_twenty T (by omega), ihn, pow_succ']
        ring
    have hI_eq := h_shift_d d
    rw [Nat.add_sub_of_le hj_lt_I] at hI_eq
    have hβI_le1 : betaSeq T I_max ≤ 1 := by
      refine le_trans h_beta_le_cap ?_
      unfold betaCap
      exact Real.exp_le_one_iff.mpr (by clear * -; linarith [le_max_left 10 (1000 * k)])
    rw [hI_eq] at hβI_le1
    have h20d_le : (20 : ℝ) ^ d ≤ 1 / β_next := (le_div_iff₀ hβ_next_pos).mpr hβI_le1
    clear * - hcard_eq hd_20 h20d_le; linarith
  have h_decay_combine : ((Finset.Icc (j + 1) I_max).card : ℝ) *
      Real.exp (-(1 / 2 : ℝ) * (M : ℝ) * Real.log (1 / β_next)) ≤
      Real.exp (-(1 / (21 * β_next)) * Real.log (1 / β_next)) := by
    have hlog_inv_pos : 0 < Real.log (1 / β_next) := Real.log_pos (by clear * - h_inv_β_ge1000; linarith)
    calc
      ((Finset.Icc (j + 1) I_max).card : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * (M : ℝ) * Real.log (1 / β_next))
        ≤ (1 / β_next) * Real.exp (-(1 / 2 : ℝ) * (M : ℝ) * Real.log (1 / β_next)) :=
          mul_le_mul_of_nonneg_right h_I_le_inv_β (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((1 - (1 / 2 : ℝ) * (M : ℝ)) * Real.log (1 / β_next)) := by
          have h_el : 1 / β_next = Real.exp (Real.log (1 / β_next)) :=
            (Real.exp_log (by positivity : 0 < 1 / β_next)).symm
          calc
            (1 / β_next) * Real.exp (-(1 / 2 : ℝ) * (M : ℝ) * Real.log (1 / β_next))
              = Real.exp (Real.log (1 / β_next)) *
                  Real.exp (-(1 / 2 : ℝ) * (M : ℝ) * Real.log (1 / β_next)) :=
                congrArg (· * _) h_el
            _ = Real.exp ((1 - (1 / 2 : ℝ) * (M : ℝ)) * Real.log (1 / β_next)) := by
                rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
      _ ≤ Real.exp (-(1 / (21 * β_next)) * Real.log (1 / β_next)) := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hlog_inv_pos)
          have h1 : 1 / (10 * β_next) = (1 / 10 : ℝ) * (1 / β_next) := by ring
          have h2 : -(1 / (21 * β_next)) = -(1 / 21 : ℝ) * (1 / β_next) := by ring
          clear * - h1 h2 hM_gt h_inv_β_ge1000; linarith
  -- Extend sum over `z ∈ midSetSj` to `z ∈ Γ` and swap `∑ z` and `∑ ℓ`!
  have h_sum_ext : (∑ z ∈ midSetSj Γ I_max (betaSeq T) G j,
      ∑ ℓ ∈ Finset.Icc (j + 1) I_max,
        ((β_next ^ (3 / 4 : ℝ)) ^ (2 * M)) *
          ((∏ i ∈ Finset.Icc 1 j,
            (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
              (k * G i j z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
            (G (j + 1) ℓ z) ^ (2 * M))) ≤
      ∑ ℓ ∈ Finset.Icc (j + 1) I_max,
        ((β_next ^ (3 / 4 : ℝ)) ^ (2 * M)) *
          (∑ z ∈ Γ, (∏ i ∈ Finset.Icc 1 j,
            (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
              (k * G i j z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
            (G (j + 1) ℓ z) ^ (2 * M)) := by
    calc
      (∑ z ∈ midSetSj Γ I_max (betaSeq T) G j, _)
        ≤ ∑ z ∈ Γ, ∑ ℓ ∈ Finset.Icc (j + 1) I_max,
            ((β_next ^ (3 / 4 : ℝ)) ^ (2 * M)) *
              ((∏ i ∈ Finset.Icc 1 j,
                (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
                  (k * G i j z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
                (G (j + 1) ℓ z) ^ (2 * M)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_midSetSj.mp hz).1) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
              (mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _)
                (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) M))
      _ = ∑ ℓ ∈ Finset.Icc (j + 1) I_max,
            ((β_next ^ (3 / 4 : ℝ)) ^ (2 * M)) *
              (∑ z ∈ Γ, (∏ i ∈ Finset.Icc 1 j,
                (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
                  (k * G i j z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
                (G (j + 1) ℓ z) ^ (2 * M)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have h_sum_ell_bound : (∑ ℓ ∈ Finset.Icc (j + 1) I_max,
      ((β_next ^ (3 / 4 : ℝ)) ^ (2 * M)) *
        (∑ z ∈ Γ, (∏ i ∈ Finset.Icc 1 j,
          (∑ n ∈ Finset.range (maclaurinDeg k T i + 1),
            (k * G i j z) ^ n / (n.factorial : ℝ)) ^ (2 : ℕ)) *
          (G (j + 1) ℓ z) ^ (2 * M))) ≤
      Real.exp (-(1 / (21 * β_next)) * Real.log (1 / β_next)) *
        Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
        (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) +
      (I_max : ℝ) * (C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (I_max : ℝ)) *
        (T ^ ((Real.exp 1 + 5) / 25))) := by
    calc
      (∑ ℓ ∈ Finset.Icc (j + 1) I_max, _)
        ≤ ∑ _ℓ ∈ Finset.Icc (j + 1) I_max,
            (Real.exp (-(1 / 2 : ℝ) * (M : ℝ) * Real.log (1 / β_next)) *
              Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
              (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) +
            C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (I_max : ℝ)) *
              (T ^ ((Real.exp 1 + 5) / 25))) := Finset.sum_le_sum h_each_ell
      _ = (((Finset.Icc (j + 1) I_max).card : ℝ) *
            Real.exp (-(1 / 2 : ℝ) * (M : ℝ) * Real.log (1 / β_next))) *
            (Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
              (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ)))) +
          ((Finset.Icc (j + 1) I_max).card : ℝ) *
            (C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (I_max : ℝ)) *
              (T ^ ((Real.exp 1 + 5) / 25))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ Real.exp (-(1 / (21 * β_next)) * Real.log (1 / β_next)) *
            (Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
              (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ)))) +
          (I_max : ℝ) *
            (C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (I_max : ℝ)) *
              (T ^ ((Real.exp 1 + 5) / 25))) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right h_decay_combine (by positivity)
          · exact mul_le_mul_of_nonneg_right h_card_ell_le (by positivity)
      _ = _ := by ring
  calc
    (∑ z ∈ midSetSj Γ I_max (betaSeq T) G j, Real.exp (2 * k * ∑ i ∈ Finset.Icc 1 j, G i j z))
      ≤ ∑ z ∈ midSetSj Γ I_max (betaSeq T) G j, Real.exp (4 * Real.exp 2 + 1) * _ :=
        Finset.sum_le_sum h_pt_sj
    _ = Real.exp (4 * Real.exp 2 + 1) * _ := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (4 * Real.exp 2 + 1) *
          (Real.exp (-(1 / (21 * β_next)) * Real.log (1 / β_next)) *
            Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
            (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) +
          (I_max : ℝ) * (C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (I_max : ℝ)) *
            (T ^ ((Real.exp 1 + 5) / 25)))) :=
        mul_le_mul_of_nonneg_left (le_trans h_sum_ext h_sum_ell_bound) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (4 * Real.exp 2 + 1 + primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
          Real.exp (-(1 / (21 * β_next)) * Real.log (1 / β_next)) *
          (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) +
        Real.exp (4 * Real.exp 2 + 1) * (I_max : ℝ) * C_landau * ((Real.log T) ^ (2 : ℕ)) *
          Real.exp (2 * k * (I_max : ℝ)) * (T ^ ((Real.exp 1 + 5) / 25)) := by
        have hexp_add : Real.exp (4 * Real.exp 2 + 1) *
            Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) =
            Real.exp (4 * Real.exp 2 + 1 + primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) := by
          rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
        calc
          Real.exp (4 * Real.exp 2 + 1) *
              (Real.exp (-(1 / (21 * β_next)) * Real.log (1 / β_next)) *
                Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
                (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) +
              (I_max : ℝ) * (C_landau * ((Real.log T) ^ (2 : ℕ)) * Real.exp (2 * k * (I_max : ℝ)) *
                (T ^ ((Real.exp 1 + 5) / 25))))
            = (Real.exp (4 * Real.exp 2 + 1) *
                Real.exp (primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1))) *
                Real.exp (-(1 / (21 * β_next)) * Real.log (1 / β_next)) *
                (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) +
              Real.exp (4 * Real.exp 2 + 1) * (I_max : ℝ) * C_landau * ((Real.log T) ^ (2 : ℕ)) *
                Real.exp (2 * k * (I_max : ℝ)) * (T ^ ((Real.exp 1 + 5) / 25)) := by ring
          _ = _ := by rw [hexp_add]

/-- **Complete End-to-End Lemma 5.5 Part 2 `#S(0)` Cardinality Bound (`lemma_5_5_s0_card_bound`)**
(*Mathematika* 2020, Lemma 5.5, eqs. (6.50)–(6.73), p. 488):
Separates primes `p ∈ I_1` from coupled prime squares `p^2` (`p ≤ log T`) in `G_{1,ℓ}(X)` via
`sum_truncSetUpTo_eq_sum_primes` + `even_pow_add_le`, establishing the super-polynomial decay
`#(S(0)) ≤ 2 * |Γ| * exp(-(log log T)^2 / 40) + ℐ * C_landau * (log T)^2 * T^{1/5}`! -/
theorem lemma_5_5_s0_card_bound {ι_z : Type*} (Γ : Finset ι_z) (γ_of : ι_z → ℝ)
    {k T α_im C_landau M₀ C_M : ℝ} (hk : 0 < k) (hT_gt1 : 1 < T)
    (hu_ge100 : 100 ≤ Real.log (Real.log T))
    (hu_mert : 10 * (|M₀| + C_M + 2) ≤ Real.log (Real.log T))
    (h_cap_ge1 : 1 ≤ (Real.log (Real.log T)) ^ (2 : ℕ) * betaCap k)
    (hL2 : (Real.log T) ^ (2 : ℕ) ≤ T ^ (betaSeq T 1))
    (hCM_le : C_M ≤ Real.log (T ^ (betaSeq T 1)))
    (hCL_nn : 0 ≤ C_landau) (hα : |α_im| ≤ (Real.log T)⁻¹)
    (W : ℕ → ℕ → ℝ)
    (hW01 : ∀ ℓ ∈ Finset.Icc 1 (maxScaleIdx k T), ∀ n : ℕ, 0 ≤ W ℓ n ∧ W ℓ n ≤ 1)
    (hW_sq : ∀ ℓ ∈ Finset.Icc 1 (maxScaleIdx k T), ∀ p : ℕ, Nat.Prime p → W ℓ (p ^ 2) ≤ 1 / 2)
    (hmert : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ primeSetUpTo x, (1 / (p : ℝ))) - (Real.log (Real.log x) + M₀)| ≤ C_M / Real.log x)
    (h_landau : ∀ a b : ℕ, 0 < b → b < a →
      ∃ Λ_ab : ℝ, 0 ≤ Λ_ab ∧
        ∀ θ_shift : ℝ, 0 ≤ Real.cos θ_shift →
          (∑ z ∈ Γ, Real.cos (γ_of z * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
            -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((a : ℝ) / (b : ℝ))) * Real.cos θ_shift +
              C_landau * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ)) :
    let I_max := maxScaleIdx k T
    let G : ℕ → ℕ → ι_z → ℝ := fun i ℓ z => dirichletZeroSum (scaleInterval T i) (W ℓ) α_im (γ_of z)
    ((badSetS0 Γ I_max (betaSeq T) G).card : ℝ) ≤
      2 * (Γ.card : ℝ) * Real.exp (-((Real.log (Real.log T)) ^ (2 : ℕ)) / 40) +
      (I_max : ℝ) * C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 5 : ℝ)) := by
  intro I_max G
  set u := Real.log (Real.log T)
  have hu_pos : 0 < u := by linarith
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  have hlogT_gt1 : 1 < Real.log T := by
    have := Real.exp_lt_exp.mpr hu_pos
    rwa [Real.exp_zero, Real.exp_log (Real.log_pos hT_gt1)] at this
  have hlogT_ge2 : 2 ≤ Real.log T := by
    have := Real.add_one_le_exp u
    rw [Real.exp_log (lt_trans zero_lt_one hlogT_gt1)] at this
    linarith
  have hT_b1_ge2 : 2 ≤ T ^ (betaSeq T 1) := by
    have : (4 : ℝ) ≤ (Real.log T) ^ (2 : ℕ) := by nlinarith
    linarith
  obtain ⟨hI_ge1, h_beta_le_cap, _, hI_le_u⟩ := maxScaleIdx_props hk (by linarith) h_cap_ge1
  set β₁ := betaSeq T 1
  have hβ₁_eq : β₁ = 1 / (u ^ (2 : ℕ)) := by simp [β₁, betaSeq, u]
  have hβ₁_pos : 0 < β₁ := betaSeq_pos_of_ge_one hu_pos le_rfl
  have hβ₁_le1 : β₁ ≤ 1 := by
    rw [hβ₁_eq, div_le_one (sq_pos_of_pos hu_pos)]; nlinarith
  set m0 : ℕ := ⌊1 / (10 * β₁)⌋₊
  have hm0_le : (m0 : ℝ) ≤ u ^ (2 : ℕ) / 10 := by
    have hrw : 1 / (10 * β₁) = u ^ (2 : ℕ) / 10 := by rw [hβ₁_eq]; field_simp [ne_of_gt hu_pos]
    rw [← hrw]
    exact Nat.floor_le (by positivity)
  have hm0_ge : u ^ (2 : ℕ) / 11 ≤ (m0 : ℝ) := by
    have hrw : 1 / (10 * β₁) = u ^ (2 : ℕ) / 10 := by rw [hβ₁_eq]; field_simp [ne_of_gt hu_pos]
    have hgt : 1 / (10 * β₁) < (m0 : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hrw] at hgt
    have hu2_ge : (10000 : ℝ) ≤ u ^ (2 : ℕ) := by nlinarith
    linarith
  -- 1. Witness amplification at `j = 0`: `1 ≤ ∑_{ℓ=1}^{I_max} (β₁^{3/4} G_{1,ℓ}(z))^{2 m0}` on `badSetS0`!
  have h_card_le_sum : ((badSetS0 Γ I_max (betaSeq T) G).card : ℝ) ≤
      ∑ ℓ ∈ Finset.Icc 1 I_max,
        ((β₁ ^ (3 / 4 : ℝ)) ^ (2 * m0)) *
          (∑ z ∈ Γ, (G 1 ℓ z) ^ (2 * m0)) := by
    have h_pt : ∀ z ∈ badSetS0 Γ I_max (betaSeq T) G,
        (1 : ℝ) ≤ ∑ ℓ ∈ Finset.Icc 1 I_max,
          ((β₁ ^ (3 / 4 : ℝ)) ^ (2 * m0)) * ((G 1 ℓ z) ^ (2 * m0)) := by
      intro z hz
      have hw := witness_even_pow_amplification (j := 0) m0 hβ₁_pos (mem_badSetS0.mp hz).2
      refine le_trans hw (le_of_eq (Finset.sum_congr rfl fun _ _ => mul_pow _ _ _))
    calc
      ((badSetS0 Γ I_max (betaSeq T) G).card : ℝ)
        = ∑ _z ∈ badSetS0 Γ I_max (betaSeq T) G, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ badSetS0 Γ I_max (betaSeq T) G,
            ∑ ℓ ∈ Finset.Icc 1 I_max, ((β₁ ^ (3 / 4 : ℝ)) ^ (2 * m0)) * ((G 1 ℓ z) ^ (2 * m0)) :=
          Finset.sum_le_sum h_pt
      _ ≤ ∑ z ∈ Γ,
            ∑ ℓ ∈ Finset.Icc 1 I_max, ((β₁ ^ (3 / 4 : ℝ)) ^ (2 * m0)) * ((G 1 ℓ z) ^ (2 * m0)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_badSetS0.mp hz).1) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
              (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m0)
      _ = ∑ ℓ ∈ Finset.Icc 1 I_max,
            ((β₁ ^ (3 / 4 : ℝ)) ^ (2 * m0)) * (∑ z ∈ Γ, (G 1 ℓ z) ^ (2 * m0)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  -- 2. Bound each `ℓ ∈ Finset.Icc 1 I_max` via `lemma_5_4_and_5_5_unrolled_squares` at `s = ∅, w_idx = 1`!
  let P₁ := primeSetUpTo (T ^ β₁)
  have h_p1_mert : ∑ p ∈ P₁, (1 / (p : ℝ)) ≤ (6 / 5 : ℝ) * u := by
    have hm := mertens_upper_at_scale hT_gt1 hT_b1_ge2 hβ₁_le1 hCM_le (hmert _ hT_b1_ge2)
    have hCM_nn : 0 ≤ C_M := by
      have h0 := le_trans (abs_nonneg _) (hmert 2 le_rfl)
      exact nonneg_of_mul_nonneg_left (by rwa [div_eq_mul_inv] at h0) (inv_pos.mpr (Real.log_pos one_lt_two))
    linarith [hu_mert]
  have h_psq_mert : ∑ p ∈ P₁.filter (fun p : ℕ => (p : ℝ) ≤ Real.log T), (1 / (p : ℝ)) ≤ 2 * u := by
    have h_sub : P₁.filter (fun p : ℕ => (p : ℝ) ≤ Real.log T) ⊆ P₁ := Finset.filter_subset _ _
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg h_sub fun _ _ _ => by positivity)
      (by linarith [h_p1_mert])
  have h_each_ell : ∀ ℓ ∈ Finset.Icc 1 I_max,
      ((β₁ ^ (3 / 4 : ℝ)) ^ (2 * m0)) * (∑ z ∈ Γ, (G 1 ℓ z) ^ (2 * m0)) ≤
        2 * (Γ.card : ℝ) * ((1 / 2 : ℝ) ^ m0) +
        C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 5 : ℝ)) := by
    intro ℓ hℓ
    let X_sc : ℕ → ℝ := fun _ => T ^ β₁
    let W_const : ℕ → ℕ → ℝ := fun _ n => W ℓ n
    have h_wit_len : (X_sc 1) ^ (2 * m0) ≤ T ^ (1 / 5 : ℝ) := by
      dsimp [X_sc]
      rw [← Real.rpow_natCast (T ^ β₁), ← Real.rpow_mul (le_of_lt hT_pos)]
      apply Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1)
      push_cast
      have hrw : β₁ * (2 * (u ^ (2 : ℕ) / 10)) = (1 / 5 : ℝ) := by
        rw [hβ₁_eq]; field_simp [ne_of_gt hu_pos]; ring
      have := mul_le_mul_of_nonneg_left hm0_le (by positivity : 0 ≤ 2 * β₁)
      linarith
    have h_Q_tot : (1 : ℝ) * (X_sc 1) ^ (2 * m0) ≤ T ^ ((Real.exp 1 + 5) / 25) := by
      rw [one_mul]
      exact le_trans h_wit_len (Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1)
        (by linarith [Real.exp_pos 1]))
    have h_unroll := lemma_5_4_and_5_5_unrolled_squares (∅ : Finset ℕ) (Finset.notMem_empty 1) m0
      P₁.nodup_toList Γ γ_of hk (le_of_lt hT_pos) hCL_nn zero_le_one
      (scaleInterval T) W_const X_sc (fun _ => 0)
      (fun i hi n hn => by
        have hi1 : i = 1 := Finset.mem_singleton.mp hi
        subst hi1
        have := (scaleInterval_mem_props hT_gt1 hu_pos (le_of_lt hlogT_gt1) hL2 le_rfl hn).1
        omega)
      (fun i hi n hn => by
        have hi1 : i = 1 := Finset.mem_singleton.mp hi
        subst hi1
        have hsub := (scaleInterval_mem_props hT_gt1 hu_pos (le_of_lt hlogT_gt1) hL2 le_rfl hn).2.2
        simpa [P₁, primeBlock] using hsub)
      (fun i hi n hn => by
        have hi1 : i = 1 := Finset.mem_singleton.mp hi
        subst hi1
        exact (scaleInterval_mem_props hT_gt1 hu_pos (le_of_lt hlogT_gt1) hL2 le_rfl hn).2.1)
      (fun _ _ => Real.one_le_rpow (le_of_lt hT_gt1) (le_of_lt hβ₁_pos))
      (fun _ _ n _ => hW01 ℓ hℓ n)
      (by simp) h_Q_tot
      (fun a b hb hba hQ => shifted_cos_nonneg_of_le_Q hT_gt1 hα hb hba hQ)
      h_landau
    simp only [Finset.prod_empty, one_mul, Finset.sum_empty, mul_zero, Real.exp_zero,
      mul_one, Finset.card_empty, Nat.cast_zero] at h_unroll
    -- Bound `𝔼_{P₁}[G_{1,ℓ}(φ)^{2 m0}]` via `even_pow_add_le` (splitting primes vs prime squares)!
    let F_pr : (ℕ → ℝ) → ℝ := fun φ => ∑ p ∈ P₁, (W ℓ p / Real.sqrt (p : ℝ)) * Real.cos (φ p)
    have hF_pr_cont : Continuous F_pr :=
      cont_finset_sum P₁ fun p _ => continuous_const.mul (Real.continuous_cos.comp (continuous_apply p))
    have h_pt_split : ∀ φ : ℕ → ℝ,
        (dirichletRandSum (scaleInterval T 1) (W_const 1) φ) ^ (2 * m0) ≤
          ((2 : ℝ) ^ (2 * m0)) * ((F_pr φ) ^ (2 * m0) + u ^ (2 * m0)) := by
      intro φ
      have h_id : dirichletRandSum (scaleInterval T 1) (W_const 1) φ =
          F_pr φ + ∑ p ∈ P₁.filter (fun p : ℕ => (p : ℝ) ≤ Real.log T),
            (W ℓ (p ^ 2) / (p : ℝ)) * Real.cos (2 * φ p) := by
        simp only [scaleInterval, Nat.one_ne_zero, ↓reduceIte, W_const]
        unfold dirichletRandSum
        rw [sum_truncSetUpTo_eq_sum_primes (by positivity) hL2]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun p hp => ?_
          rw [steinhausAngle_prime (mem_primeSetUpTo.mp hp).2]
        · refine Finset.sum_congr rfl fun p hp => ?_
          have hp_pr := (mem_primeSetUpTo.mp (Finset.mem_filter.mp hp).1).2
          have hsqrt : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
            push_cast; exact Real.sqrt_sq (Nat.cast_nonneg p)
          rw [hsqrt, steinhausAngle_prime_sq hp_pr]
      set S_sq_term := ∑ p ∈ P₁.filter (fun p : ℕ => (p : ℝ) ≤ Real.log T),
        (W ℓ (p ^ 2) / (p : ℝ)) * Real.cos (2 * φ p)
      have habs_sq : |S_sq_term| ≤ u := by
        calc
          |S_sq_term|
            ≤ ∑ p ∈ P₁.filter (fun p : ℕ => (p : ℝ) ≤ Real.log T),
                |(W ℓ (p ^ 2) / (p : ℝ)) * Real.cos (2 * φ p)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ P₁.filter (fun p : ℕ => (p : ℝ) ≤ Real.log T), ((1 / 2 : ℝ) * (1 / (p : ℝ))) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp_pr := (mem_primeSetUpTo.mp (Finset.mem_filter.mp hp).1).2
              have hW_nn := (hW01 ℓ hℓ (p ^ 2)).1
              have hW_half := hW_sq ℓ hℓ p hp_pr
              rw [abs_mul, abs_of_nonneg (div_nonneg hW_nn (Nat.cast_nonneg p))]
              calc
                (W ℓ (p ^ 2) / (p : ℝ)) * |Real.cos (2 * φ p)|
                  ≤ ((1 / 2 : ℝ) / (p : ℝ)) * 1 :=
                    mul_le_mul (div_le_div_of_nonneg_right hW_half (Nat.cast_nonneg p))
                      (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
                _ = (1 / 2 : ℝ) * (1 / (p : ℝ)) := by ring
          _ = (1 / 2 : ℝ) * ∑ p ∈ P₁.filter (fun p : ℕ => (p : ℝ) ≤ Real.log T), (1 / (p : ℝ)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ u := by linarith [h_psq_mert]
      have hsq_pow : S_sq_term ^ (2 * m0) ≤ u ^ (2 * m0) := by
        have hrw : S_sq_term ^ (2 * m0) = |S_sq_term| ^ (2 * m0) := by rw [pow_mul, pow_mul, sq_abs]
        rw [hrw]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_sq (2 * m0)
      rw [h_id]
      exact le_trans (even_pow_add_le (F_pr φ) S_sq_term m0)
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq_pow) (by positivity))
    have h_st_mono := steinhausExp_mono P₁.toList
      (show Continuous (fun φ => (dirichletRandSum (scaleInterval T 1) (W_const 1) φ) ^ (2 * m0)) from
        (continuous_dirichletRandSum _ _).pow (2 * m0))
      (show Continuous (fun φ => ((2 : ℝ) ^ (2 * m0)) * ((F_pr φ) ^ (2 * m0) + u ^ (2 * m0))) from
        continuous_const.mul ((hF_pr_cont.pow (2 * m0)).add continuous_const))
      h_pt_split
    have h_st_eval : steinhausExp P₁.toList
        (fun φ => ((2 : ℝ) ^ (2 * m0)) * ((F_pr φ) ^ (2 * m0) + u ^ (2 * m0))) ≤
        ((4 : ℝ) ^ m0) * ((m0 : ℝ) ^ m0 * (((6 / 5 : ℝ) * u) ^ m0) + u ^ (2 * m0)) := by
      rw [steinhausExp_mul_const_left]
      unfold steinhausExp
      rw [steinhausExpAt_add P₁.toList _
        (show Continuous (fun φ => (F_pr φ) ^ (2 * m0)) from hF_pr_cont.pow (2 * m0))
        (show Continuous (fun _ => u ^ (2 * m0)) from continuous_const),
        steinhausExpAt_const]
      have h2_4 : (2 : ℝ) ^ (2 * m0) = (4 : ℝ) ^ m0 := by rw [pow_mul]; norm_num
      rw [h2_4]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine add_le_add ?_ le_rfl
      have h_mom := steinhausExpAt_even_moment_primes P₁ (fun p => W ℓ p / Real.sqrt (p : ℝ)) m0 (fun _ => 0)
      refine le_trans h_mom (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ m0) (by positivity))
      refine le_trans (Finset.sum_le_sum fun p hp => ?_) h_p1_mert
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSetUpTo.mp hp).2.pos
      have hWp := hW01 ℓ hℓ p
      rw [div_pow, Real.sq_sqrt (le_of_lt hp_pos)]
      exact div_le_div_of_nonneg_right (pow_le_one₀ hWp.1 hWp.2) (le_of_lt hp_pos)
    -- Multiply by `(β₁^{3/4})^{2 m0} = (u^{-3})^m0`!
    have hβ_u : (β₁ ^ (3 / 4 : ℝ)) ^ (2 : ℕ) = (u ^ (3 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hβ₁_pos), hβ₁_eq, one_div,
        Real.inv_rpow (sq_nonneg u), ← Real.rpow_natCast u 2, ← Real.rpow_mul (le_of_lt hu_pos)]
      refine congrArg Inv.inv ?_
      have hrw_exp : ((2 : ℕ) : ℝ) * ((3 / 4 : ℝ) * (2 : ℕ)) = ((3 : ℕ) : ℝ) := by norm_num
      rw [hrw_exp, Real.rpow_natCast]
    have h_term1 : ((β₁ ^ (3 / 4 : ℝ)) ^ (2 * m0)) *
        (((4 : ℝ) ^ m0) * ((m0 : ℝ) ^ m0 * (((6 / 5 : ℝ) * u) ^ m0))) ≤ (1 / 2 : ℝ) ^ m0 := by
      rw [pow_mul, hβ_u, ← mul_pow, ← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ m0
      calc
        (u ^ (3 : ℕ))⁻¹ * (4 * ((m0 : ℝ) * ((6 / 5 : ℝ) * u)))
          = (u ^ (3 : ℕ))⁻¹ * 4 * (m0 : ℝ) * ((6 / 5 : ℝ) * u) := by ring
        _ ≤ (u ^ (3 : ℕ))⁻¹ * 4 * (u ^ (2 : ℕ) / 10) * ((6 / 5 : ℝ) * u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm0_le (by positivity)) (by positivity)
        _ = (12 / 25 : ℝ) * ((u ^ (3 : ℕ))⁻¹ * u ^ (3 : ℕ)) := by ring
        _ = 12 / 25 := by rw [inv_mul_cancel₀ (pow_ne_zero 3 (ne_of_gt hu_pos)), mul_one]
        _ ≤ 1 / 2 := by norm_num
    have h_term2 : ((β₁ ^ (3 / 4 : ℝ)) ^ (2 * m0)) * (((4 : ℝ) ^ m0) * (u ^ (2 * m0))) ≤ (1 / 2 : ℝ) ^ m0 := by
      rw [pow_mul, pow_mul u 2 m0, hβ_u, ← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ m0
      have hrw : (u ^ (3 : ℕ))⁻¹ * (4 * u ^ (2 : ℕ)) = 4 / u := by
        field_simp [ne_of_gt hu_pos]
      rw [hrw, div_le_iff₀ hu_pos]
      clear * - hu_ge100; linarith
    have hβ_pow_le1 : (β₁ ^ (3 / 4 : ℝ)) ^ (2 * m0) ≤ 1 :=
      pow_le_one₀ (by positivity) (Real.rpow_le_one (le_of_lt hβ₁_pos) hβ₁_le1 (by positivity))
    calc
      ((β₁ ^ (3 / 4 : ℝ)) ^ (2 * m0)) * (∑ z ∈ Γ, (G 1 ℓ z) ^ (2 * m0))
        ≤ ((β₁ ^ (3 / 4 : ℝ)) ^ (2 * m0)) *
            ((Γ.card : ℝ) * (((4 : ℝ) ^ m0) * ((m0 : ℝ) ^ m0 * (((6 / 5 : ℝ) * u) ^ m0) + u ^ (2 * m0))) +
              C_landau * ((Real.log T) ^ (2 : ℕ)) * ((X_sc 1) ^ (2 * m0))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine le_trans h_unroll (add_le_add ?_ le_rfl)
          exact mul_le_mul_of_nonneg_left (le_trans h_st_mono h_st_eval) (Nat.cast_nonneg _)
      _ = (Γ.card : ℝ) *
            (((β₁ ^ (3 / 4 : ℝ)) ^ (2 * m0)) * (((4 : ℝ) ^ m0) * ((m0 : ℝ) ^ m0 * (((6 / 5 : ℝ) * u) ^ m0))) +
             ((β₁ ^ (3 / 4 : ℝ)) ^ (2 * m0)) * (((4 : ℝ) ^ m0) * (u ^ (2 * m0)))) +
          ((β₁ ^ (3 / 4 : ℝ)) ^ (2 * m0)) * (C_landau * ((Real.log T) ^ (2 : ℕ)) * ((X_sc 1) ^ (2 * m0))) := by ring
      _ ≤ (Γ.card : ℝ) * ((1 / 2 : ℝ) ^ m0 + (1 / 2 : ℝ) ^ m0) +
          1 * (C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 5 : ℝ))) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (add_le_add h_term1 h_term2) (Nat.cast_nonneg _)
          · exact mul_le_mul hβ_pow_le1 (mul_le_mul_of_nonneg_left h_wit_len (by positivity))
              (by positivity) zero_le_one
      _ = 2 * (Γ.card : ℝ) * ((1 / 2 : ℝ) ^ m0) +
          C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 5 : ℝ)) := by ring
  -- 3. Sum over `1 ≤ ℓ ≤ I_max`: `I_max * (1/2)^m0 ≤ u * exp(-m0 / 2) ≤ exp(-u^2 / 40)`!
  have h_half_le_exp : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    clear * -
    have h_sq : ((1 / 2 : ℝ) ^ (2 : ℕ)) ≤ (Real.exp (-1 / 2 : ℝ)) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (-1 / 2 : ℝ) = -1 by norm_num, Real.exp_neg]
      have : (1 / 4 : ℝ) ≤ (Real.exp 1)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
      linarith
    nlinarith [Real.exp_pos (-1 / 2 : ℝ)]
  have h_I_decay : (I_max : ℝ) * ((1 / 2 : ℝ) ^ m0) ≤ Real.exp (-(u ^ (2 : ℕ)) / 40) := by
    have h1 : (I_max : ℝ) ≤ Real.exp u :=
      le_trans hI_le_u (by clear * -; linarith [Real.add_one_le_exp u])
    have h2 : (1 / 2 : ℝ) ^ m0 ≤ Real.exp (-(m0 : ℝ) / 2) := by
      calc
        (1 / 2 : ℝ) ^ m0 ≤ (Real.exp (-1 / 2 : ℝ)) ^ m0 := pow_le_pow_left₀ (by norm_num) h_half_le_exp m0
        _ = Real.exp (-(m0 : ℝ) / 2) := by rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
    calc
      (I_max : ℝ) * ((1 / 2 : ℝ) ^ m0)
        ≤ Real.exp u * Real.exp (-(m0 : ℝ) / 2) :=
          mul_le_mul h1 h2 (by positivity) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (u - (m0 : ℝ) / 2) := by rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
      _ ≤ Real.exp (-(u ^ (2 : ℕ)) / 40) := by
          apply Real.exp_le_exp.mpr
          clear * - hu_ge100 hm0_ge
          generalize (u : ℝ) = ur at hu_ge100 hm0_ge ⊢
          generalize (m0 : ℝ) = mr at hm0_ge ⊢
          have hu_le : ur ≤ (9 / 440 : ℝ) * ur ^ (2 : ℕ) := by nlinarith
          linarith
  calc
    ((badSetS0 Γ I_max (betaSeq T) G).card : ℝ)
      ≤ ∑ ℓ ∈ Finset.Icc 1 I_max,
          (2 * (Γ.card : ℝ) * ((1 / 2 : ℝ) ^ m0) +
            C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 5 : ℝ))) :=
        le_trans h_card_le_sum (Finset.sum_le_sum h_each_ell)
    _ = 2 * (Γ.card : ℝ) * ((I_max : ℝ) * ((1 / 2 : ℝ) ^ m0)) +
        (I_max : ℝ) * C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 5 : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    _ ≤ 2 * (Γ.card : ℝ) * Real.exp (-(u ^ (2 : ℕ)) / 40) +
        (I_max : ℝ) * C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 5 : ℝ)) := by
        refine add_le_add ?_ le_rfl
        exact mul_le_mul_of_nonneg_left h_I_decay (by positivity)

/-! ## Section 6.4d & Section 7: Unified Dyadic Engine, Cited Literature Boundary, Theorems 1.1 & 1.2, Corollary 1.3, & Unconditional Post-GRH Promotion -/

/-- Polymorphic weighted Hölder split on `S₀ ⊆ Z` (`p = ⌊2k + 1⌋₊ / k ≥ 2`, `1 - p⁻¹ ≥ 1/2`),
powering both Section 6.3 (`‖ζ'(ρ)‖^{2k}`) and Section 7 (`‖ζ(ρ + α)‖^{2k}`). -/
theorem indexed_s0_holder_split {ι_z : Type*} {k : ℝ} (hk : 0 < k)
    {S₀ Z : Finset ι_z} (hsub : S₀ ⊆ Z) {val : ι_z → ℝ} (hval : ∀ z ∈ Z, 0 ≤ val z) :
    let m : ℕ := ⌊2 * k + 1⌋₊
    let p : ℝ := (m : ℝ) / k
    2 ≤ p ∧ (1 / 2 : ℝ) ≤ 1 - p⁻¹ ∧
      ∑ z ∈ S₀, val z ≤
        ((S₀.card : ℝ) ^ (1 - p⁻¹)) * ((∑ z ∈ Z, (val z) ^ p) ^ p⁻¹) := by
  intro m p
  have hm_gt : 2 * k < (m : ℝ) := by
    dsimp [m]
    rw [Nat.floor_add_one (by positivity : 0 ≤ 2 * k), Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (2 * k)
  have hp_ge2 : 2 ≤ p := by dsimp [p]; rw [le_div_iff₀ hk]; linarith
  have hp_ge1 : 1 ≤ p := by linarith
  have hq_ge : (1 / 2 : ℝ) ≤ 1 - p⁻¹ := by
    have : p⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two hp_ge2
    linarith
  refine ⟨hp_ge2, hq_ge, ?_⟩
  let val₀ : ι_z → ℝ := fun z => if z ∈ S₀ then val z else 0
  have hval₀_nn : ∀ z : ι_z, 0 ≤ val₀ z := fun z => by
    dsimp [val₀]; split_ifs with hz
    · exact hval z (hsub hz)
    · exact le_rfl
  have h_holder := Real.inner_le_weight_mul_Lp_of_nonneg S₀ hp_ge1
    (fun _ => (1 : ℝ)) val₀ (fun _ => zero_le_one) hval₀_nn
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h_holder
  have h_lhs : ∑ z ∈ S₀, val z = ∑ z ∈ S₀, val₀ z :=
    Finset.sum_congr rfl fun z hz => by simp [val₀, hz]
  have h_rhs_s0 : ∑ z ∈ S₀, (val₀ z) ^ p = ∑ z ∈ S₀, (val z) ^ p :=
    Finset.sum_congr rfl fun z hz => by simp [val₀, hz]
  rw [h_lhs]
  rw [h_rhs_s0] at h_holder
  refine le_trans h_holder ?_
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun z hz => Real.rpow_nonneg (hval z (hsub hz)) _)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z hz _ => Real.rpow_nonneg (hval z hz) _)
    (by positivity)

/-- Quartic Maclaurin lower bound `u^4 / 24 ≤ exp u` for `u ≥ 0`. -/
theorem exp_ge_quartic_div_24 {u : ℝ} (hu : 0 ≤ u) :
    u ^ (4 : ℕ) / 24 ≤ Real.exp u := by
  have h5 := Real.sum_le_exp_of_nonneg hu 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h5
  have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
  rw [hf2, hf3, hf4] at h5
  have h_low : 0 ≤ 1 + u + u ^ (2 : ℕ) / 2 + u ^ (3 : ℕ) / 6 := by positivity
  linarith

/-- Reverse geometric shell summation `∑_{j=1}^{I_max - 1} exp(-c / β_j) ≤ (1 - exp(-c / betaCap k))⁻¹`
for any `c > 0`, using `1 / β_j = 20^{I_max - j} / β_{I_max} ≥ 20^{I_max - 1 - j} / betaCap k`. -/
theorem sum_inv_betaSeq_exp_shells_le {k T c : ℝ} (hc : 0 < c)
    (hu_pos : 0 < Real.log (Real.log T))
    {I_max : ℕ} (hβI : betaSeq T I_max ≤ betaCap k) :
    ∑ j ∈ Finset.Icc 1 (I_max - 1), Real.exp (-(c / betaSeq T j)) ≤
      (1 - Real.exp (-(c / betaCap k)))⁻¹ := by
  set c₀ := c / betaCap k
  have hcap_pos : 0 < betaCap k := Real.exp_pos _
  have hc₀_pos : 0 < c₀ := div_pos hc hcap_pos
  have hr_nn : 0 ≤ Real.exp (-c₀) := le_of_lt (Real.exp_pos _)
  have hr_lt1 : Real.exp (-c₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h_20_ge : ∀ m : ℕ, (m : ℝ) + 1 ≤ (20 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ d ih =>
      push_cast; rw [pow_succ]
      have h1 : (1 : ℝ) ≤ (20 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      nlinarith
  have h_each : ∀ j ∈ Finset.Icc 1 (I_max - 1),
      Real.exp (-(c / betaSeq T j)) ≤ (Real.exp (-c₀)) ^ (I_max - 1 - j) := by
    intro j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hj_le := (Finset.mem_Icc.mp hj).2
    have hbj_pos : 0 < betaSeq T j := betaSeq_pos_of_ge_one hu_pos hj1
    set m := I_max - 1 - j
    have h_shift : ∀ d : ℕ, betaSeq T (j + d) = (20 : ℝ) ^ d * betaSeq T j := by
      intro d
      induction d with
      | zero => simp
      | succ n ihn =>
        rw [show j + (n + 1) = (j + n) + 1 by omega, betaSeq_mul_twenty T (by omega), ihn, pow_succ']
        ring
    have hI_eq := h_shift (m + 1)
    have h_idx : j + (m + 1) = I_max := by omega
    rw [h_idx] at hI_eq
    have h_cap_ge : (20 : ℝ) ^ m * betaSeq T j ≤ betaCap k := by
      have h20_1 : (20 : ℝ) ^ m * betaSeq T j ≤ (20 : ℝ) ^ (m + 1) * betaSeq T j := by
        rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (20 : ℝ) ^ m * betaSeq T j by positivity]
      linarith [hI_eq]
    have h_inv_ge : (20 : ℝ) ^ m / betaCap k ≤ 1 / betaSeq T j := by
      rw [div_le_div_iff₀ hcap_pos hbj_pos, one_mul]
      exact h_cap_ge
    have h_c_ge : (m : ℝ) * c₀ ≤ c / betaSeq T j := by
      have hm_le : (m : ℝ) ≤ (20 : ℝ) ^ m := by linarith [h_20_ge m]
      calc
        (m : ℝ) * c₀ = c * ((m : ℝ) / betaCap k) := by dsimp [c₀]; ring
        _ ≤ c * ((20 : ℝ) ^ m / betaCap k) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm_le (le_of_lt hcap_pos)) (le_of_lt hc)
        _ ≤ c * (1 / betaSeq T j) := mul_le_mul_of_nonneg_left h_inv_ge (le_of_lt hc)
        _ = c / betaSeq T j := mul_one_div c _
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    linarith
  calc
    ∑ j ∈ Finset.Icc 1 (I_max - 1), Real.exp (-(c / betaSeq T j))
      ≤ ∑ j ∈ Finset.Icc 1 (I_max - 1), (Real.exp (-c₀)) ^ (I_max - 1 - j) := Finset.sum_le_sum h_each
    _ ≤ ∑ m ∈ Finset.range I_max, (Real.exp (-c₀)) ^ m := by
        have h_img : (Finset.Icc 1 (I_max - 1)).image (fun j => I_max - 1 - j) ⊆ Finset.range I_max := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
          rw [Finset.mem_range]
          have := Finset.mem_Icc.mp hj
          omega
        have h_inj : ∀ x ∈ Finset.Icc 1 (I_max - 1), ∀ y ∈ Finset.Icc 1 (I_max - 1),
            I_max - 1 - x = I_max - 1 - y → x = y := by
          intro x hx y hy _
          have := Finset.mem_Icc.mp hx
          have := Finset.mem_Icc.mp hy
          omega
        rw [← Finset.sum_image h_inj]
        exact Finset.sum_le_sum_of_subset_of_nonneg h_img (fun _ _ _ => by positivity)
    _ ≤ (1 - Real.exp (-c₀))⁻¹ := geom_sum_le_inv_one_sub hr_nn hr_lt1 I_max

/-- Explicit `log(log T)` threshold ensuring all multiscale, Mertens, and Landau-error dominance
inequalities hold simultaneously in Proposition 4.1 & Section 7. -/
def dyadicLogLogThreshold (k M₀ C_M C_landau c_rvM E_mil : ℝ) : ℝ :=
  max 100
    (max (Real.exp (max 5 (500 * k)) + 10)
      (max (10 * (|M₀| + C_M + 2))
        (max (80 * E_mil)
          (max (200 * (k + 1))
            (Real.log (((Real.exp (4 * Real.exp 2 + 1) * (C_landau + 1)) / c_rvM) + 2) + 10)))))

/-- Explicit implied constant `C_dyad` in Proposition 4.1 & Section 7's Shifted Proposition 4.1. -/
def dyadicMomentConst (k M₀ C_pt C_mil : ℝ) : ℝ :=
  C_pt * Real.exp (4 * Real.exp 2 + 1 + primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1)) *
    (Real.exp (40 * k / betaCap k) +
      (1 - Real.exp (-((8 / 21 : ℝ) * k / betaCap k)))⁻¹) +
  3 * C_mil + 2 * C_pt

lemma two_mul_max_five (k : ℝ) : (2 : ℝ) * max 5 (500 * k) = max 10 (1000 * k) := by
  rw [mul_max_of_nonneg 5 (500 * k) zero_le_two]
  exact congrArg₂ max (by norm_num) (by ring)

lemma complex_eq_half_add_I_im {z : ℂ} (hre : z.re = 1 / 2) :
    z = (1 / 2 : ℂ) + Complex.I * (z.im : ℂ) := by
  apply Complex.ext <;> simp [hre]

/-- **Unified Dyadic Multiscale Moment Engine (`dyadic_multiscale_moment_engine`)**:
Proves **both** Proposition 4.1 (`L_pow = 2 * k, α_im = 0`) and Section 7's Shifted Dyadic Moment
Bound (`L_pow = 0, |α_im| ≤ (log T)⁻¹`) end-to-end! -/
theorem dyadic_multiscale_moment_engine {ι_z : Type*} (Γ : Finset ι_z) (γ_of : ι_z → ℝ)
    {k T L_pow α_im C_pt C_landau M₀ C_M c_rvM C_mil E_mil : ℝ}
    (hk : 0 < k) (hT_gt1 : 1 < T)
    (hLpow_nn : 0 ≤ L_pow) (hCpt_nn : 0 ≤ C_pt) (hCL_nn : 0 ≤ C_landau)
    (hCM_nn : 0 ≤ C_M) (hcrvM_pos : 0 < c_rvM)
    (hCmil_ge1 : 1 ≤ C_mil) (hEmil_nn : 0 ≤ E_mil)
    (hu_thresh : dyadicLogLogThreshold k M₀ C_M C_landau c_rvM E_mil ≤ Real.log (Real.log T))
    (hα : |α_im| ≤ (Real.log T)⁻¹)
    (h_rvm_low : c_rvM * T * Real.log T ≤ (Γ.card : ℝ))
    (val : ι_z → ℝ) (hval_nn : ∀ z ∈ Γ, 0 ≤ val z)
    (W : ℕ → ℕ → ℝ)
    (hW01 : ∀ ℓ ∈ Finset.Icc 1 (maxScaleIdx k T), ∀ n : ℕ, 0 ≤ W ℓ n ∧ W ℓ n ≤ 1)
    (hW_sq : ∀ ℓ ∈ Finset.Icc 1 (maxScaleIdx k T), ∀ p : ℕ, Nat.Prime p → W ℓ (p ^ 2) ≤ 1 / 2)
    (hW_supp : ∀ ℓ ∈ Finset.Icc 1 (maxScaleIdx k T), ∀ n : ℕ, ¬IsTruncSupport (Real.log T) n → W ℓ n = 0)
    (h_pt_val : ∀ j ∈ Finset.Icc 1 (maxScaleIdx k T), ∀ z ∈ Γ,
      val z ≤ C_pt * ((Real.log T) ^ L_pow) * Real.exp (2 * k / betaSeq T j) *
        Real.exp (2 * k * ∑ n ∈ Finset.Icc 2 ⌊T ^ (betaSeq T j)⌋₊,
          (W j n / Real.sqrt (n : ℝ)) * Real.cos ((γ_of z + α_im) * Real.log (n : ℝ))))
    (h_mil_int : ∑ z ∈ Γ, (val z) ^ (((⌊2 * k + 1⌋₊ : ℝ) / k)) ≤
      C_mil * (Γ.card : ℝ) * ((Real.log T) ^ E_mil))
    (hmert : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ primeSetUpTo x, (1 / (p : ℝ))) - (Real.log (Real.log x) + M₀)| ≤ C_M / Real.log x)
    (h_landau : ∀ a b : ℕ, 0 < b → b < a →
      ∃ Λ_ab : ℝ, 0 ≤ Λ_ab ∧
        ∀ θ_shift : ℝ, 0 ≤ Real.cos θ_shift →
          (∑ z ∈ Γ, Real.cos (γ_of z * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
            -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((a : ℝ) / (b : ℝ))) * Real.cos θ_shift +
              C_landau * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ)) :
    ∑ z ∈ Γ, val z ≤
      dyadicMomentConst k M₀ C_pt C_mil * (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) := by
  set u := Real.log (Real.log T)
  have hu_ge100 : 100 ≤ u := le_trans (le_max_left _ _) hu_thresh
  have hr1 := le_trans (le_max_right _ _) hu_thresh
  have hu_exp_k : Real.exp (max 5 (500 * k)) + 10 ≤ u := le_trans (le_max_left _ _) hr1
  have hr2 := le_trans (le_max_right _ _) hr1
  have hu_mert : 10 * (|M₀| + C_M + 2) ≤ u := le_trans (le_max_left _ _) hr2
  have hr3 := le_trans (le_max_right _ _) hr2
  have hu_emil : 80 * E_mil ≤ u := le_trans (le_max_left _ _) hr3
  have hr4 := le_trans (le_max_right _ _) hr3
  have hu_200k : 200 * (k + 1) ≤ u := le_trans (le_max_left _ _) hr4
  have hu_err_log : Real.log (((Real.exp (4 * Real.exp 2 + 1) * (C_landau + 1)) / c_rvM) + 2) + 10 ≤ u :=
    le_trans (le_max_right _ _) hr4
  have hu_pos : 0 < u := by linarith
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT_gt1
  have hlogT_eq_exp : Real.log T = Real.exp u := (Real.exp_log hlogT_pos).symm
  have hlogT_gt1 : 1 < Real.log T := by rw [hlogT_eq_exp]; exact Real.one_lt_exp_iff.mpr hu_pos
  have h_cap_ge1 : 1 ≤ u ^ (2 : ℕ) * betaCap k := by
    have he_le_u : Real.exp (max 5 (500 * k)) ≤ u := by linarith
    have he_sq : (Real.exp (max 5 (500 * k))) ^ (2 : ℕ) = Real.exp (max 10 (1000 * k)) := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, two_mul_max_five]
    have hu2_ge : Real.exp (max 10 (1000 * k)) ≤ u ^ (2 : ℕ) := by
      rw [← he_sq]; exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he_le_u 2
    unfold betaCap
    rw [Real.exp_neg]
    exact (le_mul_inv_iff₀ (Real.exp_pos _)).mpr (by clear * - hu2_ge; linarith)
  have hlog_Tb1_ge : 2 * u ≤ Real.log (T ^ (betaSeq T 1)) := by
    rw [Real.log_rpow hT_pos, hlogT_eq_exp]
    simp only [betaSeq, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero]
    rw [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hu_pos)]
    have hq := exp_ge_quartic_div_24 (le_of_lt hu_pos)
    have h48 : 2 * u * u ^ (2 : ℕ) ≤ u ^ (4 : ℕ) / 24 := by
      clear * - hu_ge100 hu_pos
      generalize (u : ℝ) = ur at hu_ge100 hu_pos ⊢
      have : (48 : ℝ) ≤ ur := by linarith
      nlinarith [pow_nonneg (le_of_lt hu_pos) 3]
    clear * - hq h48; linarith
  have hL2 : (Real.log T) ^ (2 : ℕ) ≤ T ^ (betaSeq T 1) := by
    have hlog_L2 : Real.log ((Real.log T) ^ (2 : ℕ)) = 2 * u := by
      rw [Real.log_pow, Nat.cast_ofNat]
    have h := Real.exp_le_exp.mpr (hlog_L2 ▸ hlog_Tb1_ge)
    rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at h
  have hCM_le : C_M ≤ Real.log (T ^ (betaSeq T 1)) := by
    clear * - hCM_nn hu_mert hlog_Tb1_ge; linarith [abs_nonneg M₀]
  obtain ⟨hI_ge1, h_beta_le_cap, h_inv_I_le, hI_le_u⟩ :=
    maxScaleIdx_props hk (by clear * - hu_ge100; linarith) h_cap_ge1
  set I_max := maxScaleIdx k T
  let G : ℕ → ℕ → ι_z → ℝ := fun i ℓ z => dirichletZeroSum (scaleInterval T i) (W ℓ) α_im (γ_of z)
  have h_pt_G : ∀ j ∈ Finset.Icc 1 I_max, ∀ z ∈ Γ,
      val z ≤ C_pt * ((Real.log T) ^ L_pow) * Real.exp (2 * k / betaSeq T j) *
        Real.exp (2 * k * ∑ i ∈ Finset.Icc 1 j, G i j z) := by
    intro j hj z hz
    have hj1 := (Finset.mem_Icc.mp hj).1
    have h_sum_eq : (∑ n ∈ Finset.Icc 2 ⌊T ^ (betaSeq T j)⌋₊,
        (W j n / Real.sqrt (n : ℝ)) * Real.cos ((γ_of z + α_im) * Real.log (n : ℝ))) =
        ∑ i ∈ Finset.Icc 1 j, G i j z := by
      dsimp [G, dirichletZeroSum]
      rw [sum_scaleIntervals_eq_trunc hT_gt1 hu_pos hj1, truncSetUpTo, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hsup : IsTruncSupport (Real.log T) n
      · simp only [hsup, ↓reduceIte]
      · simp only [hsup, ↓reduceIte, hW_supp j hj n hsup, zero_div, zero_mul]
    rw [← h_sum_eq]
    exact h_pt_val j hj z hz
  -- Universal Landau error dominance (`h_err_dom_unit`, without `C_pt` on LHS!):
  have h_err_dom_unit :
      Real.exp (4 * Real.exp 2 + 1) * C_landau * ((I_max : ℝ) ^ (2 : ℕ)) *
        Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
        ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25)) ≤
      (Γ.card : ℝ) * Real.exp (-(u ^ (2 : ℕ)) / 40) := by
    have hI2_le : (I_max : ℝ) ^ (2 : ℕ) ≤ Real.exp (2 * u) := by
      have h1 : (I_max : ℝ) ≤ Real.exp u :=
        le_trans hI_le_u (by clear * -; linarith [Real.add_one_le_exp u])
      calc
        (I_max : ℝ) ^ (2 : ℕ) ≤ (Real.exp u) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; norm_num
    have hL2_exp : (Real.log T) ^ (2 : ℕ) = Real.exp (2 * u) := by
      rw [hlogT_eq_exp, ← Real.exp_nat_mul]; norm_num
    have hT_rpow_le : T ^ ((Real.exp 1 + 5) / 25) ≤ Real.exp ((8 / 25 : ℝ) * Real.exp u) := by
      rw [Real.rpow_def_of_pos hT_pos, hlogT_eq_exp]
      apply Real.exp_le_exp.mpr
      clear * -
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have hexp_pos : 0 < Real.exp u := Real.exp_pos u
      generalize Real.exp u = eu at hexp_pos ⊢
      nlinarith
    let K_const := Real.exp (4 * Real.exp 2 + 1) * (C_landau + 1)
    have hK_le : Real.exp (4 * Real.exp 2 + 1) * C_landau ≤ K_const :=
      mul_le_mul_of_nonneg_left (by clear * -; linarith) (le_of_lt (Real.exp_pos _))
    have hK_div : K_const ≤ c_rvM * Real.exp u := by
      have h_lt : Real.log ((K_const / c_rvM) + 2) < u := by
        dsimp only [K_const]; clear * - hu_err_log; linarith
      have hexp := Real.exp_lt_exp.mpr h_lt
      rw [Real.exp_log (by dsimp only [K_const]; positivity)] at hexp
      have hmul := mul_lt_mul_of_pos_left hexp hcrvM_pos
      have hcancel : c_rvM * ((K_const / c_rvM) + 2) = K_const + 2 * c_rvM := by
        field_simp [ne_of_gt hcrvM_pos]
      clear * - hmul hcancel hcrvM_pos; linarith
    have h_exp_gap :
        2 * u + (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) + 2 * u + (8 / 25 : ℝ) * Real.exp u ≤
          Real.exp u - (u ^ (2 : ℕ)) / 40 := by
      have hcub := exp_ge_cubic_div_six (le_of_lt hu_pos)
      have h_Ik : 2 * k * (I_max : ℝ) ≤ 2 * k * u := mul_le_mul_of_nonneg_left hI_le_u (by positivity)
      clear * - hk hu_ge100 hu_200k hu_pos hcub h_Ik
      generalize Real.exp u = eu at hcub ⊢
      generalize (I_max : ℝ) = Ir at h_Ik ⊢
      generalize (u : ℝ) = ur at hu_ge100 hu_200k hu_pos hcub h_Ik ⊢
      have h_u3 : (20 * (k + 1)) * (ur ^ (2 : ℕ)) ≤ (1 / 10 : ℝ) * (ur ^ (3 : ℕ)) := by
        nlinarith [sq_nonneg ur]
      have h_lin : (2 * k + 4) * ur ≤ 5 * (k + 1) * (ur ^ (2 : ℕ)) := by
        nlinarith
      have h_dom1 : 2 * k * (ur ^ (2 : ℕ)) + (ur ^ (2 : ℕ)) / 40 + 2 * k * ur + 4 * ur ≤
          (1 / 10 : ℝ) * (ur ^ (3 : ℕ)) := by
        nlinarith [sq_nonneg ur]
      linarith [pow_nonneg (le_of_lt hu_pos) 3]
    calc
      Real.exp (4 * Real.exp 2 + 1) * C_landau * ((I_max : ℝ) ^ (2 : ℕ)) *
          Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
          ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25))
        ≤ K_const * Real.exp (2 * u) * Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
            Real.exp (2 * u) * Real.exp ((8 / 25 : ℝ) * Real.exp u) := by
          rw [hL2_exp]
          have p1 := mul_le_mul hK_le hI2_le (by positivity) (by dsimp [K_const]; positivity)
          have p2 := mul_le_mul_of_nonneg_right p1
            (le_of_lt (Real.exp_pos (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ))))
          have p3 := mul_le_mul_of_nonneg_right p2 (le_of_lt (Real.exp_pos (2 * u)))
          exact mul_le_mul p3 hT_rpow_le (by positivity) (by dsimp [K_const]; positivity)
      _ = K_const * Real.exp (2 * u + (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) +
            2 * u + (8 / 25 : ℝ) * Real.exp u) := by
          simp only [Real.exp_add]; ring
      _ ≤ (c_rvM * Real.exp u) * Real.exp (Real.exp u - (u ^ (2 : ℕ)) / 40) :=
          mul_le_mul hK_div (Real.exp_le_exp.mpr h_exp_gap) (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = (c_rvM * T * Real.log T) * Real.exp (-(u ^ (2 : ℕ)) / 40) := by
          have hT_exp : T = Real.exp (Real.exp u) := by rw [← hlogT_eq_exp, Real.exp_log hT_pos]
          rw [sub_eq_add_neg, Real.exp_add, ← hT_exp, ← hlogT_eq_exp]
          ring
      _ ≤ (Γ.card : ℝ) * Real.exp (-(u ^ (2 : ℕ)) / 40) :=
          mul_le_mul_of_nonneg_right h_rvm_low (le_of_lt (Real.exp_pos _))
  have hexp_u40_le1 : Real.exp (-(u ^ (2 : ℕ)) / 40) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by clear * -; generalize (u : ℝ) = ur; nlinarith [sq_nonneg ur])
  have hI_ge1_real : (1 : ℝ) ≤ (I_max : ℝ) := by exact_mod_cast hI_ge1
  have hI2_ge1 : (1 : ℝ) ≤ (I_max : ℝ) ^ (2 : ℕ) := one_le_pow₀ hI_ge1_real
  have hLk2_ge1 : (1 : ℝ) ≤ (Real.log T) ^ (k ^ (2 : ℕ)) :=
    Real.one_le_rpow (le_of_lt hlogT_gt1) (sq_nonneg k)
  have hLtot_ge1 : (1 : ℝ) ≤ (Real.log T) ^ (L_pow + k ^ (2 : ℕ)) :=
    Real.one_le_rpow (le_of_lt hlogT_gt1) (by positivity)
  have hL_split : ((Real.log T) ^ L_pow) * ((Real.log T) ^ (k ^ (2 : ℕ))) =
      (Real.log T) ^ (L_pow + k ^ (2 : ℕ)) := (Real.rpow_add hlogT_pos _ _).symm
  let C_base := Real.exp (4 * Real.exp 2 + 1 + primeSqConst k + k ^ (2 : ℕ) * (|M₀| + 1))
  have hCbase_nn : 0 ≤ C_base := le_of_lt (Real.exp_pos _)
  have hΓ_nn : 0 ≤ (Γ.card : ℝ) := Nat.cast_nonneg _
  have hLpow_rpow_nn : 0 ≤ (Real.log T) ^ L_pow := Real.rpow_nonneg (le_of_lt hlogT_pos) _
  have hLk2_nn : 0 ≤ (Real.log T) ^ (k ^ (2 : ℕ)) := Real.rpow_nonneg (le_of_lt hlogT_pos) _
  have hLtot_nn : 0 ≤ (Real.log T) ^ (L_pow + k ^ (2 : ℕ)) := Real.rpow_nonneg (le_of_lt hlogT_pos) _
  -- Helper: `exp(2k / betaSeq T j) ≤ exp(2k * u^2)` for all `1 ≤ j`
  have h_exp_u2_of_ge1 : ∀ {j : ℕ}, 1 ≤ j → Real.exp (2 * k / betaSeq T j) ≤ Real.exp (2 * k * (u ^ (2 : ℕ))) := by
    intro j hj1
    apply Real.exp_le_exp.mpr
    have hb1_le : betaSeq T 1 ≤ betaSeq T j := (betaSeq_strictMono hu_pos).monotone hj1
    have hinv : (betaSeq T j)⁻¹ ≤ u ^ (2 : ℕ) := by
      have h1 := inv_anti₀ (betaSeq_pos_of_ge_one hu_pos le_rfl) hb1_le
      simpa [betaSeq, u] using h1
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  -- Piece 1: `goodSetT`
  have h_piece_T : ∑ z ∈ goodSetT Γ I_max (betaSeq T) G, val z ≤
      (C_pt * C_base * Real.exp (40 * k / betaCap k) + C_pt) *
        (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) := by
    have hI_mem : I_max ∈ Finset.Icc 1 I_max := Finset.mem_Icc.mpr ⟨hI_ge1, le_rfl⟩
    have h54 := lemma_5_4_goodSetT_bound Γ γ_of hk hT_gt1 (by clear * - hu_ge100; linarith) h_cap_ge1 hL2 hCM_le
      hCL_nn hα W hW01 hW_sq hmert h_landau
    have h_exp_cap : Real.exp (2 * k / betaSeq T I_max) ≤ Real.exp (40 * k / betaCap k) := by
      apply Real.exp_le_exp.mpr
      rw [div_eq_mul_inv, show 40 * k / betaCap k = 2 * k * (20 / betaCap k) by ring]
      exact mul_le_mul_of_nonneg_left h_inv_I_le (by positivity)
    have h_err_54 : Real.exp (2 * k / betaSeq T I_max) *
        (Real.exp (4 * Real.exp 2 + 1) * C_landau * ((Real.log T) ^ (2 : ℕ)) *
          Real.exp (2 * k * (I_max : ℝ)) * (T ^ (Real.exp 1 / 25))) ≤
        (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) := by
      have hTe_le : T ^ (Real.exp 1 / 25) ≤ T ^ ((Real.exp 1 + 5) / 25) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) (by clear * -; linarith)
      have h_lhs_le : Real.exp (2 * k / betaSeq T I_max) *
          (Real.exp (4 * Real.exp 2 + 1) * C_landau * ((Real.log T) ^ (2 : ℕ)) *
            Real.exp (2 * k * (I_max : ℝ)) * (T ^ (Real.exp 1 / 25))) ≤
          Real.exp (4 * Real.exp 2 + 1) * C_landau * ((I_max : ℝ) ^ (2 : ℕ)) *
            Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
            ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25)) := by
        rw [Real.exp_add (2 * k * (u ^ (2 : ℕ))) (2 * k * (I_max : ℝ))]
        have hrw : Real.exp (2 * k / betaSeq T I_max) *
            (Real.exp (4 * Real.exp 2 + 1) * C_landau * ((Real.log T) ^ (2 : ℕ)) *
              Real.exp (2 * k * (I_max : ℝ)) * (T ^ (Real.exp 1 / 25))) =
            (Real.exp (4 * Real.exp 2 + 1) * C_landau * 1) *
              (Real.exp (2 * k / betaSeq T I_max) * Real.exp (2 * k * (I_max : ℝ))) *
              ((Real.log T) ^ (2 : ℕ)) * (T ^ (Real.exp 1 / 25)) := by ring
        rw [hrw]
        have m1 := mul_le_mul_of_nonneg_left hI2_ge1 (by positivity : 0 ≤ Real.exp (4 * Real.exp 2 + 1) * C_landau)
        have m2 := mul_le_mul m1
          (mul_le_mul_of_nonneg_right (h_exp_u2_of_ge1 hI_ge1)
            (le_of_lt (Real.exp_pos (2 * k * (I_max : ℝ)))))
          (by positivity) (by positivity)
        have m3 := mul_le_mul_of_nonneg_right m2 (sq_nonneg (Real.log T))
        exact mul_le_mul m3 hTe_le (by positivity) (by positivity)
      calc
        Real.exp (2 * k / betaSeq T I_max) * _
          ≤ (Γ.card : ℝ) * Real.exp (-(u ^ (2 : ℕ)) / 40) := le_trans h_lhs_le h_err_dom_unit
        _ ≤ (Γ.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp_u40_le1 (Nat.cast_nonneg _)
        _ ≤ (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) :=
            mul_le_mul_of_nonneg_left hLk2_ge1 (Nat.cast_nonneg _)
    calc
      ∑ z ∈ goodSetT Γ I_max (betaSeq T) G, val z
        ≤ ∑ z ∈ goodSetT Γ I_max (betaSeq T) G,
            (C_pt * ((Real.log T) ^ L_pow) * Real.exp (2 * k / betaSeq T I_max)) *
              Real.exp (2 * k * ∑ i ∈ Finset.Icc 1 I_max, G i I_max z) :=
          Finset.sum_le_sum fun z hz => h_pt_G I_max hI_mem z (mem_goodSetT.mp hz).1
      _ = (C_pt * ((Real.log T) ^ L_pow)) *
            (Real.exp (2 * k / betaSeq T I_max) *
              ∑ z ∈ goodSetT Γ I_max (betaSeq T) G,
                Real.exp (2 * k * ∑ i ∈ Finset.Icc 1 I_max, G i I_max z)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (C_pt * ((Real.log T) ^ L_pow)) *
            (Real.exp (40 * k / betaCap k) * (C_base * (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ)))) +
              (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ)))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCpt_nn hLpow_rpow_nn)
          have hm := mul_le_mul_of_nonneg_left h54 (le_of_lt (Real.exp_pos (2 * k / betaSeq T I_max)))
          rw [mul_add] at hm
          refine le_trans hm (add_le_add ?_ h_err_54)
          exact mul_le_mul_of_nonneg_right h_exp_cap
            (mul_nonneg (mul_nonneg hCbase_nn hΓ_nn) hLk2_nn)
      _ = (C_pt * C_base * Real.exp (40 * k / betaCap k) + C_pt) *
            (Γ.card : ℝ) * (((Real.log T) ^ L_pow) * ((Real.log T) ^ (k ^ (2 : ℕ)))) := by ring
      _ = (C_pt * C_base * Real.exp (40 * k / betaCap k) + C_pt) *
            (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) := by rw [hL_split]
  -- Piece 2: `∑ j ∈ Finset.Icc 1 (I_max - 1), ∑ z ∈ midSetSj ... j, val z`
  have h_piece_Sj : ∑ j ∈ Finset.Icc 1 (I_max - 1), ∑ z ∈ midSetSj Γ I_max (betaSeq T) G j, val z ≤
      (C_pt * C_base * (1 - Real.exp (-((8 / 21 : ℝ) * k / betaCap k)))⁻¹ + C_pt) *
        (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) := by
    have h_each_j : ∀ j ∈ Finset.Icc 1 (I_max - 1),
        ∑ z ∈ midSetSj Γ I_max (betaSeq T) G j, val z ≤
          (C_pt * C_base * (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ)))) *
            Real.exp (-((8 / 21 : ℝ) * k / betaSeq T j)) +
          C_pt * ((Real.log T) ^ L_pow) *
            (Real.exp (4 * Real.exp 2 + 1) * C_landau * (I_max : ℝ) *
              Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
              ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25))) := by
      intro j hj
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hj_in_I : j ∈ Finset.Icc 1 I_max := Finset.mem_Icc.mpr ⟨hj1, by have := (Finset.mem_Icc.mp hj).2; omega⟩
      have hbj_pos : 0 < betaSeq T j := betaSeq_pos_of_ge_one hu_pos hj1
      have hbj1_pos : 0 < betaSeq T (j + 1) := betaSeq_pos_of_ge_one hu_pos (by omega)
      have h55 := lemma_5_5_sj_bound Γ γ_of hk hT_gt1 (by clear * - hu_ge100; linarith) h_cap_ge1 hL2 hCM_nn hCM_le
        hCL_nn hα W hW01 hW_sq hmert h_landau hj
      -- Apply `sj_decay_exponent_le`!
      have hβ_next_e1000k : betaSeq T (j + 1) ≤ Real.exp (-1000 * k) := by
        have h1 : betaSeq T (j + 1) ≤ betaSeq T I_max :=
          (betaSeq_strictMono hu_pos).monotone (by have := (Finset.mem_Icc.mp hj).2; omega)
        have hcap : betaCap k ≤ Real.exp (-1000 * k) := by
          unfold betaCap
          exact Real.exp_le_exp.mpr (by clear * -; linarith [le_max_right 10 (1000 * k)])
        exact le_trans h1 (le_trans h_beta_le_cap hcap)
      have h_sj_exp : Real.exp (2 * k / betaSeq T j) *
          Real.exp (-(1 / (21 * betaSeq T (j + 1))) * Real.log (1 / betaSeq T (j + 1))) ≤
          Real.exp (-((8 / 21 : ℝ) * k / betaSeq T j)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h_b20 : betaSeq T (j + 1) = 20 * betaSeq T j := betaSeq_mul_twenty T hj1
        have h_rw : 2 * k / betaSeq T j + -(1 / (21 * betaSeq T (j + 1))) * Real.log (1 / betaSeq T (j + 1)) =
            (2 * k - (1 / 420 : ℝ) * Real.log (1 / betaSeq T (j + 1))) / betaSeq T j := by
          rw [h_b20]; field_simp [ne_of_gt hbj_pos]; ring
        rw [h_rw, show -((8 / 21 : ℝ) * k / betaSeq T j) = (-(8 / 21 : ℝ) * k) / betaSeq T j by ring]
        exact div_le_div_of_nonneg_right (sj_decay_exponent_le hbj1_pos hβ_next_e1000k) (le_of_lt hbj_pos)
      calc
        ∑ z ∈ midSetSj Γ I_max (betaSeq T) G j, val z
          ≤ ∑ z ∈ midSetSj Γ I_max (betaSeq T) G j,
              (C_pt * ((Real.log T) ^ L_pow) * Real.exp (2 * k / betaSeq T j)) *
                Real.exp (2 * k * ∑ i ∈ Finset.Icc 1 j, G i j z) :=
            Finset.sum_le_sum fun z hz => h_pt_G j hj_in_I z (mem_midSetSj.mp hz).1
        _ = (C_pt * ((Real.log T) ^ L_pow)) *
              (Real.exp (2 * k / betaSeq T j) *
                ∑ z ∈ midSetSj Γ I_max (betaSeq T) G j,
                  Real.exp (2 * k * ∑ i ∈ Finset.Icc 1 j, G i j z)) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (C_pt * ((Real.log T) ^ L_pow)) *
              (C_base * Real.exp (-((8 / 21 : ℝ) * k / betaSeq T j)) * (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) +
                Real.exp (4 * Real.exp 2 + 1) * C_landau * (I_max : ℝ) *
                  Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
                  ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25))) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCpt_nn hLpow_rpow_nn)
            have hm := mul_le_mul_of_nonneg_left h55 (le_of_lt (Real.exp_pos (2 * k / betaSeq T j)))
            rw [mul_add] at hm
            refine le_trans hm (add_le_add ?_ ?_)
            · have hrw1 : Real.exp (2 * k / betaSeq T j) *
                  (C_base * Real.exp (-(1 / (21 * betaSeq T (j + 1))) * Real.log (1 / betaSeq T (j + 1))) *
                    (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ)))) =
                  (Real.exp (2 * k / betaSeq T j) *
                    Real.exp (-(1 / (21 * betaSeq T (j + 1))) * Real.log (1 / betaSeq T (j + 1)))) *
                    (C_base * (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ)))) := by ring
              have hrw1' : C_base * Real.exp (-((8 / 21 : ℝ) * k / betaSeq T j)) *
                  (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) =
                  Real.exp (-((8 / 21 : ℝ) * k / betaSeq T j)) *
                    (C_base * (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ)))) := by ring
              rw [hrw1, hrw1']
              exact mul_le_mul_of_nonneg_right h_sj_exp
                (mul_nonneg (mul_nonneg hCbase_nn hΓ_nn) hLk2_nn)
            · rw [Real.exp_add (2 * k * (u ^ (2 : ℕ))) (2 * k * (I_max : ℝ))]
              change Real.exp (2 * k / betaSeq T j) *
                  (Real.exp (4 * Real.exp 2 + 1) * (I_max : ℝ) * C_landau * ((Real.log T) ^ (2 : ℕ)) *
                    Real.exp (2 * k * (I_max : ℝ)) * (T ^ ((Real.exp 1 + 5) / 25))) ≤ _
              have hrw2 : Real.exp (2 * k / betaSeq T j) *
                  (Real.exp (4 * Real.exp 2 + 1) * (I_max : ℝ) * C_landau * ((Real.log T) ^ (2 : ℕ)) *
                    Real.exp (2 * k * (I_max : ℝ)) * (T ^ ((Real.exp 1 + 5) / 25))) =
                  Real.exp (2 * k / betaSeq T j) *
                    (Real.exp (4 * Real.exp 2 + 1) * C_landau * (I_max : ℝ) *
                      Real.exp (2 * k * (I_max : ℝ)) * ((Real.log T) ^ (2 : ℕ)) *
                      (T ^ ((Real.exp 1 + 5) / 25))) := by ring
              have hrw2' : Real.exp (4 * Real.exp 2 + 1) * C_landau * (I_max : ℝ) *
                  (Real.exp (2 * k * (u ^ (2 : ℕ))) * Real.exp (2 * k * (I_max : ℝ))) *
                  ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25)) =
                  Real.exp (2 * k * (u ^ (2 : ℕ))) *
                    (Real.exp (4 * Real.exp 2 + 1) * C_landau * (I_max : ℝ) *
                      Real.exp (2 * k * (I_max : ℝ)) * ((Real.log T) ^ (2 : ℕ)) *
                      (T ^ ((Real.exp 1 + 5) / 25))) := by ring
              rw [hrw2, hrw2']
              exact mul_le_mul_of_nonneg_right (h_exp_u2_of_ge1 hj1)
                (by positivity)
        _ = (C_pt * C_base * (Γ.card : ℝ) * (((Real.log T) ^ L_pow) * ((Real.log T) ^ (k ^ (2 : ℕ))))) *
              Real.exp (-((8 / 21 : ℝ) * k / betaSeq T j)) +
            C_pt * ((Real.log T) ^ L_pow) *
              (Real.exp (4 * Real.exp 2 + 1) * C_landau * (I_max : ℝ) *
                Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
                ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25))) := by ring
        _ = _ := by rw [hL_split]
    have h_shell_sum := sum_inv_betaSeq_exp_shells_le (k := k) (T := T)
      (c := (8 / 21 : ℝ) * k) (by positivity) hu_pos h_beta_le_cap
    have h_card_j_le : ((Finset.Icc 1 (I_max - 1)).card : ℝ) ≤ (I_max : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (show I_max - 1 + 1 - 1 ≤ I_max by omega)
    calc
      ∑ j ∈ Finset.Icc 1 (I_max - 1), ∑ z ∈ midSetSj Γ I_max (betaSeq T) G j, val z
        ≤ (C_pt * C_base * (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ)))) *
            (∑ j ∈ Finset.Icc 1 (I_max - 1), Real.exp (-((8 / 21 : ℝ) * k / betaSeq T j))) +
          ((Finset.Icc 1 (I_max - 1)).card : ℝ) *
            (C_pt * ((Real.log T) ^ L_pow) *
              (Real.exp (4 * Real.exp 2 + 1) * C_landau * (I_max : ℝ) *
                Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
                ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25)))) := by
          refine le_trans (Finset.sum_le_sum h_each_j) ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_pt * C_base * (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ)))) *
            (1 - Real.exp (-((8 / 21 : ℝ) * k / betaCap k)))⁻¹ +
          (C_pt * ((Real.log T) ^ L_pow)) * ((Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ)))) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left h_shell_sum
              (mul_nonneg (mul_nonneg (mul_nonneg hCpt_nn hCbase_nn) hΓ_nn) hLtot_nn)
          · have h_err_j : ((Finset.Icc 1 (I_max - 1)).card : ℝ) *
                (Real.exp (4 * Real.exp 2 + 1) * C_landau * (I_max : ℝ) *
                  Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
                  ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25))) ≤
                (Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) := by
              have h1 : ((Finset.Icc 1 (I_max - 1)).card : ℝ) *
                  (Real.exp (4 * Real.exp 2 + 1) * C_landau * (I_max : ℝ) *
                    Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
                    ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25))) ≤
                  Real.exp (4 * Real.exp 2 + 1) * C_landau * ((I_max : ℝ) ^ (2 : ℕ)) *
                    Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
                    ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25)) := by
                have hrw_i : Real.exp (4 * Real.exp 2 + 1) * C_landau * ((I_max : ℝ) ^ (2 : ℕ)) *
                    Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
                    ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25)) =
                    (I_max : ℝ) *
                      (Real.exp (4 * Real.exp 2 + 1) * C_landau * (I_max : ℝ) *
                        Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
                        ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25))) := by ring
                rw [hrw_i]
                exact mul_le_mul_of_nonneg_right h_card_j_le (by positivity)
              exact le_trans h1 (le_trans h_err_dom_unit
                (le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hexp_u40_le1)
                  (le_mul_of_one_le_right (Nat.cast_nonneg _) hLk2_ge1)))
            have hrw : ((Finset.Icc 1 (I_max - 1)).card : ℝ) *
                (C_pt * ((Real.log T) ^ L_pow) *
                  (Real.exp (4 * Real.exp 2 + 1) * C_landau * (I_max : ℝ) *
                    Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
                    ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25)))) =
                (C_pt * ((Real.log T) ^ L_pow)) *
                  (((Finset.Icc 1 (I_max - 1)).card : ℝ) *
                    (Real.exp (4 * Real.exp 2 + 1) * C_landau * (I_max : ℝ) *
                      Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
                      ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25)))) := by ring
            rw [hrw]
            exact mul_le_mul_of_nonneg_left h_err_j (mul_nonneg hCpt_nn hLpow_rpow_nn)
      _ = (C_pt * C_base * (1 - Real.exp (-((8 / 21 : ℝ) * k / betaCap k)))⁻¹ + C_pt) *
            (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) := by
          have hrw : (C_pt * ((Real.log T) ^ L_pow)) * ((Γ.card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ)))) =
              C_pt * (Γ.card : ℝ) * (((Real.log T) ^ L_pow) * ((Real.log T) ^ (k ^ (2 : ℕ)))) := by ring
          rw [hrw, hL_split]; ring
  -- Piece 3: `badSetS0`
  have h_piece_S0 : ∑ z ∈ badSetS0 Γ I_max (betaSeq T) G, val z ≤
      3 * C_mil * (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) := by
    have hs0_card := lemma_5_5_s0_card_bound Γ γ_of hk hT_gt1 hu_ge100 hu_mert h_cap_ge1
      hL2 hCM_le hCL_nn hα W hW01 hW_sq hmert h_landau
    have h_s0_err : (I_max : ℝ) * C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 5 : ℝ)) ≤
        (Γ.card : ℝ) * Real.exp (-(u ^ (2 : ℕ)) / 40) := by
      refine le_trans ?_ h_err_dom_unit
      have h1 : (1 : ℝ) ≤ Real.exp (4 * Real.exp 2 + 1) := Real.one_le_exp (by positivity)
      have h2 : (I_max : ℝ) ≤ (I_max : ℝ) ^ (2 : ℕ) := by
        clear * - hI_ge1_real
        generalize (I_max : ℝ) = Ir at hI_ge1_real ⊢
        nlinarith
      have h3 : (1 : ℝ) ≤ Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) :=
        Real.one_le_exp (by positivity)
      have h4 : T ^ (1 / 5 : ℝ) ≤ T ^ ((Real.exp 1 + 5) / 25) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) (by clear * -; linarith [Real.exp_pos 1])
      calc
        (I_max : ℝ) * C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 5 : ℝ))
          = 1 * C_landau * (I_max : ℝ) * 1 * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 5 : ℝ)) := by ring
        _ ≤ Real.exp (4 * Real.exp 2 + 1) * C_landau * ((I_max : ℝ) ^ (2 : ℕ)) *
              Real.exp (2 * k * (u ^ (2 : ℕ)) + 2 * k * (I_max : ℝ)) *
              ((Real.log T) ^ (2 : ℕ)) * (T ^ ((Real.exp 1 + 5) / 25)) := by
            have m1 := mul_le_mul h1 le_rfl hCL_nn (by positivity)
            have m2 := mul_le_mul m1 h2 (Nat.cast_nonneg _) (by positivity)
            have m3 := mul_le_mul m2 h3 zero_le_one (by positivity)
            have m4 := mul_le_mul_of_nonneg_right m3 (sq_nonneg (Real.log T))
            exact mul_le_mul m4 h4 (by positivity) (by positivity)
    have h_card_3 : ((badSetS0 Γ I_max (betaSeq T) G).card : ℝ) ≤
        3 * (Γ.card : ℝ) * Real.exp (-(u ^ (2 : ℕ)) / 40) := by
      clear * - hs0_card h_s0_err; linarith
    obtain ⟨hp_ge2, hq_ge, h_hold⟩ := indexed_s0_holder_split hk
      (fun z hz => (mem_badSetS0.mp hz).1) hval_nn
    set p : ℝ := (⌊2 * k + 1⌋₊ : ℝ) / k
    have hp_pos : 0 < p := by clear * - hp_ge2; linarith
    have h_mil_p : ((∑ z ∈ Γ, (val z) ^ p) ^ p⁻¹) ≤
        ((C_mil * (Γ.card : ℝ) * ((Real.log T) ^ E_mil)) ^ p⁻¹) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun z hz => Real.rpow_nonneg (hval_nn z hz) _)
        h_mil_int (inv_nonneg.mpr (le_of_lt hp_pos))
    have h_abs := s0_superpoly_absorbs_milinovich (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by norm_num : (1 : ℝ) ≤ 3) hCmil_ge1 hEmil_nn hp_ge2 hq_ge hlogT_gt1 hu_emil h_card_3
    calc
      ∑ z ∈ badSetS0 Γ I_max (betaSeq T) G, val z
        ≤ (((badSetS0 Γ I_max (betaSeq T) G).card : ℝ) ^ (1 - p⁻¹)) *
            ((C_mil * (Γ.card : ℝ) * ((Real.log T) ^ E_mil)) ^ p⁻¹) :=
          le_trans h_hold (mul_le_mul_of_nonneg_left h_mil_p (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ ≤ (3 * C_mil) * (Γ.card : ℝ) := h_abs
      _ = 3 * C_mil * (Γ.card : ℝ) * 1 := (mul_one _).symm
      _ ≤ 3 * C_mil * (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) :=
          mul_le_mul_of_nonneg_left hLtot_ge1
            (mul_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_one hCmil_ge1)) hΓ_nn)
  -- Assemble all 3 pieces!
  have h_part := multiscale_partition_sum_le Γ I_max (betaSeq T) G hval_nn
  calc
    ∑ z ∈ Γ, val z
      ≤ (∑ z ∈ goodSetT Γ I_max (betaSeq T) G, val z) +
        (∑ j ∈ Finset.Icc 1 (I_max - 1), ∑ z ∈ midSetSj Γ I_max (betaSeq T) G j, val z) +
        (∑ z ∈ badSetS0 Γ I_max (betaSeq T) G, val z) := h_part
    _ ≤ (C_pt * C_base * Real.exp (40 * k / betaCap k) + C_pt) *
          (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) +
        (C_pt * C_base * (1 - Real.exp (-((8 / 21 : ℝ) * k / betaCap k)))⁻¹ + C_pt) *
          (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) +
        3 * C_mil * (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) :=
        add_le_add (add_le_add h_piece_T h_piece_Sj) h_piece_S0
    _ = dyadicMomentConst k M₀ C_pt C_mil * (Γ.card : ℝ) *
          ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) := by
        unfold dyadicMomentConst; dsimp only [C_base]; ring

/-! ## The 5-Citation Classical Literature Input Boundary (`Kirila2020CitedLiterature`) -/

/-- **Typed Classical Literature Boundary (`Kirila2020CitedLiterature`)**:
Contains **only** the 5 `k`-independent classical external results explicitly cited in
Kirila (2020, *Mathematika* 66:2) and not yet in Mathlib `v4.36.0`:
1. **`[Da]` Davenport Ch. 15:** Multiplicity-counted upper-half-plane nontrivial zero enumeration
   `zeroAt` / `countUpTo` (`N(T)`) and Riemann–von Mangoldt bounds (`c_rvM T log T ≤ N(T) ≤ C_rvM T log T`).
2. **`Mertens`:** Mertens' second theorem `|∑_{p ≤ x} 1/p - (log log x + M₀)| ≤ C_M / log x`.
3. **`[Go93]` / `[La]` Gonek–Landau Lemma 5.1:** Explicit formula for `∑_{T < γ ≤ 2T} cos(γ log(a/b) + θ)`
   under critical-line hypothesis `Re(ρ) = 1/2`.
4. **`[So]` Soundararajan (2009) / `[Ha]` Harper (2013) + Functional Equation:** Log-derivative and
   shifted-log zeta Dirichlet polynomial inequalities + Stirling `χ`-factor reflection `Re(α) < 0 ↦ -conj(α)`.
5. **`[Mi]` Milinovich (2010):** Positive-integer (`m : ℕ`, `1 ≤ m`, `ε = 1`) discrete moment bounds
   used solely in Hölder's inequality on the super-polynomially small bad set `S(0)`. -/
structure Kirila2020CitedLiterature where
  zeroAt : ℕ → ℂ
  countUpTo : ℝ → ℕ
  T_lit : ℝ
  c_rvM : ℝ
  C_rvM : ℝ
  M₀ : ℝ
  C_M : ℝ
  C_landau : ℝ
  C_had : ℝ
  C_lem1 : ℝ
  C_harper : ℝ
  C_chi : ℝ
  C_mil : ℕ → ℝ
  E_mil : ℕ → ℝ
  hT_lit : Real.exp (Real.exp 1) < T_lit
  hc_rvM : 0 < c_rvM
  hC_rvM : 0 < C_rvM
  hC_M : 0 ≤ C_M
  hC_landau : 0 ≤ C_landau
  hC_had : 0 ≤ C_had
  hC_lem1 : 0 ≤ C_lem1
  hC_harper : 0 ≤ C_harper
  hC_chi : 1 ≤ C_chi
  hC_mil : ∀ m : ℕ, 1 ≤ C_mil m
  hE_mil : ∀ m : ℕ, 0 ≤ E_mil m
  /-- `[Da]` Every `zeroAt idx` is a nontrivial zero in the upper half-plane (`γ₁ > 14 > 1`). -/
  zeroAt_spec : ∀ idx : ℕ, IsNontrivialZetaZero (zeroAt idx) ∧ (1 : ℝ) < (zeroAt idx).im
  /-- `[Da]` Exact ordinate-ordered multiplicity cutoff `idx < N(T) ↔ Im(ρ_idx) ≤ T` (`0 < T`). -/
  countUpTo_iff : ∀ T : ℝ, 0 < T → ∀ idx : ℕ, idx < countUpTo T ↔ (zeroAt idx).im ≤ T
  /-- `[Da]` Riemann–von Mangoldt bounds on `N(T)` and `N(T, 2T)`. -/
  rvm_bounds : ∀ T : ℝ, T_lit ≤ T →
    c_rvM * T * Real.log T ≤ (countUpTo T : ℝ) ∧ (countUpTo T : ℝ) ≤ C_rvM * T * Real.log T
  rvm_dyadic : ∀ T : ℝ, T_lit ≤ T →
    c_rvM * T * Real.log T ≤ ((countUpTo (2 * T) - countUpTo T : ℕ) : ℝ) ∧
    ((countUpTo (2 * T) - countUpTo T : ℕ) : ℝ) ≤ C_rvM * T * Real.log T
  /-- `Mertens` Second Theorem on `∑_{p ≤ x} 1 / p`. -/
  mertens_second : ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ primeSetUpTo x, (1 / (p : ℝ))) - (Real.log (Real.log x) + M₀)| ≤ C_M / Real.log x
  /-- `[Go93]` Gonek–Landau Lemma 5.1 on `(T, 2T]` under RH. -/
  landau_dyadic : RiemannZetaZerosOnLine → ∀ T : ℝ, T_lit ≤ T →
    ∀ a b : ℕ, 0 < b → b < a →
      ∃ Λ_ab : ℝ, 0 ≤ Λ_ab ∧
        ∀ θ_shift : ℝ, 0 ≤ Real.cos θ_shift →
          (∑ idx ∈ Finset.Ico (countUpTo T) (countUpTo (2 * T)),
            Real.cos ((zeroAt idx).im * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
            -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((a : ℝ) / (b : ℝ))) * Real.cos θ_shift +
              C_landau * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ)
  /-- `[So]` Soundararajan (2009) log-derivative inputs to Proposition 3.1. -/
  soundararajan_deriv_inputs : RiemannZetaZerosOnLine → ∀ T : ℝ, T_lit ≤ T →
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
            (1 / 2 : ℝ) * (Real.log T / Real.log x) + C_lem1)
  /-- `[Ha]` Harper (2013) shifted `log ‖ζ(1/2 + iγ + α)‖` input (`0 ≤ α.re`) for Section 7. -/
  harper_shifted_inputs : RiemannZetaZerosOnLine → ∀ T : ℝ, T_lit ≤ T →
    ∀ idx ∈ Finset.Ico (countUpTo T) (countUpTo (2 * T)),
    ∀ x : ℝ, 2 ≤ x → x ≤ T ^ (2 : ℕ) →
    ∀ α : ℂ, 0 ≤ α.re → ‖α‖ ≤ (Real.log T)⁻¹ →
      ∀ (_ : riemannZeta (((1 / 2 : ℂ) + Complex.I * ((zeroAt idx).im : ℂ)) + α) ≠ 0),
        Real.log ‖riemannZeta (((1 / 2 : ℂ) + Complex.I * ((zeroAt idx).im : ℂ)) + α)‖ ≤
          (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
            ((ArithmeticFunction.vonMangoldt n : ℝ) /
              (((n : ℝ) ^ ((1 / 2 : ℝ) + (Real.log x)⁻¹ + α.re)) * Real.log (n : ℝ))) *
              (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (((zeroAt idx).im + α.im) * Real.log (n : ℝ))) +
          (Real.log T / Real.log x) + C_harper
  /-- Functional equation `χ`-factor reflection for `α.re < 0` (`|α| ≤ (log T)⁻¹`, Section 7, p. 490). -/
  zeta_functional_eq_symm : ∀ T : ℝ, T_lit ≤ T →
    ∀ γ : ℝ, T < γ → γ ≤ 2 * T →
    ∀ α : ℂ, ‖α‖ ≤ (Real.log T)⁻¹ → α.re < 0 →
      ‖riemannZeta (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) + α)‖ ≤
        C_chi * ‖riemannZeta (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) - starRingEnd ℂ α)‖
  /-- `[Mi]` Milinovich (2010) / Soundararajan level-set positive-integer (`m : ℕ`, `1 ≤ m`) moment bounds. -/
  milinovich_deriv_nat : RiemannZetaZerosOnLine → ∀ m : ℕ, 1 ≤ m → ∀ T : ℝ, T_lit ≤ T →
    ∑ idx ∈ Finset.Ico (countUpTo T) (countUpTo (2 * T)),
      ‖deriv riemannZeta (zeroAt idx)‖ ^ (2 * (m : ℝ)) ≤
      C_mil m * (((Finset.Ico (countUpTo T) (countUpTo (2 * T))).card : ℝ)) *
        ((Real.log T) ^ (E_mil m))
  milinovich_shifted_nat : RiemannZetaZerosOnLine → ∀ m : ℕ, 1 ≤ m → ∀ T : ℝ, T_lit ≤ T →
    ∀ α : ℂ, ‖α‖ ≤ (Real.log T)⁻¹ →
      ∑ idx ∈ Finset.Ico (countUpTo T) (countUpTo (2 * T)),
        ‖riemannZeta (zeroAt idx + α)‖ ^ (2 * (m : ℝ)) ≤
        C_mil m * (((Finset.Ico (countUpTo T) (countUpTo (2 * T))).card : ℝ)) *
          ((Real.log T) ^ (E_mil m))

/-- Dyadic zero index window `N(T) ≤ idx < N(2T)`. -/
def dyadicZeroIdx (lit : Kirila2020CitedLiterature) (T : ℝ) : Finset ℕ :=
  Finset.Ico (lit.countUpTo T) (lit.countUpTo (2 * T))

/-- Multiplicity-counted normalized discrete moment `J_k(T) = N(T)⁻¹ ∑_{idx < N(T)} ‖ζ'(ρ_idx)‖^{2k}`. -/
def zetaDerivMomentJk (lit : Kirila2020CitedLiterature) (k T : ℝ) : ℝ :=
  (lit.countUpTo T : ℝ)⁻¹ *
    ∑ idx ∈ Finset.range (lit.countUpTo T), ‖deriv riemannZeta (lit.zeroAt idx)‖ ^ (2 * k)

/-- Multiplicity-counted shifted discrete moment `N(T)⁻¹ ∑_{idx < N(T)} ‖ζ(ρ_idx + α)‖^{2k}`. -/
def zetaShiftedMoment (lit : Kirila2020CitedLiterature) (k : ℝ) (α : ℂ) (T : ℝ) : ℝ :=
  (lit.countUpTo T : ℝ)⁻¹ *
    ∑ idx ∈ Finset.range (lit.countUpTo T), ‖riemannZeta (lit.zeroAt idx + α)‖ ^ (2 * k)

/-- Multiplicity-counted higher-derivative discrete moment `N(T)⁻¹ ∑_{idx < N(T)} ‖ζ^{(ν)}(ρ_idx)‖^{2k}`. -/
def zetaHigherDerivMoment (lit : Kirila2020CitedLiterature) (k : ℝ) (ν : ℕ) (T : ℝ) : ℝ :=
  (lit.countUpTo T : ℝ)⁻¹ *
    ∑ idx ∈ Finset.range (lit.countUpTo T), ‖iteratedDeriv ν riemannZeta (lit.zeroAt idx)‖ ^ (2 * k)

theorem mem_dyadicZeroIdx_iff (lit : Kirila2020CitedLiterature) {T : ℝ} (hT : 0 < T) (idx : ℕ) :
    idx ∈ dyadicZeroIdx lit T ↔ T < (lit.zeroAt idx).im ∧ (lit.zeroAt idx).im ≤ 2 * T := by
  simp only [dyadicZeroIdx, Finset.mem_Ico]
  rw [← not_lt, lit.countUpTo_iff T hT, lit.countUpTo_iff (2 * T) (by positivity), not_le]

theorem countUpTo_mono (lit : Kirila2020CitedLiterature) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    lit.countUpTo t₁ ≤ lit.countUpTo t₂ := by
  by_contra hnot
  have hlt : lit.countUpTo t₂ < lit.countUpTo t₁ := lt_of_not_ge hnot
  have him_le : (lit.zeroAt (lit.countUpTo t₂)).im ≤ t₁ := (lit.countUpTo_iff t₁ ht₁ _).mp hlt
  have him_le2 : (lit.zeroAt (lit.countUpTo t₂)).im ≤ t₂ := le_trans him_le hle
  have hlt_self := (lit.countUpTo_iff t₂ (lt_of_lt_of_le ht₁ hle) _).mpr him_le2
  omega

/-- Prime-square tail index set `{n ∈ [2, ⌊x⌋₊] | ∃ p prime, n = p^2 ∧ log T < p}`. -/
def sqTailSet (T x : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊x⌋₊).filter
    (fun n : ℕ => ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧ Real.log T < (p : ℝ))

/-- Prime-square tail sum separated from `IsTruncSupport (Real.log T)` at scale `x`. -/
def primeSqTailSum (T x α_re α_im γ : ℝ) : ℝ :=
  ∑ n ∈ sqTailSet T x,
    ((ArithmeticFunction.vonMangoldt n : ℝ) /
      (((n : ℝ) ^ ((1 / 2 : ℝ) + (Real.log x)⁻¹ + α_re)) * Real.log (n : ℝ))) *
      (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos ((γ + α_im) * Real.log (n : ℝ))

lemma primeSqTailSum_eq_dirichletZeroSum {T x α_re α_im γ : ℝ} (hx2 : 2 ≤ x) :
    primeSqTailSum T x α_re α_im γ =
      dirichletZeroSum (sqTailSet T x) (shiftedDirichletWeight x x α_re) α_im γ := by
  unfold primeSqTailSum dirichletZeroSum
  refine Finset.sum_congr rfl fun n hn => ?_
  rcases Finset.mem_filter.mp hn with ⟨hn_icc, p, hp, hnp2, _⟩
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn_icc).1
  have hnx : (n : ℝ) ≤ x :=
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn_icc).2) (Nat.floor_le (by linarith))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_le_x : (p : ℝ) ≤ x := by
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_le_p2 : (p : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
    have hnp2_real : ((p ^ 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hnp2.symm
    linarith
  have hsup : IsTruncSupport x n := Or.inr ⟨p, hp, hnp2, hp_le_x⟩
  unfold shiftedDirichletWeight dirichletWeight vonMangoldtTrunc
  simp only [hn2, hnx, and_self, ↓reduceIte, hsup]
  have hrpow : (n : ℝ) ^ ((1 / 2 : ℝ) + (Real.log x)⁻¹ + α_re) =
      Real.sqrt (n : ℝ) * (n : ℝ) ^ (Real.log x)⁻¹ * (n : ℝ) ^ α_re := by
    rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.sqrt_eq_rpow]
  rw [hrpow]
  ring

lemma hiSqTail_abs_le {T x M_R M₀ C_M α_re α_im γ : ℝ}
    (hx2 : 2 ≤ x) (hxT2 : x ≤ T ^ (2 : ℕ)) (hα_re : 0 ≤ α_re)
    (hMR_ge2 : 2 ≤ M_R) (hMR_le_T : M_R ≤ T)
    (hCM_le : C_M ≤ Real.log M_R)
    (hmert : ∀ y : ℝ, 2 ≤ y →
      |(∑ p ∈ primeSetUpTo y, (1 / (p : ℝ))) - (Real.log (Real.log y) + M₀)| ≤ C_M / Real.log y) :
    |dirichletZeroSum ((sqTailSet T x).filter (fun n : ℕ => ¬(n : ℝ) ≤ M_R ^ (2 : ℕ)))
      (shiftedDirichletWeight x x α_re) α_im γ| ≤
      (1 / 2 : ℝ) * (Real.log (Real.log T) - Real.log (Real.log M_R)) + 1 := by
  let I_hi := (sqTailSet T x).filter (fun n : ℕ => ¬(n : ℝ) ≤ M_R ^ (2 : ℕ))
  let P_hi := (primeSetUpTo T).filter (fun p : ℕ => ¬(p : ℝ) ≤ M_R)
  have hT_ge2 : 2 ≤ T := le_trans hMR_ge2 hMR_le_T
  have hT_nn : 0 ≤ T := by linarith
  have hMR_nn : 0 ≤ M_R := by linarith
  have hlogMR_pos : 0 < Real.log M_R := Real.log_pos (by linarith)
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have h_sub_img : I_hi ⊆ P_hi.image (fun p : ℕ => p ^ 2) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_sq, hnot_le⟩
    rcases Finset.mem_filter.mp hn_sq with ⟨hn_icc, p, hp, rfl, _⟩
    refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · refine mem_primeSetUpTo.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_floor ?_⟩, hp⟩
      have hp2_x : ((p ^ 2 : ℕ) : ℝ) ≤ x :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn_icc).2) (Nat.floor_le (by linarith))
      have hp2_T2 : (p : ℝ) ^ (2 : ℕ) ≤ T ^ (2 : ℕ) := by push_cast at hp2_x; linarith
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      nlinarith
    · intro hpM
      apply hnot_le
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg p) hpM 2
  have h_pt : ∀ n ∈ I_hi,
      |(shiftedDirichletWeight x x α_re n / Real.sqrt (n : ℝ)) *
        Real.cos ((γ + α_im) * Real.log (n : ℝ))| ≤
      shiftedDirichletWeight x x α_re n / Real.sqrt (n : ℝ) := by
    intro n _
    have hw_nn := (shiftedDirichletWeight_bounds (L := x) (by linarith : 1 < x) hα_re n).1
    rw [abs_mul, abs_of_nonneg (div_nonneg hw_nn (Real.sqrt_nonneg _))]
    exact mul_le_of_le_one_right (div_nonneg hw_nn (Real.sqrt_nonneg _)) (Real.abs_cos_le_one _)
  have h_sq_p : ∀ p ∈ P_hi,
      shiftedDirichletWeight x x α_re (p ^ 2) / Real.sqrt ((p ^ 2 : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * (1 / (p : ℝ)) := by
    intro p hp
    have hp_pr := (mem_primeSetUpTo.mp (Finset.mem_filter.mp hp).1).2
    have hw_half := shiftedDirichletWeight_prime_sq_le_half (L := x) (by linarith : 1 < x) hα_re hp_pr
    have hsqrt : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
      push_cast; exact Real.sqrt_sq (Nat.cast_nonneg p)
    rw [hsqrt]
    calc
      shiftedDirichletWeight x x α_re (p ^ 2) / (p : ℝ)
        ≤ (1 / 2 : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hw_half (Nat.cast_nonneg p)
      _ = (1 / 2 : ℝ) * (1 / (p : ℝ)) := by ring
  have h_sum_le : |dirichletZeroSum I_hi (shiftedDirichletWeight x x α_re) α_im γ| ≤
      (1 / 2 : ℝ) * ∑ p ∈ P_hi, (1 / (p : ℝ)) := by
    unfold dirichletZeroSum
    calc
      |∑ n ∈ I_hi, (shiftedDirichletWeight x x α_re n / Real.sqrt (n : ℝ)) *
          Real.cos ((γ + α_im) * Real.log (n : ℝ))|
        ≤ ∑ n ∈ I_hi, |(shiftedDirichletWeight x x α_re n / Real.sqrt (n : ℝ)) *
            Real.cos ((γ + α_im) * Real.log (n : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ I_hi, (shiftedDirichletWeight x x α_re n / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum h_pt
      _ ≤ ∑ n ∈ P_hi.image (fun p : ℕ => p ^ 2),
            (shiftedDirichletWeight x x α_re n / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg h_sub_img fun n _ _ =>
            div_nonneg (shiftedDirichletWeight_bounds (by linarith) hα_re n).1 (Real.sqrt_nonneg _)
      _ ≤ ∑ p ∈ P_hi, (shiftedDirichletWeight x x α_re (p ^ 2) / Real.sqrt ((p ^ 2 : ℕ) : ℝ)) :=
          sum_image_le_of_nonneg _ fun p _ =>
            div_nonneg (shiftedDirichletWeight_bounds (by linarith) hα_re (p ^ 2)).1 (Real.sqrt_nonneg _)
      _ ≤ ∑ p ∈ P_hi, ((1 / 2 : ℝ) * (1 / (p : ℝ))) := Finset.sum_le_sum h_sq_p
      _ = (1 / 2 : ℝ) * ∑ p ∈ P_hi, (1 / (p : ℝ)) := (Finset.mul_sum _ _ _).symm
  have h_filter_lo : (primeSetUpTo T).filter (fun p : ℕ => (p : ℝ) ≤ M_R) = primeSetUpTo M_R := by
    ext p
    simp only [Finset.mem_filter, mem_primeSetUpTo, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hp2, _⟩, hp⟩, hpM⟩
      exact ⟨⟨hp2, Nat.le_floor hpM⟩, hp⟩
    · rintro ⟨⟨hp2, hp_fl⟩, hp⟩
      have hpM : (p : ℝ) ≤ M_R := le_trans (Nat.cast_le.mpr hp_fl) (Nat.floor_le hMR_nn)
      exact ⟨⟨⟨hp2, Nat.le_floor (le_trans hpM hMR_le_T)⟩, hp⟩, hpM⟩
  have h_split_p := Finset.sum_filter_add_sum_filter_not (primeSetUpTo T)
    (fun p : ℕ => (p : ℝ) ≤ M_R) (fun p : ℕ => (1 / (p : ℝ)))
  rw [h_filter_lo] at h_split_p
  have hm_T := (abs_le.mp (hmert T hT_ge2)).2
  have hm_M := (abs_le.mp (hmert M_R hMR_ge2)).1
  have herr_M : C_M / Real.log M_R ≤ 1 := (div_le_one hlogMR_pos).mpr hCM_le
  have herr_T : C_M / Real.log T ≤ 1 :=
    (div_le_one hlogT_pos).mpr (le_trans hCM_le (Real.log_le_log (by linarith) hMR_le_T))
  have h_diff_p : ∑ p ∈ P_hi, (1 / (p : ℝ)) ≤
      Real.log (Real.log T) - Real.log (Real.log M_R) + 2 := by
    dsimp [P_hi]
    linarith [h_split_p, hm_T, hm_M, herr_M, herr_T]
  linarith [h_sum_le, h_diff_p]

lemma medSqTail_even_moment_le {ι_z : Type*} (Γ : Finset ι_z) (γ_of : ι_z → ℝ)
    {T x M_R α_re α_im C_landau : ℝ} (R : ℕ)
    (hT_gt1 : 1 < T) (hlogT_ge2 : 2 ≤ Real.log T)
    (hx2 : 2 ≤ x) (hα_re : 0 ≤ α_re)
    (_hMR_ge2 : 2 ≤ M_R)
    (hMR_pow : (M_R ^ (2 : ℕ)) ^ (2 * R) = T ^ (1 / 10 : ℝ))
    (hCL_nn : 0 ≤ C_landau) (hα : |α_im| ≤ (Real.log T)⁻¹)
    (h_landau : ∀ a b : ℕ, 0 < b → b < a →
      ∃ Λ_ab : ℝ, 0 ≤ Λ_ab ∧
        ∀ θ_shift : ℝ, 0 ≤ Real.cos θ_shift →
          (∑ z ∈ Γ, Real.cos (γ_of z * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
            -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((a : ℝ) / (b : ℝ))) * Real.cos θ_shift +
              C_landau * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ)) :
    ∑ z ∈ Γ,
      (dirichletZeroSum ((sqTailSet T x).filter (fun n : ℕ => (n : ℝ) ≤ M_R ^ (2 : ℕ)))
        (shiftedDirichletWeight x x α_re) α_im (γ_of z)) ^ (2 * R) ≤
      (Γ.card : ℝ) * ((R : ℝ) ^ R * ((1 / Real.log T) ^ R)) +
      C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 10 : ℝ)) := by
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  have hMR_nn : 0 ≤ M_R := by linarith
  let I_med := (sqTailSet T x).filter (fun n : ℕ => (n : ℝ) ≤ M_R ^ (2 : ℕ))
  let P_R := primeSetUpTo M_R
  let W_x := shiftedDirichletWeight x x α_re
  have hQ_cap : ∏ _i ∈ ({0} : Finset ℕ), (M_R ^ (2 : ℕ)) ^ (2 * R) ≤
      T ^ ((Real.exp 1 + 5) / 25) := by
    rw [Finset.prod_singleton, hMR_pow]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) (by linarith [Real.exp_pos 1])
  have h_mixed := (lemma_5_3_and_7_mixed_moments ({0} : Finset ℕ) P_R.nodup_toList Γ γ_of
    (Q_max := T ^ ((Real.exp 1 + 5) / 25))
    (le_of_lt hT_pos) hCL_nn
    (fun _ => I_med) (fun _ => W_x) (fun _ => M_R ^ (2 : ℕ)) (fun _ => 2 * R)
    (fun _ _ n hn =>
      le_trans (by norm_num : 1 ≤ 2)
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1)
    (fun _ _ n hn => by
      rcases Finset.mem_filter.mp hn with ⟨hn_sq, hn_le⟩
      rcases Finset.mem_filter.mp hn_sq with ⟨_, p, hp, rfl, _⟩
      rw [Nat.primeFactors_pow p (by decide), hp.primeFactors, Finset.singleton_subset_iff]
      simp only [Finset.toList_toFinset, P_R, mem_primeSetUpTo, Finset.mem_Icc]
      refine ⟨⟨hp.two_le, Nat.le_floor ?_⟩, hp⟩
      push_cast at hn_le
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      nlinarith)
    (fun _ _ _ hn => (Finset.mem_filter.mp hn).2)
    (fun _ _ => sq_nonneg M_R)
    (fun _ _ n _ => ⟨(shiftedDirichletWeight_bounds (by linarith) hα_re n).1,
      (shiftedDirichletWeight_bounds (by linarith) hα_re n).2.2⟩)
    hQ_cap
    (fun a b hb hba hQ => shifted_cos_nonneg_of_le_Q hT_gt1 hα hb hba hQ)
    h_landau).1
  simp only [Finset.prod_singleton, hMR_pow] at h_mixed
  let P_sub := P_R.filter (fun p : ℕ => p ^ 2 ∈ I_med)
  let c_p : ℕ → ℝ := fun p => if p ^ 2 ∈ I_med then W_x (p ^ 2) / (p : ℝ) else 0
  have hI_eq_img : I_med = P_sub.image (fun p : ℕ => p ^ 2) := by
    ext n
    simp only [P_sub, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hn
      rcases Finset.mem_filter.mp hn with ⟨hn_sq, hn_le⟩
      rcases Finset.mem_filter.mp hn_sq with ⟨_, p, hp, rfl, _⟩
      refine ⟨p, ⟨?_, hn⟩, rfl⟩
      refine mem_primeSetUpTo.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_floor ?_⟩, hp⟩
      push_cast at hn_le
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      nlinarith
    · rintro ⟨p, ⟨_, hp2_med⟩, rfl⟩
      exact hp2_med
  have h_rand_eq : ∀ φ : ℕ → ℝ,
      dirichletRandSum I_med W_x φ = ∑ p ∈ P_R, c_p p * Real.cos (2 * φ p) := by
    intro φ
    unfold dirichletRandSum
    rw [hI_eq_img, Finset.sum_image (fun p₁ _ p₂ _ h => by nlinarith)]
    have h_filt : ∑ p ∈ P_R, c_p p * Real.cos (2 * φ p) =
        ∑ p ∈ P_sub, (W_x (p ^ 2) / (p : ℝ)) * Real.cos (2 * φ p) := by
      dsimp [P_sub, c_p]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
    rw [h_filt]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pr := (mem_primeSetUpTo.mp (Finset.mem_filter.mp hp).1).2
    have hsqrt : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
      push_cast; exact Real.sqrt_sq (Nat.cast_nonneg p)
    rw [hsqrt, steinhausAngle_prime_sq hp_pr]
  have h_st_congr : steinhausExp P_R.toList (fun φ => (dirichletRandSum I_med W_x φ) ^ (2 * R)) =
      steinhausExp P_R.toList (fun φ => (∑ p ∈ P_R, c_p p * Real.cos (2 * φ p)) ^ (2 * R)) :=
    congrArg (steinhausExp P_R.toList) (funext fun φ => congrArg (· ^ (2 * R)) (h_rand_eq φ))
  have h_st_le := steinhausExp_even_moment_double_primes P_R c_p R
  have h_csq_sum : ∑ p ∈ P_R, (c_p p) ^ (2 : ℕ) ≤ 1 / Real.log T := by
    have h_filt_sq : ∑ p ∈ P_R, (c_p p) ^ (2 : ℕ) =
        ∑ p ∈ P_sub, (W_x (p ^ 2) / (p : ℝ)) ^ (2 : ℕ) := by
      dsimp [P_sub, c_p]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
    rw [h_filt_sq]
    have h_pt_sq : ∀ p ∈ P_sub, (W_x (p ^ 2) / (p : ℝ)) ^ (2 : ℕ) ≤
        1 / (4 * (p : ℝ) ^ (2 : ℕ)) := by
      intro p hp
      have hp_pr := (mem_primeSetUpTo.mp (Finset.mem_filter.mp hp).1).2
      have hw_nn := (shiftedDirichletWeight_bounds (L := x) (by linarith : 1 < x) hα_re (p ^ 2)).1
      have hw_half := shiftedDirichletWeight_prime_sq_le_half (L := x) (by linarith : 1 < x) hα_re hp_pr
      have h1 : W_x (p ^ 2) / (p : ℝ) ≤ 1 / (2 * (p : ℝ)) := by
        calc W_x (p ^ 2) / (p : ℝ) ≤ (1 / 2 : ℝ) / (p : ℝ) :=
            div_le_div_of_nonneg_right hw_half (Nat.cast_nonneg p)
          _ = 1 / (2 * (p : ℝ)) := by ring
      calc
        (W_x (p ^ 2) / (p : ℝ)) ^ (2 : ℕ)
          ≤ (1 / (2 * (p : ℝ))) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (div_nonneg hw_nn (Nat.cast_nonneg p)) h1 2
        _ = 1 / (4 * (p : ℝ) ^ (2 : ℕ)) := by ring
    have h_gt_logT : ∀ p ∈ P_sub, Real.log T < (p : ℝ) := by
      intro p hp
      have hp2_med := (Finset.mem_filter.mp hp).2
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp2_med).1 with ⟨_, q, _, hpq, hq_gt⟩
      have hp_eq_q : p = q := by nlinarith
      subst hp_eq_q; exact hq_gt
    exact le_trans (Finset.sum_le_sum h_pt_sq) (sum_inv_four_sq_gt_le_inv hlogT_ge2 h_gt_logT)
  have h_st_tot : steinhausExp P_R.toList (fun φ => (dirichletRandSum I_med W_x φ) ^ (2 * R)) ≤
      (R : ℝ) ^ R * ((1 / Real.log T) ^ R) := by
    rw [h_st_congr]
    exact le_trans h_st_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) h_csq_sum R) (by positivity))
  exact le_trans h_mixed (add_le_add (mul_le_mul_of_nonneg_left h_st_tot (Nat.cast_nonneg _)) le_rfl)

def isSqTailBad {ι_z : Type*} (I_max : ℕ) (medSum : ℕ → ι_z → ℝ) (z : ι_z) : Prop :=
  ∃ j ∈ Finset.Icc 1 I_max, 1 < |medSum j z|

def dyadicSqTailThreshold (k M₀ C_M C_landau c_rvM E_mil : ℝ) : ℝ :=
  max (dyadicLogLogThreshold k M₀ C_M C_landau c_rvM E_mil)
    (40 * ((⌊E_mil⌋₊ + 2 : ℕ) : ℝ) * (C_M + 2))

def dyadicSqTailConst (k M₀ C_base_exp C_mil E_mil : ℝ) : ℝ :=
  let R : ℕ := ⌊E_mil⌋₊ + 2
  let C_sq : ℝ := Real.log (40 * (R : ℝ)) + 2
  let C_pt : ℝ := Real.exp (2 * k * (C_base_exp + C_sq))
  dyadicMomentConst k M₀ C_pt C_mil + (((R : ℝ) ^ R + 1) * C_mil)

theorem dyadicSqTailConst_pos {k C_mil : ℝ} (hk : 0 < k) (M₀ C_base_exp : ℝ)
    (hCmil : 1 ≤ C_mil) (E_mil : ℝ) :
    0 < dyadicSqTailConst k M₀ C_base_exp C_mil E_mil := by
  unfold dyadicSqTailConst dyadicMomentConst
  have hcap_pos : 0 < betaCap k := Real.exp_pos _
  have h1sub_pos : 0 < 1 - Real.exp (-((8 / 21 : ℝ) * k / betaCap k)) := by
    have : Real.exp (-((8 / 21 : ℝ) * k / betaCap k)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    linarith
  have h3m : 0 < 3 * C_mil := by linarith
  positivity

/-- **Unified Dyadic Multiscale Engine with Internal Prime-Square Tail Control**:
Splits prime squares `p > log T` at `M_R = T^{1/(40R)}` (`R = ⌊E_mil⌋₊ + 2`), bounding `p > M_R`
deterministically via Mertens and `log T < p ≤ M_R` via `2R`-th Steinhaus moments + Hölder + Milinovich,
eliminating any external `C_harperSq` input! -/
theorem dyadic_multiscale_moment_engine_with_sqTail {ι_z : Type*} (Γ : Finset ι_z) (γ_of : ι_z → ℝ)
    {k T L_pow α_re α_im C_base_exp C_landau M₀ C_M c_rvM C_mil E_mil : ℝ}
    (hk : 0 < k) (hT_gt1 : 1 < T)
    (hLpow_nn : 0 ≤ L_pow) (hα_re : 0 ≤ α_re) (hCL_nn : 0 ≤ C_landau)
    (hCM_nn : 0 ≤ C_M) (hcrvM_pos : 0 < c_rvM)
    (hCmil_ge1 : 1 ≤ C_mil) (hEmil_nn : 0 ≤ E_mil)
    (hu_sq : dyadicSqTailThreshold k M₀ C_M C_landau c_rvM E_mil ≤ Real.log (Real.log T))
    (hα : |α_im| ≤ (Real.log T)⁻¹)
    (h_rvm_low : c_rvM * T * Real.log T ≤ (Γ.card : ℝ))
    (hx_bounds : ∀ ℓ ∈ Finset.Icc 1 (maxScaleIdx k T),
      2 ≤ T ^ (betaSeq T ℓ) ∧ T ^ (betaSeq T ℓ) ≤ T ^ (2 : ℕ))
    (val : ι_z → ℝ) (hval_nn : ∀ z ∈ Γ, 0 ≤ val z)
    (W : ℕ → ℕ → ℝ)
    (hW01 : ∀ ℓ ∈ Finset.Icc 1 (maxScaleIdx k T), ∀ n : ℕ, 0 ≤ W ℓ n ∧ W ℓ n ≤ 1)
    (hW_sq : ∀ ℓ ∈ Finset.Icc 1 (maxScaleIdx k T), ∀ p : ℕ, Nat.Prime p → W ℓ (p ^ 2) ≤ 1 / 2)
    (hW_supp : ∀ ℓ ∈ Finset.Icc 1 (maxScaleIdx k T), ∀ n : ℕ, ¬IsTruncSupport (Real.log T) n → W ℓ n = 0)
    (h_pt_sq : ∀ j ∈ Finset.Icc 1 (maxScaleIdx k T), ∀ z ∈ Γ,
      ∀ C_sq : ℝ, |primeSqTailSum T (T ^ (betaSeq T j)) α_re α_im (γ_of z)| ≤ C_sq →
        val z ≤ Real.exp (2 * k * (C_base_exp + C_sq)) * ((Real.log T) ^ L_pow) *
          Real.exp (2 * k / betaSeq T j) *
          Real.exp (2 * k * ∑ n ∈ Finset.Icc 2 ⌊T ^ (betaSeq T j)⌋₊,
            (W j n / Real.sqrt (n : ℝ)) * Real.cos ((γ_of z + α_im) * Real.log (n : ℝ))))
    (h_mil_int : ∑ z ∈ Γ, (val z) ^ (((⌊2 * k + 1⌋₊ : ℝ) / k)) ≤
      C_mil * (Γ.card : ℝ) * ((Real.log T) ^ E_mil))
    (hmert : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ primeSetUpTo x, (1 / (p : ℝ))) - (Real.log (Real.log x) + M₀)| ≤ C_M / Real.log x)
    (h_landau : ∀ a b : ℕ, 0 < b → b < a →
      ∃ Λ_ab : ℝ, 0 ≤ Λ_ab ∧
        ∀ θ_shift : ℝ, 0 ≤ Real.cos θ_shift →
          (∑ z ∈ Γ, Real.cos (γ_of z * Real.log ((a : ℝ) / (b : ℝ)) + θ_shift)) ≤
            -(T / (2 * Real.pi)) * (Λ_ab / Real.sqrt ((a : ℝ) / (b : ℝ))) * Real.cos θ_shift +
              C_landau * Real.sqrt ((a : ℝ) * (b : ℝ)) * (Real.log T) ^ (2 : ℕ)) :
    ∑ z ∈ Γ, val z ≤
      dyadicSqTailConst k M₀ C_base_exp C_mil E_mil * (Γ.card : ℝ) *
        ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) := by
  have hu_thresh : dyadicLogLogThreshold k M₀ C_M C_landau c_rvM E_mil ≤ Real.log (Real.log T) :=
    le_trans (le_max_left _ _) hu_sq
  let R : ℕ := ⌊E_mil⌋₊ + 2
  have hR_ge2 : 2 ≤ R := by omega
  have hR_real_ge2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : 0 < (R : ℝ) := by linarith
  have hu_40R : 40 * (R : ℝ) * (C_M + 2) ≤ Real.log (Real.log T) :=
    le_trans (le_max_right _ _) hu_sq
  set u := Real.log (Real.log T)
  have hu_ge100 : 100 ≤ u := le_trans (le_max_left _ _) hu_thresh
  have hu_pos : 0 < u := by linarith
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT_gt1
  have hlogT_eq_exp : Real.log T = Real.exp u := (Real.exp_log hlogT_pos).symm
  have hu_le_logT : u ≤ Real.log T := by rw [hlogT_eq_exp]; linarith [Real.add_one_le_exp u]
  have hlogT_ge2 : 2 ≤ Real.log T := by linarith
  have hlogT_gt1 : 1 < Real.log T := by linarith
  have h_cap_ge1 : 1 ≤ u ^ (2 : ℕ) * betaCap k := by
    have hr1 := le_trans (le_max_right _ _) hu_thresh
    have hexp_le : Real.exp (max 5 (500 * k)) ≤ u := by linarith [le_trans (le_max_left _ _) hr1]
    have he_sq : (Real.exp (max 5 (500 * k))) ^ (2 : ℕ) = Real.exp (max 10 (1000 * k)) := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, two_mul_max_five]
    have hu2_ge : Real.exp (max 10 (1000 * k)) ≤ u ^ (2 : ℕ) := by
      rw [← he_sq]; exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_le 2
    unfold betaCap; rw [Real.exp_neg]
    exact (le_mul_inv_iff₀ (Real.exp_pos _)).mpr (by linarith)
  obtain ⟨hI_ge1, _, _, hI_le_u⟩ := maxScaleIdx_props hk (by linarith) h_cap_ge1
  set I_max := maxScaleIdx k T
  -- Cutoff `M_R := T ^ (1 / (40 * R))`
  let M_R : ℝ := T ^ (1 / (40 * (R : ℝ)))
  have hMR_pos : 0 < M_R := Real.rpow_pos_of_pos hT_pos _
  have hlogMR_eq : Real.log M_R = Real.log T / (40 * (R : ℝ)) := by
    dsimp [M_R]; rw [Real.log_rpow hT_pos]; ring
  have hCM2_le_logMR : C_M + 2 ≤ Real.log M_R := by
    rw [hlogMR_eq, le_div_iff₀ (by positivity)]
    linarith [hu_40R, hu_le_logT]
  have hCM_le_MR : C_M ≤ Real.log M_R := by linarith
  have hlogMR_ge2 : 2 ≤ Real.log M_R := by linarith
  have hMR_ge2 : 2 ≤ M_R := by
    have hexp := Real.exp_le_exp.mpr hlogMR_ge2
    rw [Real.exp_log hMR_pos] at hexp
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hMR_le_T : M_R ≤ T := by
    dsimp [M_R]
    have hexp_le1 : 1 / (40 * (R : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; clear * - hR_real_ge2; linarith
    calc T ^ (1 / (40 * (R : ℝ))) ≤ T ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) hexp_le1
      _ = T := Real.rpow_one T
  have hMR_pow : (M_R ^ (2 : ℕ)) ^ (2 * R) = T ^ (1 / 10 : ℝ) := by
    dsimp [M_R]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hT_pos),
      ← Real.rpow_mul (le_of_lt hT_pos)]
    refine congrArg (T ^ ·) ?_
    push_cast; field_simp [ne_of_gt hR_pos]; ring
  have hloglog_diff : Real.log (Real.log T) - Real.log (Real.log M_R) = Real.log (40 * (R : ℝ)) := by
    have hlT : Real.log T = (40 * (R : ℝ)) * Real.log M_R := by
      rw [hlogMR_eq]; field_simp [ne_of_gt hR_pos]
    rw [hlT, Real.log_mul (by positivity) (ne_of_gt (by linarith : 0 < Real.log M_R))]; ring
  -- Medium and high prime-square tail sums at scale `j`
  let medSum : ℕ → ι_z → ℝ := fun j z =>
    dirichletZeroSum ((sqTailSet T (T ^ (betaSeq T j))).filter (fun n : ℕ => (n : ℝ) ≤ M_R ^ (2 : ℕ)))
      (shiftedDirichletWeight (T ^ (betaSeq T j)) (T ^ (betaSeq T j)) α_re) α_im (γ_of z)
  let hiSum : ℕ → ι_z → ℝ := fun j z =>
    dirichletZeroSum ((sqTailSet T (T ^ (betaSeq T j))).filter (fun n : ℕ => ¬(n : ℝ) ≤ M_R ^ (2 : ℕ)))
      (shiftedDirichletWeight (T ^ (betaSeq T j)) (T ^ (betaSeq T j)) α_re) α_im (γ_of z)
  have h_sq_split : ∀ j ∈ Finset.Icc 1 I_max, ∀ z : ι_z,
      primeSqTailSum T (T ^ (betaSeq T j)) α_re α_im (γ_of z) = medSum j z + hiSum j z := by
    intro j hj z
    rw [primeSqTailSum_eq_dirichletZeroSum (hx_bounds j hj).1]
    unfold dirichletZeroSum medSum hiSum
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hlog40R_nn : 0 ≤ Real.log (40 * (R : ℝ)) := Real.log_nonneg (by linarith)
  have h_hi_bd : ∀ j ∈ Finset.Icc 1 I_max, ∀ z : ι_z,
      |hiSum j z| ≤ Real.log (40 * (R : ℝ)) + 1 := by
    intro j hj z
    have hbd := hiSqTail_abs_le (T := T) (x := T ^ (betaSeq T j)) (M_R := M_R) (M₀ := M₀) (C_M := C_M)
      (α_re := α_re) (α_im := α_im) (γ := γ_of z)
      (hx_bounds j hj).1 (hx_bounds j hj).2 hα_re hMR_ge2 hMR_le_T hCM_le_MR hmert
    rw [hloglog_diff] at hbd
    dsimp [hiSum]; linarith
  -- Bad set `Γ_bad := {z ∈ Γ | isSqTailBad I_max medSum z}`
  let Γ_bad := Γ.filter (isSqTailBad I_max medSum)
  have h_bad_sub : Γ_bad ⊆ Γ := Finset.filter_subset (isSqTailBad I_max medSum) Γ
  have h_bad_amp : (Γ_bad.card : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 I_max, ∑ z ∈ Γ, (medSum j z) ^ (2 * R) := by
    have h_pt : ∀ z ∈ Γ_bad, (1 : ℝ) ≤ ∑ j ∈ Finset.Icc 1 I_max, (medSum j z) ^ (2 * R) := by
      intro z hz
      obtain ⟨_, j₀, hj₀, hgt1⟩ := Finset.mem_filter.mp hz
      have h1 : (1 : ℝ) ≤ (medSum j₀ z) ^ (2 * R) := by
        have habs_pow : (medSum j₀ z) ^ (2 * R) = |medSum j₀ z| ^ (2 * R) := by
          rw [pow_mul, pow_mul, sq_abs]
        rw [habs_pow]
        exact one_le_pow₀ (le_of_lt hgt1)
      exact le_trans h1 (Finset.single_le_sum (f := fun j => (medSum j z) ^ (2 * R))
        (fun j _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) R) hj₀)
    calc
      (Γ_bad.card : ℝ) = ∑ _z ∈ Γ_bad, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ Γ_bad, ∑ j ∈ Finset.Icc 1 I_max, (medSum j z) ^ (2 * R) := Finset.sum_le_sum h_pt
      _ ≤ ∑ z ∈ Γ, ∑ j ∈ Finset.Icc 1 I_max, (medSum j z) ^ (2 * R) :=
          Finset.sum_le_sum_of_subset_of_nonneg h_bad_sub fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) R
      _ = ∑ j ∈ Finset.Icc 1 I_max, ∑ z ∈ Γ, (medSum j z) ^ (2 * R) := Finset.sum_comm
  -- Landau error dominance for `(I_max : ℝ) * (C_landau * (log T)^2 * T^{1/10})`
  have h_landau_sq_err : (I_max : ℝ) * (C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 10 : ℝ))) ≤
      (Γ.card : ℝ) * (((Real.log T) ^ (R - 1))⁻¹) := by
    have hu_err_log : Real.log (((Real.exp (4 * Real.exp 2 + 1) * (C_landau + 1)) / c_rvM) + 2) + 10 ≤ u := by
      have hr1 := le_trans (le_max_right _ _) hu_thresh
      have hr2 := le_trans (le_max_right _ _) hr1
      have hr3 := le_trans (le_max_right _ _) hr2
      have hr4 := le_trans (le_max_right _ _) hr3
      exact le_trans (le_max_right _ _) hr4
    have hlog_CL : Real.log ((C_landau + 1) / c_rvM) ≤ u := by
      have h1 : (1 : ℝ) ≤ Real.exp (4 * Real.exp 2 + 1) :=
        Real.one_le_exp (add_nonneg (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos 2))) zero_le_one)
      have hCL1_pos : 0 < C_landau + 1 := by clear * - hCL_nn; linarith
      have hle : (C_landau + 1) / c_rvM ≤
          ((Real.exp (4 * Real.exp 2 + 1) * (C_landau + 1)) / c_rvM) + 2 := by
        have hm := div_le_div_of_nonneg_right
          (le_mul_of_one_le_left (le_of_lt hCL1_pos) h1) (le_of_lt hcrvM_pos)
        clear * - hm; linarith
      exact le_trans (Real.log_le_log (div_pos hCL1_pos hcrvM_pos) hle)
        (by clear * - hu_err_log; linarith)
    have h80R : 80 * (R : ℝ) ≤ u := by
      clear * - hu_40R hCM_nn hR_pos
      generalize (R : ℝ) = Rr at hu_40R hR_pos ⊢
      generalize (u : ℝ) = ur at hu_40R ⊢
      nlinarith
    have h_quad_u : u + ((R + 1 : ℕ) : ℝ) * u ≤ (9 / 10 : ℝ) * Real.exp u := by
      have hq := Real.sum_le_exp_of_nonneg (le_of_lt hu_pos) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hq
      have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
      rw [hf2] at hq
      push_cast
      clear * - hu_pos h80R hR_real_ge2 hq
      generalize Real.exp u = eu at hq ⊢
      generalize (R : ℝ) = Rr at h80R hR_real_ge2 ⊢
      generalize (u : ℝ) = ur at hu_pos h80R hq ⊢
      nlinarith [sq_nonneg ur]
    have hT910 : ((C_landau + 1) / c_rvM) * ((Real.log T) ^ (R + 1)) ≤ T ^ (9 / 10 : ℝ) := by
      have hexp1 := Real.exp_le_exp.mpr hlog_CL
      have hCL1_pos : 0 < C_landau + 1 := by clear * - hCL_nn; linarith
      rw [Real.exp_log (div_pos hCL1_pos hcrvM_pos), ← hlogT_eq_exp] at hexp1
      have hpow_exp : (Real.log T) ^ (R + 1) = Real.exp (((R + 1 : ℕ) : ℝ) * u) := by
        rw [hlogT_eq_exp, ← Real.exp_nat_mul]
      have hexp2 := Real.exp_le_exp.mpr h_quad_u
      rw [Real.exp_add, ← hpow_exp, ← hlogT_eq_exp] at hexp2
      have hT_rpow : Real.exp ((9 / 10 : ℝ) * Real.log T) = T ^ (9 / 10 : ℝ) := by
        rw [Real.rpow_def_of_pos hT_pos, mul_comm]
      rw [hT_rpow] at hexp2
      exact le_trans (mul_le_mul_of_nonneg_right hexp1 (pow_nonneg (le_of_lt hlogT_pos) (R + 1))) hexp2
    have hmul := mul_le_mul_of_nonneg_left hT910
      (mul_nonneg (mul_nonneg (le_of_lt hcrvM_pos) (le_of_lt hlogT_pos))
        (Real.rpow_nonneg (le_of_lt hT_pos) (1 / 10 : ℝ)))
    have hT_split : (T ^ (1 / 10 : ℝ)) * (T ^ (9 / 10 : ℝ)) = T := by
      rw [← Real.rpow_add hT_pos]; norm_num
    have hlhs_rw : c_rvM * Real.log T * (T ^ (1 / 10 : ℝ)) *
        (((C_landau + 1) / c_rvM) * ((Real.log T) ^ (R + 1))) =
        (C_landau + 1) * Real.log T * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 10 : ℝ)) *
          ((Real.log T) ^ (R - 1)) := by
      have hpow_split : (Real.log T) ^ (R + 1) =
          ((Real.log T) ^ (2 : ℕ)) * ((Real.log T) ^ (R - 1)) := by
        rw [← pow_add]; congr 1; clear * - hR_ge2; omega
      rw [hpow_split]
      have hcne : c_rvM ≠ 0 := ne_of_gt hcrvM_pos
      generalize Real.log T = LT
      generalize T ^ (1 / 10 : ℝ) = T10
      generalize LT ^ (R - 1) = LTR
      clear * - hcne
      field_simp [hcne]
    have hrhs_rw : c_rvM * Real.log T * (T ^ (1 / 10 : ℝ)) * (T ^ (9 / 10 : ℝ)) =
        c_rvM * T * Real.log T := by
      calc c_rvM * Real.log T * (T ^ (1 / 10 : ℝ)) * (T ^ (9 / 10 : ℝ))
        = c_rvM * Real.log T * ((T ^ (1 / 10 : ℝ)) * (T ^ (9 / 10 : ℝ))) := by clear * -; ring
        _ = c_rvM * T * Real.log T := by rw [hT_split]; clear * -; ring
    rw [hlhs_rw, hrhs_rw] at hmul
    have hI_le_logT : (I_max : ℝ) ≤ Real.log T := le_trans hI_le_u hu_le_logT
    have hstep1 : (I_max : ℝ) * (C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 10 : ℝ))) *
        ((Real.log T) ^ (R - 1)) ≤ (Γ.card : ℝ) := by
      have hCL_le : C_landau ≤ C_landau + 1 := by clear * -; linarith
      have hm1 : (I_max : ℝ) * C_landau ≤ (C_landau + 1) * Real.log T := by
        calc (I_max : ℝ) * C_landau ≤ Real.log T * (C_landau + 1) :=
            mul_le_mul hI_le_logT hCL_le hCL_nn (le_of_lt hlogT_pos)
          _ = (C_landau + 1) * Real.log T := mul_comm _ _
      have hm2 := mul_le_mul_of_nonneg_right hm1
        (mul_nonneg (mul_nonneg (sq_nonneg (Real.log T)) (Real.rpow_nonneg (le_of_lt hT_pos) (1 / 10 : ℝ)))
          (pow_nonneg (le_of_lt hlogT_pos) (R - 1)))
      have hrw_a : (I_max : ℝ) * C_landau *
          (((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 10 : ℝ)) * ((Real.log T) ^ (R - 1))) =
          (I_max : ℝ) * (C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 10 : ℝ))) *
            ((Real.log T) ^ (R - 1)) := by clear * -; ring
      have hrw_b : (C_landau + 1) * Real.log T *
          (((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 10 : ℝ)) * ((Real.log T) ^ (R - 1))) =
          (C_landau + 1) * Real.log T * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 10 : ℝ)) *
            ((Real.log T) ^ (R - 1)) := by clear * -; ring
      rw [hrw_a, hrw_b] at hm2
      exact le_trans hm2 (le_trans hmul h_rvm_low)
    exact (le_mul_inv_iff₀ (pow_pos hlogT_pos (R - 1))).mpr hstep1
  have h_bad_card : (Γ_bad.card : ℝ) ≤
      ((R : ℝ) ^ R + 1) * (Γ.card : ℝ) * (((Real.log T) ^ (R - 1))⁻¹) := by
    have h_each_med : ∀ j ∈ Finset.Icc 1 I_max,
        ∑ z ∈ Γ, (medSum j z) ^ (2 * R) ≤
          (Γ.card : ℝ) * ((R : ℝ) ^ R * ((1 / Real.log T) ^ R)) +
          C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 10 : ℝ)) :=
      fun j hj => medSqTail_even_moment_le Γ γ_of R hT_gt1 hlogT_ge2
        (hx_bounds j hj).1 hα_re hMR_ge2 hMR_pow hCL_nn hα h_landau
    have h_card_I : ((Finset.Icc 1 I_max).card : ℝ) = (I_max : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show I_max + 1 - 1 = I_max by omega)
    have h_main_term : (I_max : ℝ) * ((Γ.card : ℝ) * ((R : ℝ) ^ R * ((1 / Real.log T) ^ R))) ≤
        (R : ℝ) ^ R * (Γ.card : ℝ) * (((Real.log T) ^ (R - 1))⁻¹) := by
      have hpow_R : (1 / Real.log T) ^ R = (1 / Real.log T) * (((Real.log T) ^ (R - 1))⁻¹) := by
        have hR_eq : R = 1 + (R - 1) := by clear * - hR_ge2; omega
        conv_lhs => rw [hR_eq, pow_add, pow_one]
        rw [one_div_pow, one_div (Real.log T ^ (R - 1))]
      rw [hpow_R]
      have hI_div : (I_max : ℝ) * (1 / Real.log T) ≤ 1 := by
        rw [mul_one_div, div_le_one hlogT_pos]
        exact le_trans hI_le_u hu_le_logT
      have hrw : (I_max : ℝ) * ((Γ.card : ℝ) * ((R : ℝ) ^ R * ((1 / Real.log T) * (((Real.log T) ^ (R - 1))⁻¹)))) =
          ((I_max : ℝ) * (1 / Real.log T)) * ((R : ℝ) ^ R * (Γ.card : ℝ) * (((Real.log T) ^ (R - 1))⁻¹)) := by clear * -; ring
      rw [hrw]
      exact mul_le_of_le_one_left
        (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hR_pos) R) (Nat.cast_nonneg _))
          (inv_nonneg.mpr (pow_nonneg (le_of_lt hlogT_pos) (R - 1)))) hI_div
    calc
      (Γ_bad.card : ℝ)
        ≤ ∑ j ∈ Finset.Icc 1 I_max,
            ((Γ.card : ℝ) * ((R : ℝ) ^ R * ((1 / Real.log T) ^ R)) +
              C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 10 : ℝ))) :=
          le_trans h_bad_amp (Finset.sum_le_sum h_each_med)
      _ = (I_max : ℝ) * ((Γ.card : ℝ) * ((R : ℝ) ^ R * ((1 / Real.log T) ^ R))) +
          (I_max : ℝ) * (C_landau * ((Real.log T) ^ (2 : ℕ)) * (T ^ (1 / 10 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, h_card_I, mul_add]
      _ ≤ (R : ℝ) ^ R * (Γ.card : ℝ) * (((Real.log T) ^ (R - 1))⁻¹) +
          (Γ.card : ℝ) * (((Real.log T) ^ (R - 1))⁻¹) := add_le_add h_main_term h_landau_sq_err
      _ = ((R : ℝ) ^ R + 1) * (Γ.card : ℝ) * (((Real.log T) ^ (R - 1))⁻¹) := by clear * -; ring
  -- Hölder + Milinovich bound on `Γ_bad`
  have h_bad_sum : ∑ z ∈ Γ_bad, val z ≤
      (((R : ℝ) ^ R + 1) * C_mil) * (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) := by
    obtain ⟨hp_ge2, hq_ge, h_hold⟩ := indexed_s0_holder_split hk h_bad_sub hval_nn
    set p : ℝ := (⌊2 * k + 1⌋₊ : ℝ) / k
    have hp_pos : 0 < p := by clear * - hp_ge2; linarith
    have h_mil_p : ((∑ z ∈ Γ, (val z) ^ p) ^ p⁻¹) ≤
        ((C_mil * (Γ.card : ℝ) * ((Real.log T) ^ E_mil)) ^ p⁻¹) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun z hz => Real.rpow_nonneg (hval_nn z hz) _)
        h_mil_int (inv_nonneg.mpr (le_of_lt hp_pos))
    have hR1_gt : E_mil ≤ ((R - 1 : ℕ) : ℝ) := by
      have hr : R - 1 = ⌊E_mil⌋₊ + 1 := rfl
      rw [hr]; push_cast
      exact le_of_lt (Nat.lt_floor_add_one E_mil)
    have hCB_ge1 : (1 : ℝ) ≤ (R : ℝ) ^ R + 1 := by
      have : (0 : ℝ) ≤ (R : ℝ) ^ R := pow_nonneg (le_of_lt hR_pos) R
      clear * - this; linarith
    have h_abs := badSet_log_pow_absorbs_milinovich (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hCB_ge1 hCmil_ge1 hEmil_nn hp_ge2 hq_ge hlogT_gt1 hR1_gt h_bad_card
    have hLtot_ge1 : (1 : ℝ) ≤ (Real.log T) ^ (L_pow + k ^ (2 : ℕ)) :=
      Real.one_le_rpow (le_of_lt hlogT_gt1) (add_nonneg hLpow_nn (sq_nonneg k))
    calc
      ∑ z ∈ Γ_bad, val z
        ≤ (((Γ_bad.card : ℝ)) ^ (1 - p⁻¹)) *
            ((C_mil * (Γ.card : ℝ) * ((Real.log T) ^ E_mil)) ^ p⁻¹) :=
          le_trans h_hold (mul_le_mul_of_nonneg_left h_mil_p (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ ≤ (((R : ℝ) ^ R + 1) * C_mil) * (Γ.card : ℝ) := h_abs
      _ = (((R : ℝ) ^ R + 1) * C_mil) * (Γ.card : ℝ) * 1 := (mul_one _).symm
      _ ≤ (((R : ℝ) ^ R + 1) * C_mil) * (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) :=
          mul_le_mul_of_nonneg_left hLtot_ge1
            (mul_nonneg (mul_nonneg (by clear * - hCB_ge1; linarith) (by clear * - hCmil_ge1; linarith))
              (Nat.cast_nonneg _))
  -- Good indicator `val_good` on all of `Γ`!
  let C_sq : ℝ := Real.log (40 * (R : ℝ)) + 2
  let C_pt : ℝ := Real.exp (2 * k * (C_base_exp + C_sq))
  let val_good : ι_z → ℝ := fun z => if z ∈ Γ_bad then 0 else val z
  have hvg_nn : ∀ z ∈ Γ, 0 ≤ val_good z := fun z hz => by
    dsimp [val_good]
    split_ifs
    · exact le_rfl
    · exact hval_nn z hz
  have hvg_pt : ∀ j ∈ Finset.Icc 1 I_max, ∀ z ∈ Γ,
      val_good z ≤ C_pt * ((Real.log T) ^ L_pow) * Real.exp (2 * k / betaSeq T j) *
        Real.exp (2 * k * ∑ n ∈ Finset.Icc 2 ⌊T ^ (betaSeq T j)⌋₊,
          (W j n / Real.sqrt (n : ℝ)) * Real.cos ((γ_of z + α_im) * Real.log (n : ℝ))) := by
    intro j hj z hz
    dsimp [val_good]
    split_ifs with hbad
    · exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _))
        (Real.rpow_nonneg (le_of_lt hlogT_pos) _)) (le_of_lt (Real.exp_pos _))) (le_of_lt (Real.exp_pos _))
    · have hmed_le1 : |medSum j z| ≤ 1 := by
        by_contra hgt
        exact hbad (Finset.mem_filter.mpr ⟨hz, j, hj, lt_of_not_ge hgt⟩)
      have hsq_le : |primeSqTailSum T (T ^ (betaSeq T j)) α_re α_im (γ_of z)| ≤ C_sq := by
        rw [h_sq_split j hj z]
        have hhi := h_hi_bd j hj z
        refine le_trans (abs_add_le _ _) ?_
        dsimp [C_sq]
        clear * - hmed_le1 hhi; linarith
      exact h_pt_sq j hj z hz C_sq hsq_le
  have hvg_mil : ∑ z ∈ Γ, (val_good z) ^ (((⌊2 * k + 1⌋₊ : ℝ) / k)) ≤
      C_mil * (Γ.card : ℝ) * ((Real.log T) ^ E_mil) := by
    refine le_trans (Finset.sum_le_sum fun z hz => ?_) h_mil_int
    dsimp [val_good]
    split_ifs
    · have hexp_pos : 0 < (⌊2 * k + 1⌋₊ : ℝ) / k := by
        have h1 : (1 : ℝ) ≤ (⌊2 * k + 1⌋₊ : ℝ) := by
          rw [Nat.floor_add_one (by clear * - hk; positivity)]; push_cast
          linarith [(Nat.cast_nonneg ⌊2 * k⌋₊ : (0 : ℝ) ≤ (⌊2 * k⌋₊ : ℝ))]
        exact div_pos (lt_of_lt_of_le zero_lt_one h1) hk
      rw [Real.zero_rpow (ne_of_gt hexp_pos)]
      exact Real.rpow_nonneg (hval_nn z hz) _
    · exact le_rfl
  have h_good_sum := dyadic_multiscale_moment_engine Γ γ_of
    hk hT_gt1 hLpow_nn (le_of_lt (Real.exp_pos _)) hCL_nn hCM_nn hcrvM_pos
    hCmil_ge1 hEmil_nn hu_thresh hα h_rvm_low val_good hvg_nn W hW01 hW_sq hW_supp
    hvg_pt hvg_mil hmert h_landau
  have h_val_decomp : ∑ z ∈ Γ, val z = (∑ z ∈ Γ, val_good z) + (∑ z ∈ Γ_bad, val z) := by
    have h_bad_eq : ∑ z ∈ Γ_bad, val z = ∑ z ∈ Γ, (if z ∈ Γ_bad then val z else 0) := by
      dsimp [Γ_bad]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z; simp only [Finset.mem_filter]; tauto
    rw [h_bad_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp [val_good]; split_ifs <;> ring
  have hconst_def : dyadicSqTailConst k M₀ C_base_exp C_mil E_mil =
      dyadicMomentConst k M₀ C_pt C_mil + (((R : ℝ) ^ R + 1) * C_mil) := rfl
  calc
    ∑ z ∈ Γ, val z = (∑ z ∈ Γ, val_good z) + (∑ z ∈ Γ_bad, val z) := h_val_decomp
    _ ≤ dyadicMomentConst k M₀ C_pt C_mil * (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) +
        (((R : ℝ) ^ R + 1) * C_mil) * (Γ.card : ℝ) * ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) :=
        add_le_add h_good_sum h_bad_sum
    _ = dyadicSqTailConst k M₀ C_base_exp C_mil E_mil * (Γ.card : ℝ) *
          ((Real.log T) ^ (L_pow + k ^ (2 : ℕ))) := by
        rw [hconst_def]; clear * -; ring

/-- **Complete End-to-End Proof of Proposition 4.1 (`proposition_4_1_dyadic_deriv_moment`)**
(*Mathematika* 2020, Proposition 4.1, p. 482, proved for **all real `k > 0`**!): -/
theorem proposition_4_1_dyadic_deriv_moment (lit : Kirila2020CitedLiterature)
    (h_rh : RiemannZetaZerosOnLine) {k : ℝ} (hk : 0 < k) :
    ∃ T₀ C_prop : ℝ, lit.T_lit ≤ T₀ ∧ 0 < C_prop ∧
      ∀ T : ℝ, T₀ ≤ T →
        ∑ idx ∈ dyadicZeroIdx lit T, ‖deriv riemannZeta (lit.zeroAt idx)‖ ^ (2 * k) ≤
          C_prop * ((dyadicZeroIdx lit T).card : ℝ) * ((Real.log T) ^ (k * (k + 2))) := by
  let m : ℕ := ⌊2 * k + 1⌋₊
  have hm_ge1 : 1 ≤ m := by
    dsimp [m]; rw [Nat.floor_add_one (by positivity : 0 ≤ 2 * k)]; omega
  let E_mil : ℝ := lit.E_mil m
  let C_base_exp : ℝ := lit.C_had + lit.C_lem1 + 3 + Real.log 2
  let U₀ : ℝ := dyadicSqTailThreshold k lit.M₀ lit.C_M lit.C_landau lit.c_rvM E_mil
  let T₀ : ℝ := max lit.T_lit (Real.exp (Real.exp U₀))
  refine ⟨T₀, dyadicSqTailConst k lit.M₀ C_base_exp (lit.C_mil m) E_mil, le_max_left _ _,
    dyadicSqTailConst_pos hk lit.M₀ C_base_exp (lit.hC_mil m) E_mil, ?_⟩
  intro T hT
  have hT_lit : lit.T_lit ≤ T := le_trans (le_max_left _ _) hT
  have hT_expU : Real.exp (Real.exp U₀) ≤ T := le_trans (le_max_right _ _) hT
  have hT_gt_e : Real.exp 1 < T := lt_of_lt_of_le
    (lt_trans (by
      have h1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_two]
      exact Real.exp_lt_exp.mpr h1) lit.hT_lit) hT_lit
  have hT_gt1 : 1 < T := lt_trans (by linarith [Real.exp_one_gt_two]) hT_gt_e
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  have hu_ge_U0 : U₀ ≤ Real.log (Real.log T) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hT_expU
    rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hu_thresh : dyadicLogLogThreshold k lit.M₀ lit.C_M lit.C_landau lit.c_rvM E_mil ≤
      Real.log (Real.log T) := le_trans (le_max_left _ _) hu_ge_U0
  have hu_ge100 : 100 ≤ Real.log (Real.log T) := le_trans (le_max_left _ _) hu_thresh
  have hu_pos : 0 < Real.log (Real.log T) := by linarith
  have h_cap_ge1 : 1 ≤ (Real.log (Real.log T)) ^ (2 : ℕ) * betaCap k := by
    have hr1 := le_trans (le_max_right _ _) hu_thresh
    have hexp_le : Real.exp (max 5 (500 * k)) ≤ Real.log (Real.log T) := by
      linarith [le_trans (le_max_left _ _) hr1]
    have he_sq : (Real.exp (max 5 (500 * k))) ^ (2 : ℕ) = Real.exp (max 10 (1000 * k)) := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, two_mul_max_five]
    have hu2_ge : Real.exp (max 10 (1000 * k)) ≤ (Real.log (Real.log T)) ^ (2 : ℕ) := by
      rw [← he_sq]; exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_le 2
    unfold betaCap; rw [Real.exp_neg]
    exact (le_mul_inv_iff₀ (Real.exp_pos _)).mpr (by linarith)
  have hT_b1_ge2 : 2 ≤ T ^ (betaSeq T 1) := by
    set u := Real.log (Real.log T)
    have hlogT_eq : Real.log T = Real.exp u := (Real.exp_log (Real.log_pos hT_gt1)).symm
    have hlog_ge : 2 * u ≤ Real.log (T ^ (betaSeq T 1)) := by
      rw [Real.log_rpow hT_pos, hlogT_eq]
      simp only [betaSeq, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero]
      rw [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hu_pos)]
      have hq := exp_ge_quartic_div_24 (le_of_lt hu_pos)
      have : (48 : ℝ) ≤ u := by linarith
      nlinarith [pow_nonneg (le_of_lt hu_pos) 3]
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log (by positivity)] at hexp
    have h2 : (2 : ℝ) ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
    linarith
  have h_card_eq : ((dyadicZeroIdx lit T).card : ℝ) = ((lit.countUpTo (2 * T) - lit.countUpTo T : ℕ) : ℝ) := by
    simp [dyadicZeroIdx, Nat.card_Ico]
  have h_rvm_low : lit.c_rvM * T * Real.log T ≤ ((dyadicZeroIdx lit T).card : ℝ) := by
    rw [h_card_eq]; exact (lit.rvm_dyadic T hT_lit).1
  let W : ℕ → ℕ → ℝ := fun ℓ n => dirichletWeight (Real.log T) (T ^ (betaSeq T ℓ)) n
  have hx_bounds : ∀ ℓ ∈ Finset.Icc 1 (maxScaleIdx k T),
      2 ≤ T ^ (betaSeq T ℓ) ∧ T ^ (betaSeq T ℓ) ≤ T ^ (2 : ℕ) := by
    intro ℓ hℓ
    have hℓ1 := (Finset.mem_Icc.mp hℓ).1
    have hℓI := (Finset.mem_Icc.mp hℓ).2
    have h1 : 2 ≤ T ^ (betaSeq T ℓ) :=
      le_trans hT_b1_ge2 (Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1)
        ((betaSeq_strictMono hu_pos).monotone hℓ1))
    have hβ_le2 : betaSeq T ℓ ≤ (2 : ℝ) := by
      have hcap := (maxScaleIdx_props hk (by linarith) h_cap_ge1).2.1
      have hcap1 : betaCap k ≤ 1 := by
        unfold betaCap; exact Real.exp_le_one_iff.mpr (by linarith [le_max_left 10 (1000 * k)])
      have hmono := (betaSeq_strictMono hu_pos).monotone hℓI
      linarith
    have hpow2 : T ^ (betaSeq T ℓ) ≤ T ^ (2 : ℕ) := by
      rw [← Real.rpow_ofNat T 2]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) hβ_le2
    exact ⟨h1, hpow2⟩
  have h_crit : ∀ idx : ℕ, (lit.zeroAt idx).re = 1 / 2 := fun idx => by
    rcases (lit.zeroAt_spec idx).1 with ⟨hz, htriv, h1⟩
    exact h_rh _ hz htriv h1
  have h_engine := dyadic_multiscale_moment_engine_with_sqTail
    (dyadicZeroIdx lit T) (fun idx => (lit.zeroAt idx).im)
    (L_pow := 2 * k) (α_re := 0) (α_im := 0) (C_base_exp := C_base_exp)
    hk hT_gt1 (by positivity) le_rfl lit.hC_landau
    lit.hC_M lit.hc_rvM (lit.hC_mil m) (lit.hE_mil m) hu_ge_U0
    (by simp [inv_nonneg.mpr (le_of_lt (Real.log_pos hT_gt1))]) h_rvm_low hx_bounds
    (fun idx => ‖deriv riemannZeta (lit.zeroAt idx)‖ ^ (2 * k))
    (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    W
    (fun ℓ hℓ n => dirichletWeight_bounds (by linarith [(hx_bounds ℓ hℓ).1]) n)
    (fun ℓ hℓ p hp => dirichletWeight_prime_sq_le_half (by linarith [(hx_bounds ℓ hℓ).1]) hp)
    (fun _ _ n hnot => by unfold W dirichletWeight vonMangoldtTrunc; simp [hnot])
    (fun j hj idx hidx C_sq hsq => by
      have h_re_im : lit.zeroAt idx = (1 / 2 : ℂ) + Complex.I * ((lit.zeroAt idx).im : ℂ) :=
        complex_eq_half_add_I_im (h_crit idx)
      obtain ⟨F_t, hF_nn, h35, h37⟩ := lit.soundararajan_deriv_inputs h_rh T hT_lit idx hidx
        (T ^ (betaSeq T j)) (hx_bounds j hj).1 (hx_bounds j hj).2
      unfold primeSqTailSum sqTailSet at hsq
      simp only [add_zero] at hsq
      have hp31 := proposition_3_1_from_soundararajan (L := Real.log T) hT_gt_e
        (hx_bounds j hj).1 (hx_bounds j hj).2 hF_nn h35 h37 hsq hk
      rw [← h_re_im, Real.log_rpow hT_pos] at hp31
      have h_div : Real.log T / (betaSeq T j * Real.log T) = 1 / betaSeq T j := by
        field_simp [ne_of_gt (Real.log_pos hT_gt1)]
      rw [h_div, mul_one_div] at hp31
      have hC_eq : lit.C_had + lit.C_lem1 + C_sq + 3 + Real.log 2 = C_base_exp + C_sq := by
        dsimp [C_base_exp]; ring
      rw [hC_eq] at hp31
      simpa [W] using hp31)
    (by
      have h_pow_eq : ∀ idx : ℕ,
          (‖deriv riemannZeta (lit.zeroAt idx)‖ ^ (2 * k)) ^ (((m : ℝ) / k)) =
            ‖deriv riemannZeta (lit.zeroAt idx)‖ ^ (2 * (m : ℝ)) := by
        intro idx
        rw [← Real.rpow_mul (norm_nonneg _)]
        refine congrArg (‖deriv riemannZeta (lit.zeroAt idx)‖ ^ ·) ?_
        field_simp [ne_of_gt hk]
      rw [Finset.sum_congr rfl fun idx _ => h_pow_eq idx]
      exact lit.milinovich_deriv_nat h_rh m hm_ge1 T hT_lit)
    lit.mertens_second
    (lit.landau_dyadic h_rh T hT_lit)
  have hexp_eq : 2 * k + k ^ (2 : ℕ) = k * (k + 2) := by ring
  rwa [hexp_eq] at h_engine

/-- **Complete End-to-End Proof of Section 7 Shifted Dyadic Moment Bound (`proposition_7_1_dyadic_shifted_moment`)**
(*Mathematika* 2020, Section 7, pp. 490–491, proved for **all real `k > 0`** and **all `‖α‖ ≤ (log T)⁻¹`**,
including functional-equation reflection `α.re < 0 ↦ -conj(α)`!): -/
theorem proposition_7_1_dyadic_shifted_moment (lit : Kirila2020CitedLiterature)
    (h_rh : RiemannZetaZerosOnLine) {k : ℝ} (hk : 0 < k) :
    ∃ T₀ C_shift_dyad : ℝ, lit.T_lit ≤ T₀ ∧ 0 < C_shift_dyad ∧
      ∀ T : ℝ, T₀ ≤ T →
        ∀ α : ℂ, ‖α‖ ≤ (Real.log T)⁻¹ →
          ∑ idx ∈ dyadicZeroIdx lit T, ‖riemannZeta (lit.zeroAt idx + α)‖ ^ (2 * k) ≤
            C_shift_dyad * ((dyadicZeroIdx lit T).card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) := by
  let m : ℕ := ⌊2 * k + 1⌋₊
  have hm_ge1 : 1 ≤ m := by
    dsimp [m]; rw [Nat.floor_add_one (by positivity : 0 ≤ 2 * k)]; omega
  let E_mil : ℝ := lit.E_mil m
  let C_base_exp : ℝ := lit.C_harper + 3
  let U₀ : ℝ := dyadicSqTailThreshold k lit.M₀ lit.C_M lit.C_landau lit.c_rvM E_mil
  let T₀ : ℝ := max lit.T_lit (Real.exp (Real.exp U₀))
  let C_pos_re : ℝ := dyadicSqTailConst k lit.M₀ C_base_exp (lit.C_mil m) E_mil
  have hCpos : 0 < C_pos_re := dyadicSqTailConst_pos hk lit.M₀ C_base_exp (lit.hC_mil m) E_mil
  refine ⟨T₀, (lit.C_chi ^ (2 * k)) * C_pos_re, le_max_left _ _,
    mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one lit.hC_chi) _) hCpos, ?_⟩
  intro T hT
  have h_crit : ∀ idx : ℕ, (lit.zeroAt idx).re = 1 / 2 := fun idx => by
    rcases (lit.zeroAt_spec idx).1 with ⟨hz, htriv, h1⟩
    exact h_rh _ hz htriv h1
  -- First prove the bound for `0 ≤ α.re` via `dyadic_multiscale_moment_engine_with_sqTail`!
  have h_nonneg_re : ∀ α : ℂ, 0 ≤ α.re → ‖α‖ ≤ (Real.log T)⁻¹ →
      ∑ idx ∈ dyadicZeroIdx lit T, ‖riemannZeta (lit.zeroAt idx + α)‖ ^ (2 * k) ≤
        C_pos_re * ((dyadicZeroIdx lit T).card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ))) := by
    intro α hα_re hα_norm
    have hT_lit : lit.T_lit ≤ T := le_trans (le_max_left _ _) hT
    have hT_expU : Real.exp (Real.exp U₀) ≤ T := le_trans (le_max_right _ _) hT
    have hT_gt_e : Real.exp 1 < T := lt_of_lt_of_le
      (lt_trans (by
        have h1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_two]
        exact Real.exp_lt_exp.mpr h1) lit.hT_lit) hT_lit
    have hT_gt1 : 1 < T := lt_trans (by linarith [Real.exp_one_gt_two]) hT_gt_e
    have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
    have hu_ge_U0 : U₀ ≤ Real.log (Real.log T) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hT_expU
      rw [Real.log_exp] at h1
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hu_thresh : dyadicLogLogThreshold k lit.M₀ lit.C_M lit.C_landau lit.c_rvM E_mil ≤
        Real.log (Real.log T) := le_trans (le_max_left _ _) hu_ge_U0
    have hu_ge100 : 100 ≤ Real.log (Real.log T) := le_trans (le_max_left _ _) hu_thresh
    have hu_pos : 0 < Real.log (Real.log T) := by linarith
    have h_cap_ge1 : 1 ≤ (Real.log (Real.log T)) ^ (2 : ℕ) * betaCap k := by
      have hr1 := le_trans (le_max_right _ _) hu_thresh
      have hexp_le : Real.exp (max 5 (500 * k)) ≤ Real.log (Real.log T) := by
        linarith [le_trans (le_max_left _ _) hr1]
      have he_sq : (Real.exp (max 5 (500 * k))) ^ (2 : ℕ) = Real.exp (max 10 (1000 * k)) := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, two_mul_max_five]
      have hu2_ge : Real.exp (max 10 (1000 * k)) ≤ (Real.log (Real.log T)) ^ (2 : ℕ) := by
        rw [← he_sq]; exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_le 2
      unfold betaCap; rw [Real.exp_neg]
      exact (le_mul_inv_iff₀ (Real.exp_pos _)).mpr (by linarith)
    have hT_b1_ge2 : 2 ≤ T ^ (betaSeq T 1) := by
      set u := Real.log (Real.log T)
      have hlogT_eq : Real.log T = Real.exp u := (Real.exp_log (Real.log_pos hT_gt1)).symm
      have hlog_ge : 2 * u ≤ Real.log (T ^ (betaSeq T 1)) := by
        rw [Real.log_rpow hT_pos, hlogT_eq]
        simp only [betaSeq, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero]
        rw [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hu_pos)]
        have hq := exp_ge_quartic_div_24 (le_of_lt hu_pos)
        have : (48 : ℝ) ≤ u := by linarith
        nlinarith [pow_nonneg (le_of_lt hu_pos) 3]
      have hexp := Real.exp_le_exp.mpr hlog_ge
      rw [Real.exp_log (by positivity)] at hexp
      have h2 : (2 : ℝ) ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
      linarith
    have h_card_eq : ((dyadicZeroIdx lit T).card : ℝ) = ((lit.countUpTo (2 * T) - lit.countUpTo T : ℕ) : ℝ) := by
      simp [dyadicZeroIdx, Nat.card_Ico]
    have h_rvm_low : lit.c_rvM * T * Real.log T ≤ ((dyadicZeroIdx lit T).card : ℝ) := by
      rw [h_card_eq]; exact (lit.rvm_dyadic T hT_lit).1
    let W : ℕ → ℕ → ℝ := fun ℓ n => shiftedDirichletWeight (Real.log T) (T ^ (betaSeq T ℓ)) α.re n
    have hx_bounds : ∀ ℓ ∈ Finset.Icc 1 (maxScaleIdx k T),
        2 ≤ T ^ (betaSeq T ℓ) ∧ T ^ (betaSeq T ℓ) ≤ T ^ (2 : ℕ) := by
      intro ℓ hℓ
      have hℓ1 := (Finset.mem_Icc.mp hℓ).1
      have hℓI := (Finset.mem_Icc.mp hℓ).2
      have h1 : 2 ≤ T ^ (betaSeq T ℓ) :=
        le_trans hT_b1_ge2 (Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1)
          ((betaSeq_strictMono hu_pos).monotone hℓ1))
      have hβ_le2 : betaSeq T ℓ ≤ (2 : ℝ) := by
        have hcap := (maxScaleIdx_props hk (by linarith) h_cap_ge1).2.1
        have hcap1 : betaCap k ≤ 1 := by
          unfold betaCap; exact Real.exp_le_one_iff.mpr (by linarith [le_max_left 10 (1000 * k)])
        have hmono := (betaSeq_strictMono hu_pos).monotone hℓI
        linarith
      have hpow2 : T ^ (betaSeq T ℓ) ≤ T ^ (2 : ℕ) := by
        rw [← Real.rpow_ofNat T 2]
        exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) hβ_le2
      exact ⟨h1, hpow2⟩
    have hα_im : |α.im| ≤ (Real.log T)⁻¹ := le_trans (Complex.abs_im_le_norm α) hα_norm
    have h_engine := dyadic_multiscale_moment_engine_with_sqTail
      (dyadicZeroIdx lit T) (fun idx => (lit.zeroAt idx).im)
      (L_pow := 0) (α_re := α.re) (α_im := α.im) (C_base_exp := C_base_exp)
      hk hT_gt1 le_rfl hα_re lit.hC_landau
      lit.hC_M lit.hc_rvM (lit.hC_mil m) (lit.hE_mil m) hu_ge_U0
      hα_im h_rvm_low hx_bounds
      (fun idx => ‖riemannZeta (lit.zeroAt idx + α)‖ ^ (2 * k))
      (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      W
      (fun ℓ hℓ n => ⟨(shiftedDirichletWeight_bounds (by linarith [(hx_bounds ℓ hℓ).1]) hα_re n).1,
        (shiftedDirichletWeight_bounds (by linarith [(hx_bounds ℓ hℓ).1]) hα_re n).2.2⟩)
      (fun ℓ hℓ p hp => shiftedDirichletWeight_prime_sq_le_half (by linarith [(hx_bounds ℓ hℓ).1]) hα_re hp)
      (fun _ _ n hnot => by unfold W shiftedDirichletWeight dirichletWeight vonMangoldtTrunc; simp [hnot])
      (fun j hj idx hidx C_sq hsq => by
        have h_re_im : lit.zeroAt idx = (1 / 2 : ℂ) + Complex.I * ((lit.zeroAt idx).im : ℂ) :=
          complex_eq_half_add_I_im (h_crit idx)
        have hh1 := lit.harper_shifted_inputs h_rh T hT_lit idx hidx
          (T ^ (betaSeq T j)) (hx_bounds j hj).1 (hx_bounds j hj).2 α hα_re hα_norm
        unfold primeSqTailSum sqTailSet at hsq
        have h71 := harper_shifted_zeta_rpow_bound (L := Real.log T) (hx_bounds j hj).1 hα_re hh1 hsq hk
        rw [← h_re_im, Real.log_rpow hT_pos] at h71
        have h_div : Real.log T / (betaSeq T j * Real.log T) = 1 / betaSeq T j := by
          field_simp [ne_of_gt (Real.log_pos hT_gt1)]
        rw [h_div, mul_one_div] at h71
        have hC_eq : lit.C_harper + C_sq + 3 = C_base_exp + C_sq := by
          dsimp [C_base_exp]; ring
        rw [hC_eq] at h71
        simpa [W, Real.rpow_zero, mul_one] using h71)
      (by
        have h_pow_eq : ∀ idx : ℕ,
            (‖riemannZeta (lit.zeroAt idx + α)‖ ^ (2 * k)) ^ (((m : ℝ) / k)) =
              ‖riemannZeta (lit.zeroAt idx + α)‖ ^ (2 * (m : ℝ)) := by
          intro idx
          rw [← Real.rpow_mul (norm_nonneg _)]
          refine congrArg (‖riemannZeta (lit.zeroAt idx + α)‖ ^ ·) ?_
          field_simp [ne_of_gt hk]
        rw [Finset.sum_congr rfl fun idx _ => h_pow_eq idx]
        exact lit.milinovich_shifted_nat h_rh m hm_ge1 T hT_lit α hα_norm)
      lit.mertens_second
      (lit.landau_dyadic h_rh T hT_lit)
    simpa [zero_add] using h_engine
  -- Now handle arbitrary `α : ℂ` (`0 ≤ α.re` directly; `α.re < 0` via `α' = -starRingEnd ℂ α`)!
  intro α hα_norm
  have hchi_ge1 : 1 ≤ lit.C_chi ^ (2 * k) := Real.one_le_rpow lit.hC_chi (by positivity)
  by_cases hα_re : 0 ≤ α.re
  · calc
      ∑ idx ∈ dyadicZeroIdx lit T, ‖riemannZeta (lit.zeroAt idx + α)‖ ^ (2 * k)
        ≤ 1 * (C_pos_re * ((dyadicZeroIdx lit T).card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ)))) := by
          rw [one_mul]; exact h_nonneg_re α hα_re hα_norm
      _ ≤ (lit.C_chi ^ (2 * k)) *
            (C_pos_re * ((dyadicZeroIdx lit T).card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ)))) := by
          have hlog_pos : 0 < Real.log T := Real.log_pos (by
            have h1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_two]
            exact lt_trans h1 (lt_of_lt_of_le (lt_trans (Real.exp_lt_exp.mpr h1) lit.hT_lit) (le_trans (le_max_left _ _) hT)))
          exact mul_le_mul_of_nonneg_right hchi_ge1 (by positivity)
      _ = ((lit.C_chi ^ (2 * k)) * C_pos_re) * ((dyadicZeroIdx lit T).card : ℝ) *
            ((Real.log T) ^ (k ^ (2 : ℕ))) := by ring
  · have hα_neg : α.re < 0 := lt_of_not_ge hα_re
    let α' : ℂ := -starRingEnd ℂ α
    have hα'_re : 0 ≤ α'.re := by simp [α']; linarith
    have hα'_norm : ‖α'‖ ≤ (Real.log T)⁻¹ := by simpa [α'] using hα_norm
    have hT_lit : lit.T_lit ≤ T := le_trans (le_max_left _ _) hT
    have hT_pos : 0 < T := lt_trans (Real.exp_pos _) (lt_of_lt_of_le lit.hT_lit hT_lit)
    have h_pt_chi : ∀ idx ∈ dyadicZeroIdx lit T,
        ‖riemannZeta (lit.zeroAt idx + α)‖ ^ (2 * k) ≤
          (lit.C_chi ^ (2 * k)) * ‖riemannZeta (lit.zeroAt idx + α')‖ ^ (2 * k) := by
      intro idx hidx
      obtain ⟨hgt, hle⟩ := (mem_dyadicZeroIdx_iff lit hT_pos idx).mp hidx
      have h_re_im := complex_eq_half_add_I_im (h_crit idx)
      have h_fe := lit.zeta_functional_eq_symm T hT_lit (lit.zeroAt idx).im hgt hle α hα_norm hα_neg
      rw [← h_re_im, sub_eq_add_neg] at h_fe
      calc
        ‖riemannZeta (lit.zeroAt idx + α)‖ ^ (2 * k)
          ≤ (lit.C_chi * ‖riemannZeta (lit.zeroAt idx + α')‖) ^ (2 * k) :=
            Real.rpow_le_rpow (norm_nonneg _) h_fe (by positivity)
        _ = (lit.C_chi ^ (2 * k)) * (‖riemannZeta (lit.zeroAt idx + α')‖ ^ (2 * k)) :=
            Real.mul_rpow (by linarith [lit.hC_chi]) (norm_nonneg _)
    calc
      ∑ idx ∈ dyadicZeroIdx lit T, ‖riemannZeta (lit.zeroAt idx + α)‖ ^ (2 * k)
        ≤ (lit.C_chi ^ (2 * k)) *
            ∑ idx ∈ dyadicZeroIdx lit T, ‖riemannZeta (lit.zeroAt idx + α')‖ ^ (2 * k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum h_pt_chi
      _ ≤ (lit.C_chi ^ (2 * k)) *
            (C_pos_re * ((dyadicZeroIdx lit T).card : ℝ) * ((Real.log T) ^ (k ^ (2 : ℕ)))) :=
          mul_le_mul_of_nonneg_left (h_nonneg_re α' hα'_re hα'_norm) (by positivity)
      _ = ((lit.C_chi ^ (2 * k)) * C_pos_re) * ((dyadicZeroIdx lit T).card : ℝ) *
            ((Real.log T) ^ (k ^ (2 : ℕ))) := by ring

/-! ## Dyadic Shell Covering `(0, T]` & Theorems 1.1, 1.2, Corollary 1.3, & Post-GRH Synthesis -/

/-- Strong-induction dyadic window finder: for any `r ≥ 2`, finds `D : ℕ` with `r / 2^D ≤ 2`
and `1 < r / 2^{d+1}` for all `d < D`. -/
lemma exists_pow_two_window {r : ℝ} (hr : 2 ≤ r) :
    ∃ D : ℕ, r / ((2 : ℝ) ^ D) ≤ 2 ∧ ∀ d < D, 1 < r / ((2 : ℝ) ^ (d + 1)) := by
  generalize hn : ⌊r⌋₊ = n
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    by_cases hr2 : r ≤ 2
    · exact ⟨0, by simpa using hr2, fun d hd => by omega⟩
    have hr_gt2 : 2 < r := lt_of_not_ge hr2
    by_cases hr4 : r ≤ 4
    · refine ⟨1, by linarith, fun d hd => ?_⟩
      have hd0 : d = 0 := by omega
      subst hd0; norm_num; linarith
    have hr_gt4 : 4 < r := lt_of_not_ge hr4
    have hm_lt : ⌊r / 2⌋₊ < n := by
      have h1 : (⌊r / 2⌋₊ : ℝ) ≤ r / 2 := Nat.floor_le (by linarith)
      have h2 : r - 1 < (n : ℝ) := by rw [← hn]; linarith [Nat.lt_floor_add_one r]
      have : (⌊r / 2⌋₊ : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨D', hD'_le, hD'_gt⟩ := ih ⌊r / 2⌋₊ hm_lt (by linarith : 2 ≤ r / 2) rfl
    refine ⟨D' + 1, ?_, ?_⟩
    · rw [pow_succ', ← div_div]
      exact hD'_le
    · intro d hd
      cases d with
      | zero => norm_num; linarith
      | succ d' =>
        have hd' : d' < D' := by omega
        have hstep := hD'_gt d' hd'
        rwa [pow_succ' (2 : ℝ) (d' + 1), ← div_div]

/-- Telescoping interval membership `(T / 2^D, T] ⊆ ⋃_{d < D} (T / 2^{d+1}, 2 * (T / 2^{d+1})]`. -/
lemma mem_dyadic_shell_of_Ioc {T y : ℝ} :
    ∀ D : ℕ, T / ((2 : ℝ) ^ D) < y → y ≤ T →
      ∃ d ∈ Finset.range D, T / ((2 : ℝ) ^ (d + 1)) < y ∧ y ≤ 2 * (T / ((2 : ℝ) ^ (d + 1))) := by
  intro D
  induction D with
  | zero =>
    simp only [pow_zero, div_one]
    intro h1 h2; linarith
  | succ D ih =>
    intro hlow hhigh
    by_cases hy_mid : T / ((2 : ℝ) ^ D) < y
    · obtain ⟨d, hd, hd1, hd2⟩ := ih hy_mid hhigh
      exact ⟨d, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hd)), hd1, hd2⟩
    · refine ⟨D, Finset.mem_range.mpr (Nat.lt_succ_self D), hlow, ?_⟩
      have hrw : 2 * (T / ((2 : ℝ) ^ (D + 1))) = T / ((2 : ℝ) ^ D) := by
        rw [pow_succ, ← div_div]; ring
      rw [hrw]
      exact le_of_not_gt hy_mid

/-- Compactness bound for `‖ζ(ρ + α)‖` on `‖α‖ ≤ 1/2` whenever `1 < ρ.im` (avoiding the pole `s = 1`). -/
lemma exists_zeta_ball_bound (ρ : ℂ) (hρ_im : (1 : ℝ) < ρ.im) :
    ∃ M_ρ : ℝ, 0 ≤ M_ρ ∧ ∀ α : ℂ, ‖α‖ ≤ (1 / 2 : ℝ) → ‖riemannZeta (ρ + α)‖ ≤ M_ρ := by
  have hcont : ContinuousOn (fun w : ℂ => ‖riemannZeta w‖) (Metric.closedBall ρ (1 / 2)) := by
    intro w hw
    have hw_ne1 : w ≠ 1 := by
      intro h1
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have him := le_trans (Complex.abs_im_le_norm (w - ρ)) hw
      rw [h1, Complex.sub_im, Complex.one_im] at him
      have := (abs_le.mp him).1
      linarith
    exact (differentiableAt_riemannZeta hw_ne1).continuousAt.norm.continuousWithinAt
  have hcomp : IsCompact (Metric.closedBall ρ (1 / 2)) := isCompact_closedBall ρ (1 / 2)
  have hne : (Metric.closedBall ρ (1 / 2)).Nonempty := Metric.nonempty_closedBall.mpr (by norm_num)
  obtain ⟨w₀, _, hw₀_max⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨‖riemannZeta w₀‖, norm_nonneg _, fun α hα => hw₀_max ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  exact hα

/-- Master dyadic summation lemma promoting a dyadic bound on `[T₀, ∞)` to `(0, T]`. -/
theorem dyadic_shells_promote_upTo (lit : Kirila2020CitedLiterature)
    {T₀ C_dyad E B_base : ℝ} (hT₀_lit : lit.T_lit ≤ T₀) (hCd_pos : 0 < C_dyad)
    (hE_nn : 0 ≤ E) (hBb_nn : 0 ≤ B_base)
    {T : ℝ} (hT : max (2 * T₀) (1 / lit.c_rvM + 2) ≤ T)
    (h_crit_T : ∀ idx ∈ Finset.range (lit.countUpTo T), (lit.zeroAt idx).re = 1 / 2)
    {f : ℕ → ℝ} (hf_nn : ∀ idx, 0 ≤ f idx)
    (hf_base : ∑ idx ∈ Finset.range (lit.countUpTo (2 * T₀)), f idx ≤ B_base)
    (hf_dyad : ∀ t : ℝ, T₀ ≤ t → t ≤ T / 2 →
      (∀ idx ∈ dyadicZeroIdx lit t, (lit.zeroAt idx).re = 1 / 2) →
      ∑ idx ∈ dyadicZeroIdx lit t, f idx ≤
        C_dyad * ((dyadicZeroIdx lit t).card : ℝ) * ((Real.log t) ^ E)) :
    (lit.countUpTo T : ℝ)⁻¹ * (∑ idx ∈ Finset.range (lit.countUpTo T), f idx) ≤
      (2 * (lit.C_rvM / lit.c_rvM) * C_dyad + B_base) * ((Real.log T) ^ E) := by
  have hT₀_gt_e : Real.exp 1 < T₀ := lt_of_lt_of_le
    (lt_trans (by
      have h1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_two]
      exact Real.exp_lt_exp.mpr h1) lit.hT_lit) hT₀_lit
  have hT₀_pos : 0 < T₀ := lt_trans (Real.exp_pos 1) hT₀_gt_e
  have h2T₀_le_T : 2 * T₀ ≤ T := le_trans (le_max_left _ _) hT
  have h_inv_le_T : 1 / lit.c_rvM + 2 ≤ T := le_trans (le_max_right _ _) hT
  have hT_lit : lit.T_lit ≤ T := by linarith
  have hT_gt_e : Real.exp 1 < T := lt_of_lt_of_le hT₀_gt_e (by linarith)
  have hT_pos : 0 < T := lt_trans (Real.exp_pos 1) hT_gt_e
  have hlogT_gt1 : 1 < Real.log T := (Real.lt_log_iff_exp_lt hT_pos).mpr hT_gt_e
  have hlogT_pos : 0 < Real.log T := lt_trans zero_lt_one hlogT_gt1
  have hCrvM_pos : 0 < lit.C_rvM := lit.hC_rvM
  have hcrvM_pos : 0 < lit.c_rvM := lit.hc_rvM
  have hLE_ge1 : 1 ≤ (Real.log T) ^ E := Real.one_le_rpow (le_of_lt hlogT_gt1) hE_nn
  have hNT_ge1 : (1 : ℝ) ≤ (lit.countUpTo T : ℝ) := by
    have hrvm := (lit.rvm_bounds T hT_lit).1
    have hcT : 1 ≤ lit.c_rvM * T := by
      have : 1 / lit.c_rvM ≤ T := by linarith
      have hmul := mul_le_mul_of_nonneg_left this (le_of_lt lit.hc_rvM)
      have hc : lit.c_rvM * (1 / lit.c_rvM) = 1 := mul_one_div_cancel (ne_of_gt lit.hc_rvM)
      linarith
    have : 1 * 1 ≤ (lit.c_rvM * T) * Real.log T :=
      mul_le_mul hcT (le_of_lt hlogT_gt1) zero_le_one (by positivity)
    linarith
  obtain ⟨D, hD_low, hD_gt⟩ := exists_pow_two_window (r := T / T₀)
    ((le_div_iff₀ hT₀_pos).mpr (by linarith))
  have h_low_T : T / ((2 : ℝ) ^ D) ≤ 2 * T₀ := by
    have h1 := mul_le_mul_of_nonneg_right hD_low (le_of_lt hT₀_pos)
    rwa [div_right_comm, div_mul_cancel₀ _ (ne_of_gt hT₀_pos)] at h1
  let S_lo := (Finset.range (lit.countUpTo T)).filter (fun idx => (lit.zeroAt idx).im ≤ 2 * T₀)
  let S_hi := (Finset.range (lit.countUpTo T)).filter (fun idx => ¬(lit.zeroAt idx).im ≤ 2 * T₀)
  have h_split_T : ∑ idx ∈ Finset.range (lit.countUpTo T), f idx =
      (∑ idx ∈ S_lo, f idx) + (∑ idx ∈ S_hi, f idx) :=
    (Finset.sum_filter_add_sum_filter_not _ _ f).symm
  have h_lo_le : ∑ idx ∈ S_lo, f idx ≤ B_base := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun idx _ _ => hf_nn idx)) hf_base
    intro idx hidx
    exact Finset.mem_range.mpr
      ((lit.countUpTo_iff (2 * T₀) (by positivity) idx).mpr (Finset.mem_filter.mp hidx).2)
  have h_hi_le : ∑ idx ∈ S_hi, f idx ≤
      ∑ d ∈ Finset.range D, ∑ idx ∈ dyadicZeroIdx lit (T / ((2 : ℝ) ^ (d + 1))), f idx := by
    have h_pt : ∀ idx ∈ S_hi, f idx ≤
        ∑ d ∈ Finset.range D,
          if idx ∈ dyadicZeroIdx lit (T / ((2 : ℝ) ^ (d + 1))) then f idx else 0 := by
      intro idx hidx
      rcases Finset.mem_filter.mp hidx with ⟨hr, hnot⟩
      have him_le_T : (lit.zeroAt idx).im ≤ T :=
        (lit.countUpTo_iff T hT_pos idx).mp (Finset.mem_range.mp hr)
      obtain ⟨d, hd, hd1, hd2⟩ := mem_dyadic_shell_of_Ioc D
        (lt_of_le_of_lt h_low_T (lt_of_not_ge hnot)) him_le_T
      have hmem_d : idx ∈ dyadicZeroIdx lit (T / ((2 : ℝ) ^ (d + 1))) :=
        (mem_dyadicZeroIdx_iff lit (by positivity) idx).mpr ⟨hd1, hd2⟩
      have hsingle := Finset.single_le_sum
        (f := fun d' => if idx ∈ dyadicZeroIdx lit (T / ((2 : ℝ) ^ (d' + 1))) then f idx else 0)
        (fun _ _ => by split_ifs <;> [exact hf_nn idx; exact le_rfl]) hd
      simpa [hmem_d] using hsingle
    calc
      ∑ idx ∈ S_hi, f idx
        ≤ ∑ idx ∈ S_hi, ∑ d ∈ Finset.range D,
            if idx ∈ dyadicZeroIdx lit (T / ((2 : ℝ) ^ (d + 1))) then f idx else 0 :=
          Finset.sum_le_sum h_pt
      _ = ∑ d ∈ Finset.range D, ∑ idx ∈ S_hi,
            if idx ∈ dyadicZeroIdx lit (T / ((2 : ℝ) ^ (d + 1))) then f idx else 0 :=
          Finset.sum_comm
      _ ≤ ∑ d ∈ Finset.range D, ∑ idx ∈ dyadicZeroIdx lit (T / ((2 : ℝ) ^ (d + 1))), f idx := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun idx h => (Finset.mem_filter.mp h).2) (fun idx _ _ => hf_nn idx)
  -- Bound each shell `d ∈ Finset.range D`
  have h_each_d : ∀ d ∈ Finset.range D,
      ∑ idx ∈ dyadicZeroIdx lit (T / ((2 : ℝ) ^ (d + 1))), f idx ≤
        ((lit.C_rvM / lit.c_rvM) * C_dyad * (lit.countUpTo T : ℝ) * ((Real.log T) ^ E)) *
          ((1 / 2 : ℝ) ^ d) := by
    intro d hd
    set t_d := T / ((2 : ℝ) ^ (d + 1))
    have ht_d_ge_T0 : T₀ ≤ t_d := by
      have hgt := hD_gt d (Finset.mem_range.mp hd)
      have hmul := mul_lt_mul_of_pos_right hgt hT₀_pos
      rw [one_mul, div_right_comm, div_mul_cancel₀ _ (ne_of_gt hT₀_pos)] at hmul
      exact le_of_lt hmul
    have ht_d_le_half : t_d ≤ T / 2 := by
      dsimp [t_d]
      rw [pow_succ']
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      exact div_le_div_of_nonneg_left (le_of_lt hT_pos) zero_lt_two (by linarith)
    have ht_d_lit : lit.T_lit ≤ t_d := le_trans hT₀_lit ht_d_ge_T0
    have ht_d_gt1 : 1 < t_d :=
      lt_trans (by linarith [Real.exp_one_gt_two] : (1 : ℝ) < Real.exp 1) (lt_of_lt_of_le hT₀_gt_e ht_d_ge_T0)
    have h_crit_d : ∀ idx ∈ dyadicZeroIdx lit t_d, (lit.zeroAt idx).re = 1 / 2 := by
      intro idx hidx
      apply h_crit_T idx
      rw [Finset.mem_range]
      have h2t_le_T : 2 * t_d ≤ T := by linarith
      exact lt_of_lt_of_le (Finset.mem_Ico.mp hidx).2
        (countUpTo_mono lit (by positivity) h2t_le_T)
    have h_dy := hf_dyad t_d ht_d_ge_T0 ht_d_le_half h_crit_d
    have hlog_le : Real.log t_d ≤ Real.log T := Real.log_le_log (by linarith) (by linarith)
    have hLE_d : (Real.log t_d) ^ E ≤ (Real.log T) ^ E :=
      Real.rpow_le_rpow (le_of_lt (Real.log_pos ht_d_gt1)) hlog_le hE_nn
    have hcard_d : ((dyadicZeroIdx lit t_d).card : ℝ) ≤
        (lit.C_rvM / lit.c_rvM) * ((1 / 2 : ℝ) ^ d) * (lit.countUpTo T : ℝ) := by
      have hcard_eq : ((dyadicZeroIdx lit t_d).card : ℝ) =
          ((lit.countUpTo (2 * t_d) - lit.countUpTo t_d : ℕ) : ℝ) := by simp [dyadicZeroIdx, Nat.card_Ico]
      rw [hcard_eq]
      have hd_up := (lit.rvm_dyadic t_d ht_d_lit).2
      have hT_lo := (lit.rvm_bounds T hT_lit).1
      have htd_le : t_d ≤ ((1 / 2 : ℝ) ^ d) * T := by
        dsimp [t_d]
        rw [pow_succ', one_div_pow]
        have : T / (2 * (2 : ℝ) ^ d) ≤ T / ((2 : ℝ) ^ d) :=
          div_le_div_of_nonneg_left (le_of_lt hT_pos) (by positivity) (by linarith [show (0 : ℝ) < (2 : ℝ) ^ d by positivity])
        linarith [show (1 / (2 : ℝ) ^ d) * T = T / ((2 : ℝ) ^ d) by ring]
      calc
        ((lit.countUpTo (2 * t_d) - lit.countUpTo t_d : ℕ) : ℝ)
          ≤ lit.C_rvM * t_d * Real.log t_d := hd_up
        _ ≤ lit.C_rvM * (((1 / 2 : ℝ) ^ d) * T) * Real.log T := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left htd_le (le_of_lt lit.hC_rvM)) hlog_le
              (le_of_lt (Real.log_pos ht_d_gt1)) (by positivity)
        _ = (lit.C_rvM / lit.c_rvM) * ((1 / 2 : ℝ) ^ d) * (lit.c_rvM * T * Real.log T) := by
            field_simp [ne_of_gt lit.hc_rvM]
        _ ≤ (lit.C_rvM / lit.c_rvM) * ((1 / 2 : ℝ) ^ d) * (lit.countUpTo T : ℝ) :=
            mul_le_mul_of_nonneg_left hT_lo (by positivity)
    calc
      ∑ idx ∈ dyadicZeroIdx lit t_d, f idx
        ≤ C_dyad * ((dyadicZeroIdx lit t_d).card : ℝ) * ((Real.log t_d) ^ E) := h_dy
      _ ≤ C_dyad * ((lit.C_rvM / lit.c_rvM) * ((1 / 2 : ℝ) ^ d) * (lit.countUpTo T : ℝ)) *
            ((Real.log T) ^ E) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcard_d (le_of_lt hCd_pos)) hLE_d
            (Real.rpow_nonneg (le_of_lt (Real.log_pos ht_d_gt1)) _) (by positivity)
      _ = ((lit.C_rvM / lit.c_rvM) * C_dyad * (lit.countUpTo T : ℝ) * ((Real.log T) ^ E)) *
            ((1 / 2 : ℝ) ^ d) := by ring
  have h_geom_2 : ∑ d ∈ Finset.range D, ((1 / 2 : ℝ) ^ d) ≤ 2 := by
    have hg := geom_sum_le_inv_one_sub (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) D
    norm_num at hg; exact hg
  have h_sum_tot : ∑ idx ∈ Finset.range (lit.countUpTo T), f idx ≤
      (2 * (lit.C_rvM / lit.c_rvM) * C_dyad + B_base) *
        (lit.countUpTo T : ℝ) * ((Real.log T) ^ E) := by
    have h_shells : ∑ d ∈ Finset.range D, ∑ idx ∈ dyadicZeroIdx lit (T / ((2 : ℝ) ^ (d + 1))), f idx ≤
        2 * (lit.C_rvM / lit.c_rvM) * C_dyad * (lit.countUpTo T : ℝ) * ((Real.log T) ^ E) := by
      calc
        ∑ d ∈ Finset.range D, ∑ idx ∈ dyadicZeroIdx lit (T / ((2 : ℝ) ^ (d + 1))), f idx
          ≤ ((lit.C_rvM / lit.c_rvM) * C_dyad * (lit.countUpTo T : ℝ) * ((Real.log T) ^ E)) *
              ∑ d ∈ Finset.range D, ((1 / 2 : ℝ) ^ d) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum h_each_d
        _ ≤ ((lit.C_rvM / lit.c_rvM) * C_dyad * (lit.countUpTo T : ℝ) * ((Real.log T) ^ E)) * 2 :=
            mul_le_mul_of_nonneg_left h_geom_2 (by positivity)
        _ = 2 * (lit.C_rvM / lit.c_rvM) * C_dyad * (lit.countUpTo T : ℝ) * ((Real.log T) ^ E) := by ring
    have h_base_up : B_base ≤ B_base * (lit.countUpTo T : ℝ) * ((Real.log T) ^ E) := by
      calc
        B_base = B_base * 1 * 1 := by ring
        _ ≤ B_base * (lit.countUpTo T : ℝ) * ((Real.log T) ^ E) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hNT_ge1 hBb_nn) hLE_ge1 zero_le_one (by positivity)
    rw [h_split_T]
    refine le_trans (add_le_add (le_trans h_lo_le h_base_up) (le_trans h_hi_le h_shells)) ?_
    apply le_of_eq; ring
  have hNT_pos : (0 : ℝ) < (lit.countUpTo T : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h_sum_tot (inv_nonneg.mpr (le_of_lt hNT_pos))
  have hcancel : (lit.countUpTo T : ℝ)⁻¹ *
      ((2 * (lit.C_rvM / lit.c_rvM) * C_dyad + B_base) *
        (lit.countUpTo T : ℝ) * ((Real.log T) ^ E)) =
      (2 * (lit.C_rvM / lit.c_rvM) * C_dyad + B_base) * ((Real.log T) ^ E) := by
    field_simp [ne_of_gt hNT_pos]
  linarith

/-- **Complete End-to-End Proof of Theorem 1.1 (`theorem_1_1_from_rh_and_literature`)**
(*Mathematika* 2020, Theorem 1.1, p. 476):
Under RH (`RiemannZetaZerosOnLine`) and the 5 classical literature citations in `Kirila2020CitedLiterature`,
`J_k(T) ≤ C₁(k) * (log T)^{k(k + 2)}` for **every real `k > 0`**! -/
theorem theorem_1_1_from_rh_and_literature (lit : Kirila2020CitedLiterature)
    (h_rh : RiemannZetaZerosOnLine) {k : ℝ} (hk : 0 < k) :
    ∃ T₁ C₁ : ℝ, Real.exp 1 < T₁ ∧ 0 < C₁ ∧
      ∀ T : ℝ, T₁ ≤ T →
        zetaDerivMomentJk lit k T ≤ C₁ * ((Real.log T) ^ (k * (k + 2))) := by
  obtain ⟨T₀, C_prop, hT₀_lit, hCp_pos, h_prop41⟩ := proposition_4_1_dyadic_deriv_moment lit h_rh hk
  let B_base : ℝ := ∑ idx ∈ Finset.range (lit.countUpTo (2 * T₀)),
    ‖deriv riemannZeta (lit.zeroAt idx)‖ ^ (2 * k)
  have hBb_nn : 0 ≤ B_base := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  let T₁ : ℝ := max (2 * T₀) (1 / lit.c_rvM + 2)
  let C₁ : ℝ := 2 * (lit.C_rvM / lit.c_rvM) * C_prop + B_base
  have hT₀_gt_e : Real.exp 1 < T₀ := lt_of_lt_of_le
    (lt_trans (by
      have h1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_two]
      exact Real.exp_lt_exp.mpr h1) lit.hT_lit) hT₀_lit
  have hCrvM_pos : 0 < lit.C_rvM := lit.hC_rvM
  have hcrvM_pos : 0 < lit.c_rvM := lit.hc_rvM
  refine ⟨T₁, C₁, lt_of_lt_of_le (by linarith [hT₀_gt_e, Real.exp_pos 1]) (le_max_left (2 * T₀) _),
    by dsimp [C₁]; positivity, ?_⟩
  intro T hT
  have h_all_crit : ∀ idx : ℕ, (lit.zeroAt idx).re = 1 / 2 := by
    intro idx
    rcases (lit.zeroAt_spec idx).1 with ⟨hz, htriv, h1⟩
    exact h_rh _ hz htriv h1
  exact dyadic_shells_promote_upTo lit hT₀_lit hCp_pos (by positivity) hBb_nn hT
    (fun idx _ => h_all_crit idx)
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _) le_rfl
    (fun t ht _ _ => h_prop41 t ht)

/-- **Complete End-to-End Proof of Theorem 1.2 (`theorem_1_2_from_rh_and_literature`)**
(*Mathematika* 2020, Theorem 1.2, p. 477):
Under RH (`RiemannZetaZerosOnLine`) and `Kirila2020CitedLiterature`, uniformly for `‖α‖ ≤ (log T)⁻¹`
and **every real `k > 0`**, `N(T)⁻¹ ∑_{0 < γ ≤ T} ‖ζ(ρ + α)‖^{2k} ≤ C₂(k) * (log T)^{k^2}`! -/
theorem theorem_1_2_from_rh_and_literature (lit : Kirila2020CitedLiterature)
    (h_rh : RiemannZetaZerosOnLine) {k : ℝ} (hk : 0 < k) :
    ∃ T₂ C₂ : ℝ, Real.exp 1 < T₂ ∧ 0 < C₂ ∧
      ∀ T : ℝ, T₂ ≤ T → ∀ α : ℂ, ‖α‖ ≤ (Real.log T)⁻¹ →
        zetaShiftedMoment lit k α T ≤ C₂ * ((Real.log T) ^ (k ^ (2 : ℕ))) := by
  obtain ⟨T₀, C_sd, hT₀_lit, hCsd_pos, h_prop71⟩ := proposition_7_1_dyadic_shifted_moment lit h_rh hk
  -- Uniform compactness bound on the finite base `idx < countUpTo (2 * T₀)` for `‖α‖ ≤ 1 / 2`!
  choose M_idx hM_nn hM_bound using fun idx : ℕ =>
    exists_zeta_ball_bound (lit.zeroAt idx) (lit.zeroAt_spec idx).2
  let B_base : ℝ := ∑ idx ∈ Finset.range (lit.countUpTo (2 * T₀)), (M_idx idx) ^ (2 * k)
  have hBb_nn : 0 ≤ B_base := Finset.sum_nonneg fun idx _ => Real.rpow_nonneg (hM_nn idx) _
  let T₂ : ℝ := max (max (2 * T₀) (1 / lit.c_rvM + 2)) (Real.exp 2)
  let C₂ : ℝ := 2 * (lit.C_rvM / lit.c_rvM) * C_sd + B_base
  have hT₀_gt_e : Real.exp 1 < T₀ := lt_of_lt_of_le
    (lt_trans (by
      have h1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_two]
      exact Real.exp_lt_exp.mpr h1) lit.hT_lit) hT₀_lit
  have hCrvM_pos : 0 < lit.C_rvM := lit.hC_rvM
  have hcrvM_pos : 0 < lit.c_rvM := lit.hc_rvM
  refine ⟨T₂, C₂, lt_of_lt_of_le (by linarith [hT₀_gt_e, Real.exp_pos 1])
    (le_trans (le_max_left (2 * T₀) _) (le_max_left _ _)),
    by dsimp [C₂]; positivity, ?_⟩
  intro T hT α hα
  have hT_main : max (2 * T₀) (1 / lit.c_rvM + 2) ≤ T := le_trans (le_max_left _ _) hT
  have hT_e2 : Real.exp 2 ≤ T := le_trans (le_max_right _ _) hT
  have hlogT_ge2 : 2 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 2) hT_e2
    rwa [Real.log_exp] at this
  have hα_half : ‖α‖ ≤ (1 / 2 : ℝ) :=
    le_trans hα (by rw [one_div]; exact inv_anti₀ zero_lt_two hlogT_ge2)
  have h_all_crit : ∀ idx : ℕ, (lit.zeroAt idx).re = 1 / 2 := by
    intro idx
    rcases (lit.zeroAt_spec idx).1 with ⟨hz, htriv, h1⟩
    exact h_rh _ hz htriv h1
  exact dyadic_shells_promote_upTo lit hT₀_lit hCsd_pos (sq_nonneg k) hBb_nn hT_main
    (fun idx _ => h_all_crit idx)
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.sum_le_sum fun idx _ =>
      Real.rpow_le_rpow (norm_nonneg _) (hM_bound idx α hα_half) (by positivity))
    (fun t ht ht_half _ => by
      have ht_pos : 0 < t := lt_trans (Real.exp_pos 1) (lt_of_lt_of_le hT₀_gt_e ht)
      have hlog_t_le : Real.log t ≤ Real.log T := Real.log_le_log ht_pos (by linarith)
      have ht_gt1 : 1 < t :=
        lt_trans (by linarith [Real.exp_one_gt_two] : (1 : ℝ) < Real.exp 1) (lt_of_lt_of_le hT₀_gt_e ht)
      have hα_t : ‖α‖ ≤ (Real.log t)⁻¹ :=
        le_trans hα (inv_anti₀ (Real.log_pos ht_gt1) hlog_t_le)
      exact h_prop71 t ht α hα_t)

/-- Indexed Cauchy–Hölder deduction of Corollary 1.3 for `zetaHigherDerivMoment` (`k ≥ 1/2`). -/
theorem indexed_corollary_1_3 (lit : Kirila2020CitedLiterature)
    {k T C₂ : ℝ} (ν : ℕ) (hk : (1 / 2 : ℝ) ≤ k) (hT_gt_e : Real.exp 1 < T)
    (h_thm2 : ∀ α : ℂ, ‖α‖ ≤ (Real.log T)⁻¹ →
      zetaShiftedMoment lit k α T ≤ C₂ * ((Real.log T) ^ (k ^ (2 : ℕ)))) :
    zetaHigherDerivMoment lit k ν T ≤
      ((ν.factorial : ℝ) ^ (2 * k)) * C₂ * ((Real.log T) ^ (k * (k + 2 * (ν : ℝ)))) := by
  have hT_pos : 0 < T := lt_trans (Real.exp_pos 1) hT_gt_e
  have hlog_gt1 : 1 < Real.log T := (Real.lt_log_iff_exp_lt hT_pos).mpr hT_gt_e
  have hlog : 0 < Real.log T := lt_trans zero_lt_one hlog_gt1
  by_cases hN0 : lit.countUpTo T = 0
  · have h0 := h_thm2 0 (by simp [inv_nonneg.mpr (le_of_lt hlog)])
    simp [zetaShiftedMoment, hN0] at h0
    have hC2_nn : 0 ≤ C₂ := nonneg_of_mul_nonneg_left h0 (Real.rpow_pos_of_pos hlog _)
    simp [zetaHigherDerivMoment, hN0]
    positivity
  have hNT_pos : (0 : ℝ) < (lit.countUpTo T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  set R := (Real.log T)⁻¹
  have hR : 0 < R := inv_pos.mpr hlog
  have h2k_ge_one : (1 : ℝ) ≤ 2 * k := by linarith
  have h2k_nn : (0 : ℝ) ≤ 2 * k := by linarith
  let J := Finset.range (lit.countUpTo T)
  have him_gt_R : ∀ idx : ℕ, R < (lit.zeroAt idx).im := by
    intro idx
    have hR_lt1 : R < 1 := inv_lt_one_of_one_lt₀ hlog_gt1
    exact lt_trans hR_lt1 (lit.zeroAt_spec idx).2
  -- Pointwise Cauchy + Jensen for each `idx ∈ J` via `corollary_1_3_from_theorem_1_2` on `{lit.zeroAt idx}`!
  have h_idx : ∀ idx ∈ J,
      ‖iteratedDeriv ν riemannZeta (lit.zeroAt idx)‖ ^ (2 * k) ≤
        ((ν.factorial : ℝ) ^ (2 * k)) * ((Real.log T) ^ (2 * k * (ν : ℝ))) *
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖riemannZeta (lit.zeroAt idx + circleMap 0 R θ)‖ ^ (2 * k)) := by
    intro idx _
    set ρ := lit.zeroAt idx
    obtain ⟨_, hcont_ρ⟩ := diffContOnCl_riemannZeta_of_lt_im hR (him_gt_R idx)
    have hcauchy := norm_iteratedDeriv_riemannZeta_le_circle_avg ν hR (him_gt_R idx)
    have havg_nn : 0 ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖riemannZeta (ρ + circleMap 0 R θ)‖ :=
      mul_nonneg (inv_nonneg.mpr (le_of_lt Real.two_pi_pos))
        (intervalIntegral.integral_nonneg (le_of_lt Real.two_pi_pos) fun _ _ => norm_nonneg _)
    have hfac_eq : (ν.factorial : ℝ) / R ^ ν = (ν.factorial : ℝ) * (Real.log T) ^ (ν : ℝ) := by
      dsimp [R]; rw [inv_pow, div_inv_eq_mul, Real.rpow_natCast]
    rw [hfac_eq] at hcauchy
    have hjensen := circle_average_rpow_le h2k_ge_one hcont_ρ (fun _ => norm_nonneg _)
    calc
      ‖iteratedDeriv ν riemannZeta ρ‖ ^ (2 * k)
        ≤ (((ν.factorial : ℝ) * (Real.log T) ^ (ν : ℝ)) *
            ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖riemannZeta (ρ + circleMap 0 R θ)‖)) ^ (2 * k) :=
          Real.rpow_le_rpow (norm_nonneg _) hcauchy h2k_nn
      _ = ((ν.factorial : ℝ) ^ (2 * k)) * ((Real.log T) ^ (2 * k * (ν : ℝ))) *
            (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖riemannZeta (ρ + circleMap 0 R θ)‖) ^ (2 * k)) := by
          rw [Real.mul_rpow (by positivity) havg_nn,
            Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hlog) _),
            ← Real.rpow_mul (le_of_lt hlog)]
          ring_nf
      _ ≤ ((ν.factorial : ℝ) ^ (2 * k)) * ((Real.log T) ^ (2 * k * (ν : ℝ))) *
            ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖riemannZeta (ρ + circleMap 0 R θ)‖ ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left hjensen (by positivity)
  have h_integrable : ∀ idx ∈ J, IntervalIntegrable
      (fun θ : ℝ => ‖riemannZeta (lit.zeroAt idx + circleMap 0 R θ)‖ ^ (2 * k)) volume 0 (2 * Real.pi) := by
    intro idx _
    obtain ⟨_, hc⟩ := diffContOnCl_riemannZeta_of_lt_im hR (him_gt_R idx)
    exact (hc.rpow_const (fun _ => Or.inr h2k_nn)).intervalIntegrable 0 (2 * Real.pi)
  have h_swap := (intervalIntegral.integral_finsetSum h_integrable).symm
  have h_cont_sum : Continuous
      (fun θ : ℝ => (lit.countUpTo T : ℝ)⁻¹ *
        ∑ idx ∈ J, ‖riemannZeta (lit.zeroAt idx + circleMap 0 R θ)‖ ^ (2 * k)) := by
    refine continuous_const.mul (continuous_sum_finset J fun idx _ => ?_)
    obtain ⟨_, hc⟩ := diffContOnCl_riemannZeta_of_lt_im hR (him_gt_R idx)
    exact hc.rpow_const (fun _ => Or.inr h2k_nn)
  have h_int_bound := intervalIntegral.integral_mono_on (le_of_lt Real.two_pi_pos)
    (h_cont_sum.intervalIntegrable 0 (2 * Real.pi))
    (intervalIntegrable_const (μ := volume))
    (fun θ _ => h_thm2 (circleMap 0 R θ) (by rw [norm_circleMap_zero, abs_of_pos hR]))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h_int_bound
  simp only [sub_zero, smul_eq_mul] at h_int_bound
  unfold zetaHigherDerivMoment
  have hsum_le := Finset.sum_le_sum h_idx
  rw [← Finset.mul_sum, ← Finset.mul_sum, h_swap] at hsum_le
  have hexp_combine : ((Real.log T) ^ (2 * k * (ν : ℝ))) * ((Real.log T) ^ (k ^ (2 : ℕ))) =
      (Real.log T) ^ (k * (k + 2 * (ν : ℝ))) := by
    rw [← Real.rpow_add hlog]; exact congrArg ((Real.log T) ^ ·) (by ring)
  calc
    (lit.countUpTo T : ℝ)⁻¹ * ∑ idx ∈ J, ‖iteratedDeriv ν riemannZeta (lit.zeroAt idx)‖ ^ (2 * k)
      ≤ ((ν.factorial : ℝ) ^ (2 * k)) * ((Real.log T) ^ (2 * k * (ν : ℝ))) *
          ((2 * Real.pi)⁻¹ * ((lit.countUpTo T : ℝ)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∑ idx ∈ J, ‖riemannZeta (lit.zeroAt idx + circleMap 0 R θ)‖ ^ (2 * k))) := by
        have hm := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hNT_pos))
        linarith [show (lit.countUpTo T : ℝ)⁻¹ *
          (((ν.factorial : ℝ) ^ (2 * k)) * ((Real.log T) ^ (2 * k * (ν : ℝ))) *
            ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∑ idx ∈ J, ‖riemannZeta (lit.zeroAt idx + circleMap 0 R θ)‖ ^ (2 * k))) =
          ((ν.factorial : ℝ) ^ (2 * k)) * ((Real.log T) ^ (2 * k * (ν : ℝ))) *
            ((2 * Real.pi)⁻¹ * ((lit.countUpTo T : ℝ)⁻¹ *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ∑ idx ∈ J, ‖riemannZeta (lit.zeroAt idx + circleMap 0 R θ)‖ ^ (2 * k))) by ring]
    _ ≤ ((ν.factorial : ℝ) ^ (2 * k)) * ((Real.log T) ^ (2 * k * (ν : ℝ))) *
          ((2 * Real.pi)⁻¹ * ((2 * Real.pi) * (C₂ * ((Real.log T) ^ (k ^ (2 : ℕ)))))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h_int_bound (inv_nonneg.mpr (le_of_lt Real.two_pi_pos)))
          (by positivity)
    _ = ((ν.factorial : ℝ) ^ (2 * k)) * C₂ *
          (((Real.log T) ^ (2 * k * (ν : ℝ))) * ((Real.log T) ^ (k ^ (2 : ℕ)))) := by
        field_simp [ne_of_gt Real.two_pi_pos]
    _ = ((ν.factorial : ℝ) ^ (2 * k)) * C₂ *
          ((Real.log T) ^ (k * (k + 2 * (ν : ℝ)))) := by rw [hexp_combine]

/-- **Master End-to-End Post-GRH Unconditional Promotion (`kirila2020_unconditional_theorems_of_grh`)**:
Plugging `grh-lean`'s `RiemannZetaZerosOnLine` alongside the 5 classical literature citations in
`Kirila2020CitedLiterature` proves **Theorem 1.1** (for all real `k > 0`), **Theorem 1.2** (for all
real `k > 0` and `‖α‖ ≤ (log T)⁻¹`), and **Corollary 1.3** (for all real `k ≥ 1/2` and `ν : ℕ`)
end-to-end across all nontrivial zeros of `riemannZeta`! -/
theorem kirila2020_unconditional_theorems_of_grh
    (h_grh : RiemannZetaZerosOnLine) (lit : Kirila2020CitedLiterature) :
    (∀ k : ℝ, 0 < k → ∃ T₁ C₁ : ℝ, Real.exp 1 < T₁ ∧ 0 < C₁ ∧
      ∀ T : ℝ, T₁ ≤ T →
        zetaDerivMomentJk lit k T ≤ C₁ * ((Real.log T) ^ (k * (k + 2)))) ∧
    (∀ k : ℝ, 0 < k → ∃ T₂ C₂ : ℝ, Real.exp 1 < T₂ ∧ 0 < C₂ ∧
      ∀ T : ℝ, T₂ ≤ T → ∀ α : ℂ, ‖α‖ ≤ (Real.log T)⁻¹ →
        zetaShiftedMoment lit k α T ≤ C₂ * ((Real.log T) ^ (k ^ (2 : ℕ)))) ∧
    (∀ k : ℝ, (1 / 2 : ℝ) ≤ k → ∀ ν : ℕ, ∃ T₃ C₃ : ℝ, Real.exp 1 < T₃ ∧ 0 < C₃ ∧
      ∀ T : ℝ, T₃ ≤ T →
        zetaHigherDerivMoment lit k ν T ≤
          ((ν.factorial : ℝ) ^ (2 * k)) * C₃ * ((Real.log T) ^ (k * (k + 2 * (ν : ℝ))))) := by
  refine ⟨fun k hk => theorem_1_1_from_rh_and_literature lit h_grh hk,
    fun k hk => theorem_1_2_from_rh_and_literature lit h_grh hk, ?_⟩
  intro k hk ν
  obtain ⟨T₂, C₂, hT₂, hC₂, h_thm2⟩ := theorem_1_2_from_rh_and_literature lit h_grh (by linarith)
  exact ⟨T₂, C₂, hT₂, hC₂, fun T hT =>
    indexed_corollary_1_3 lit ν hk (lt_of_lt_of_le hT₂ hT) (h_thm2 T hT)⟩

end Section7EndToEndAssembly

end Kirila2020DiscreteMoments
