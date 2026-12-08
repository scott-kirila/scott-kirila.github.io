/-
Copyright (c) 2026 Scott Kirila. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Kirila
-/
import Kirila2020.DiscreteMomentsCore
import Kirila2020.Mertens
import Kirila2020.ZetaZeroEnum
import Kirila2020.FunctionalEqChi
import Kirila2020.MilinovichFromSoundararajan
import Kirila2020.ZetaPartialFraction
import Kirila2020.ZeroCountingRvM
import Kirila2020.GonekLandau
import Kirila2020.SoundararajanHarper

/-!
# Complete Assumption-Free Lean 4 Formalization of Kirila (2020, *Mathematika*)

This top-level module assembles all nine formalization modules of

> **Scott Kirila**, *"An upper bound for discrete moments of the derivative of the Riemann
> zeta-function"*, **Mathematika** **66**:2 (2020), pp. 475–497 (`arXiv:1804.08826`,
> DOI: `10.1112/mtk.12008`),

into **complete, assumption-free (`0 sorry`, `0` custom axioms) theorems** on top of Mathlib
`v4.36.0`'s `riemannZeta` and `RiemannHypothesis`:

1. **`kirila2020CitedLiteratureImpl : Kirila2020CitedLiterature`** — unconditional construction of
   all five classical analytic-number-theory prerequisites cited by Kirila (2020) directly from
   Mathlib `v4.36.0`:
   - Mertens' first and second theorems (`Kirila2020.Mertens`);
   - Multiplicity-counted nontrivial zero enumeration & Riemann–von Mangoldt asymptotic
     `N(T) = (T / 2π) log(T / 2πe) + O(log T)` (`Kirila2020.ZetaZeroEnum`,
     `Kirila2020.ZetaPartialFraction`, `Kirila2020.ZeroCountingRvM`);
   - Gonek–Landau explicit-formula Lemma 5.1 (`Kirila2020.GonekLandau`);
   - Soundararajan (2009) Hadamard + Fejér–Perron + Gaussian kernel log-derivative bounds and
     Harper (2013) shifted `log ‖ζ(1/2 + iγ + α)‖` inequality (`Kirila2020.SoundararajanHarper`);
   - Functional-equation `χ`-factor reflection via Gauss's digamma series and Milinovich (2010)
     positive-integer moments via Soundararajan's level-set method (`Kirila2020.FunctionalEqChi`,
     `Kirila2020.MilinovichFromSoundararajan`).
2. **`theorem_1_1_of_rh`** (*Mathematika* 2020, Theorem 1.1):
   Assuming `RiemannHypothesis`, for every real `k > 0`,
   `J_k(T) := N(T)⁻¹ ∑_{0 < γ ≤ T} ‖ζ'(ρ)‖^{2k} ≪_k (log T)^{k(k+2)}`.
3. **`theorem_1_2_of_rh`** (*Mathematika* 2020, Theorem 1.2):
   Assuming `RiemannHypothesis`, for every real `k > 0` and uniformly for all `α ∈ ℂ` with
   `‖α‖ ≤ (log T)⁻¹`,
   `N(T)⁻¹ ∑_{0 < γ ≤ T} ‖ζ(ρ + α)‖^{2k} ≪_k (log T)^{k^2}`.
4. **`corollary_1_3_of_rh`** (*Mathematika* 2020, Corollary 1.3):
   Assuming `RiemannHypothesis`, for every real `k ≥ 1/2` and integer order `ν : ℕ`,
   `N(T)⁻¹ ∑_{0 < γ ≤ T} ‖ζ^{(ν)}(ρ)‖^{2k} ≪_{k, ν} (log T)^{k(k + 2ν)}`.
5. **`kirila2020_of_riemannHypothesis`** — combined master theorem parameterized **solely** over
   Mathlib's `_root_.RiemannHypothesis`, depending exclusively on Lean's three standard foundational
   axioms (`[propext, Classical.choice, Quot.sound]`).
-/

noncomputable section

namespace Kirila2020DiscreteMoments

/-- Exact definitional equivalence between `RiemannZetaZerosOnLine` and Mathlib's
`_root_.RiemannHypothesis`. -/
theorem riemannZetaZerosOnLine_iff_riemannHypothesis :
    RiemannZetaZerosOnLine ↔ _root_.RiemannHypothesis :=
  Iff.rfl

/-- Unconditional Meissel–Mertens constant `M₀` extracted from `mertens_second_theorem`. -/
def mertensConstM0 : ℝ :=
  Classical.choose mertens_second_theorem

/-- Unconditional Mertens remainder constant `C_M ≥ 0` extracted from `mertens_second_theorem`. -/
def mertensConstCM : ℝ :=
  Classical.choose (Classical.choose_spec mertens_second_theorem)

theorem mertensConstCM_nonneg : 0 ≤ mertensConstCM :=
  (Classical.choose_spec (Classical.choose_spec mertens_second_theorem)).1

theorem mertens_second_unconditional :
    ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ primeSetUpTo x, (1 / (p : ℝ))) - (Real.log (Real.log x) + mertensConstM0)| ≤
        mertensConstCM / Real.log x :=
  (Classical.choose_spec (Classical.choose_spec mertens_second_theorem)).2

private lemma exp_exp_one_lt_exp_2000 : Real.exp (Real.exp 1) < Real.exp 2000 :=
  Real.exp_lt_exp.mpr (lt_trans Real.exp_one_lt_d9 (by norm_num))

/-- **Unconditional Realization of All Classical Literature Inputs (`kirila2020CitedLiteratureImpl`)**:
Constructs `Kirila2020CitedLiterature` directly from Mathlib `v4.36.0` with `0` assumptions and
`0` custom axioms. -/
def kirila2020CitedLiteratureImpl : Kirila2020CitedLiterature where
  zeroAt := zetaZeroAt
  countUpTo := zetaCountUpTo
  T_lit := Real.exp 2000
  c_rvM := 1 / (4 * Real.pi)
  C_rvM := 2 / Real.pi
  M₀ := mertensConstM0
  C_M := mertensConstCM
  C_landau := gonekLandauConst
  C_had := 50
  C_lem1 := 150
  C_harper := 200
  C_chi := Real.exp 18
  C_mil := milinovichConst (Real.exp 2000) mertensConstM0 mertensConstCM
    gonekLandauConst (1 / (4 * Real.pi)) 50 150 200 (Real.exp 18)
  E_mil := milinovichExp
  hT_lit := exp_exp_one_lt_exp_2000
  hc_rvM := by positivity
  hC_rvM := by positivity
  hC_M := mertensConstCM_nonneg
  hC_landau := gonekLandauConst_nonneg
  hC_had := by norm_num
  hC_lem1 := by norm_num
  hC_harper := by norm_num
  hC_chi := Real.one_le_exp (by norm_num)
  hC_mil := one_le_milinovichConst (Real.exp 2000) mertensConstM0 mertensConstCM
    gonekLandauConst (1 / (4 * Real.pi))
    (by norm_num) (by norm_num) (by norm_num) (Real.one_le_exp (by norm_num))
  hE_mil := milinovichExp_nonneg
  zeroAt_spec := zetaZeroAt_spec
  countUpTo_iff := zetaCountUpTo_iff
  rvm_bounds := fun _ hT => rvm_bounds_thm hT
  rvm_dyadic := fun _ hT => rvm_dyadic_thm hT
  mertens_second := mertens_second_unconditional
  landau_dyadic := fun h_rh _ hT a b hb hba => gonek_landau_dyadic h_rh hT a b hb hba
  soundararajan_deriv_inputs := soundararajan_deriv_inputs_thm
  harper_shifted_inputs := harper_shifted_inputs_thm
  zeta_functional_eq_symm := fun _ hT _ hγ1 hγ2 _ hα_norm hα_re =>
    zeta_functional_eq_symm_thm (le_trans (le_of_lt exp_exp_one_lt_exp_2000) hT)
      hγ1 hγ2 hα_norm hα_re
  milinovich_deriv_nat :=
    milinovich_deriv_from_soundararajan
      exp_exp_one_lt_exp_2000
      (by positivity)
      mertensConstCM_nonneg
      gonekLandauConst_nonneg
      (by norm_num) (by norm_num) (by norm_num)
      (Real.one_le_exp (by norm_num))
      (fun idx => (zetaZeroAt_spec idx).1)
      (fun _ hT => (rvm_dyadic_thm hT).1)
      mertens_second_unconditional
      (fun h_rh _ hT a b hb hba => gonek_landau_dyadic h_rh hT a b hb hba)
      soundararajan_deriv_inputs_thm
  milinovich_shifted_nat :=
    milinovich_shifted_from_harper
      exp_exp_one_lt_exp_2000
      (by positivity)
      mertensConstCM_nonneg
      gonekLandauConst_nonneg
      (by norm_num) (by norm_num) (by norm_num)
      (Real.one_le_exp (by norm_num))
      (fun idx => (zetaZeroAt_spec idx).1)
      zetaCountUpTo_iff
      (fun _ hT => (rvm_dyadic_thm hT).1)
      mertens_second_unconditional
      (fun h_rh _ hT a b hb hba => gonek_landau_dyadic h_rh hT a b hb hba)
      harper_shifted_inputs_thm
      (fun _ hT _ hγ1 hγ2 _ hα_norm hα_re =>
        zeta_functional_eq_symm_thm (le_trans (le_of_lt exp_exp_one_lt_exp_2000) hT)
          hγ1 hγ2 hα_norm hα_re)

/-! ### Top-Level Statements Directly Over `riemannZeta`, `zetaZeroSetUpTo`, and `RiemannHypothesis` -/

/-- Equivalence between the ordinate-indexed sum over `Finset.range (zetaCountUpTo T)` and the
multiplicity-weighted finite sum over `ρ ∈ zetaZeroSetUpTo T` for `T > 0`. -/
theorem sum_zetaZeroAt_eq_mult_sum {T : ℝ} (hT : 0 < T) (f : ℂ → ℝ) :
    ∑ idx ∈ Finset.range (zetaCountUpTo T), f (zetaZeroAt idx) =
      ∑ ρ ∈ zetaZeroSetUpTo T, (zetaZeroMult ρ : ℝ) * f ρ := by
  rw [sum_range_zetaZeroAt_eq hT f]
  simp only [nsmul_eq_mul]

/-- **Kirila (2020), Theorem 1.1** (*Mathematika* **66**:2, p. 476):
Assuming Mathlib's `RiemannHypothesis`, for every real `k > 0` there exist `T₁ > e` and `C₁ > 0`
such that for all `T ≥ T₁`, the multiplicity-counted normalized `2k`-th discrete moment of `ζ'(ρ)`
satisfies
`N(T)⁻¹ ∑_{0 < Im(ρ) ≤ T} mult(ρ) ‖ζ'(ρ)‖^{2k} ≤ C₁ (log T)^{k(k + 2)}`. -/
theorem theorem_1_1_of_rh (h_rh : _root_.RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    ∃ T₁ C₁ : ℝ, Real.exp 1 < T₁ ∧ 0 < C₁ ∧
      ∀ T : ℝ, T₁ ≤ T →
        (zetaCountUpTo T : ℝ)⁻¹ *
          (∑ ρ ∈ zetaZeroSetUpTo T, (zetaZeroMult ρ : ℝ) * (‖deriv riemannZeta ρ‖ ^ (2 * k))) ≤
          C₁ * ((Real.log T) ^ (k * (k + 2))) := by
  obtain ⟨T₁, C₁, hT₁, hC₁, h_bound⟩ :=
    theorem_1_1_from_rh_and_literature kirila2020CitedLiteratureImpl h_rh hk
  refine ⟨T₁, C₁, hT₁, hC₁, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_trans (Real.exp_pos 1) (lt_of_lt_of_le hT₁ hT)
  have hb := h_bound T hT
  unfold zetaDerivMomentJk kirila2020CitedLiteratureImpl at hb
  dsimp only at hb
  rw [← sum_zetaZeroAt_eq_mult_sum hT_pos (fun ρ => ‖deriv riemannZeta ρ‖ ^ (2 * k))]
  exact hb

/-- **Kirila (2020), Theorem 1.2** (*Mathematika* **66**:2, p. 477):
Assuming Mathlib's `RiemannHypothesis`, for every real `k > 0` there exist `T₂ > e` and `C₂ > 0`
such that for all `T ≥ T₂` and all shifts `α ∈ ℂ` with `‖α‖ ≤ (log T)⁻¹`,
`N(T)⁻¹ ∑_{0 < Im(ρ) ≤ T} mult(ρ) ‖ζ(ρ + α)‖^{2k} ≤ C₂ (log T)^{k^2}`. -/
theorem theorem_1_2_of_rh (h_rh : _root_.RiemannHypothesis) {k : ℝ} (hk : 0 < k) :
    ∃ T₂ C₂ : ℝ, Real.exp 1 < T₂ ∧ 0 < C₂ ∧
      ∀ T : ℝ, T₂ ≤ T → ∀ α : ℂ, ‖α‖ ≤ (Real.log T)⁻¹ →
        (zetaCountUpTo T : ℝ)⁻¹ *
          (∑ ρ ∈ zetaZeroSetUpTo T, (zetaZeroMult ρ : ℝ) * (‖riemannZeta (ρ + α)‖ ^ (2 * k))) ≤
          C₂ * ((Real.log T) ^ (k ^ (2 : ℕ))) := by
  obtain ⟨T₂, C₂, hT₂, hC₂, h_bound⟩ :=
    theorem_1_2_from_rh_and_literature kirila2020CitedLiteratureImpl h_rh hk
  refine ⟨T₂, C₂, hT₂, hC₂, fun T hT α hα => ?_⟩
  have hT_pos : 0 < T := lt_trans (Real.exp_pos 1) (lt_of_lt_of_le hT₂ hT)
  have hb := h_bound T hT α hα
  unfold zetaShiftedMoment kirila2020CitedLiteratureImpl at hb
  dsimp only at hb
  rw [← sum_zetaZeroAt_eq_mult_sum hT_pos (fun ρ => ‖riemannZeta (ρ + α)‖ ^ (2 * k))]
  exact hb

/-- **Kirila (2020), Corollary 1.3** (*Mathematika* **66**:2, p. 477):
Assuming Mathlib's `RiemannHypothesis`, for every real `k ≥ 1/2` and derivative order `ν : ℕ`
there exist `T₃ > e` and `C₃ > 0` such that for all `T ≥ T₃`,
`N(T)⁻¹ ∑_{0 < Im(ρ) ≤ T} mult(ρ) ‖ζ^{(ν)}(ρ)‖^{2k} ≤ (ν!)^{2k} C₃ (log T)^{k(k + 2ν)}`. -/
theorem corollary_1_3_of_rh (h_rh : _root_.RiemannHypothesis)
    {k : ℝ} (hk : (1 / 2 : ℝ) ≤ k) (ν : ℕ) :
    ∃ T₃ C₃ : ℝ, Real.exp 1 < T₃ ∧ 0 < C₃ ∧
      ∀ T : ℝ, T₃ ≤ T →
        (zetaCountUpTo T : ℝ)⁻¹ *
          (∑ ρ ∈ zetaZeroSetUpTo T,
            (zetaZeroMult ρ : ℝ) * (‖iteratedDeriv ν riemannZeta ρ‖ ^ (2 * k))) ≤
          ((ν.factorial : ℝ) ^ (2 * k)) * C₃ * ((Real.log T) ^ (k * (k + 2 * (ν : ℝ)))) := by
  obtain ⟨_, _, h_cor⟩ :=
    kirila2020_unconditional_theorems_of_grh h_rh kirila2020CitedLiteratureImpl
  obtain ⟨T₃, C₃, hT₃, hC₃, h_bound⟩ := h_cor k hk ν
  refine ⟨T₃, C₃, hT₃, hC₃, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_trans (Real.exp_pos 1) (lt_of_lt_of_le hT₃ hT)
  have hb := h_bound T hT
  unfold zetaHigherDerivMoment kirila2020CitedLiteratureImpl at hb
  dsimp only at hb
  rw [← sum_zetaZeroAt_eq_mult_sum hT_pos (fun ρ => ‖iteratedDeriv ν riemannZeta ρ‖ ^ (2 * k))]
  exact hb

/-- **Master End-to-End Formalization of Kirila (2020, *Mathematika* 66:2, pp. 475–497)**:
Assuming **only** Mathlib's `_root_.RiemannHypothesis`, proves **Theorem 1.1** (`∀ k > 0`),
**Theorem 1.2** (`∀ k > 0`, uniformly in `‖α‖ ≤ (log T)⁻¹`), and **Corollary 1.3**
(`∀ k ≥ 1/2`, `∀ ν : ℕ`) across all nontrivial zeros of `riemannZeta` counted with multiplicity,
with zero unproved classical prerequisites and zero custom axioms. -/
theorem kirila2020_of_riemannHypothesis (h_rh : _root_.RiemannHypothesis) :
    (∀ k : ℝ, 0 < k → ∃ T₁ C₁ : ℝ, Real.exp 1 < T₁ ∧ 0 < C₁ ∧
      ∀ T : ℝ, T₁ ≤ T →
        (zetaCountUpTo T : ℝ)⁻¹ *
          (∑ ρ ∈ zetaZeroSetUpTo T, (zetaZeroMult ρ : ℝ) * (‖deriv riemannZeta ρ‖ ^ (2 * k))) ≤
          C₁ * ((Real.log T) ^ (k * (k + 2)))) ∧
    (∀ k : ℝ, 0 < k → ∃ T₂ C₂ : ℝ, Real.exp 1 < T₂ ∧ 0 < C₂ ∧
      ∀ T : ℝ, T₂ ≤ T → ∀ α : ℂ, ‖α‖ ≤ (Real.log T)⁻¹ →
        (zetaCountUpTo T : ℝ)⁻¹ *
          (∑ ρ ∈ zetaZeroSetUpTo T, (zetaZeroMult ρ : ℝ) * (‖riemannZeta (ρ + α)‖ ^ (2 * k))) ≤
          C₂ * ((Real.log T) ^ (k ^ (2 : ℕ)))) ∧
    (∀ k : ℝ, (1 / 2 : ℝ) ≤ k → ∀ ν : ℕ, ∃ T₃ C₃ : ℝ, Real.exp 1 < T₃ ∧ 0 < C₃ ∧
      ∀ T : ℝ, T₃ ≤ T →
        (zetaCountUpTo T : ℝ)⁻¹ *
          (∑ ρ ∈ zetaZeroSetUpTo T,
            (zetaZeroMult ρ : ℝ) * (‖iteratedDeriv ν riemannZeta ρ‖ ^ (2 * k))) ≤
          ((ν.factorial : ℝ) ^ (2 * k)) * C₃ * ((Real.log T) ^ (k * (k + 2 * (ν : ℝ))))) :=
  ⟨fun _ hk => theorem_1_1_of_rh h_rh hk,
   fun _ hk => theorem_1_2_of_rh h_rh hk,
   fun _ hk ν => corollary_1_3_of_rh h_rh hk ν⟩

end Kirila2020DiscreteMoments
end
