/-
Copyright (c) 2026 Scott Kirila. All rights reserved.
Released under Apache 2.0 license.

# Blaschke–Jensen Zero-Density & Landau Partial-Fraction Expansion for `ζ'/ζ`

This self-contained Lean 4 (`v4.36.0` + Mathlib) module establishes the shared complex-analytic
toolkit powering Stages 2, 3, and 4 (`ZeroCountingRvM`, `GonekLandau`, and `SoundararajanHarper`):
1. Exact global `dslope` zero-peeling (`entire_factor_finset_zeros`) for any entire function.
2. Blaschke–Maximum-Modulus Jensen zero-multiplicity bound (`entire_sum_order_closedBall_le`).
3. Polynomial vertical-strip bound on `riemannZeta₁` across `-8 ≤ s.re ≤ 12, |s.im| ≥ 5` via
   Euler's Gamma reflection at `σ = 1/2` + `FunctionalEqChi` digamma shifting + `riemannZeta_one_sub`,
   and explicit lower bound `1 ≤ ‖riemannZeta₁ (2 + t * I)‖` (`|t| ≥ 15`).
4. Local zero-multiplicity bound `∑_{ρ ∈ zetaZerosBall t} zetaZeroMult ρ ≤ C_loc * log |t|` and
   unit-strip bound `N(t + 2) - N(t - 2) ≤ C_loc * log t`.
5. Blaschke–Borel–Carathéodory partial-fraction expansion (`logDeriv_riemannZeta_sub_sum_zeros_le`):
   `‖(ζ'/ζ)(s) - ∑_{ρ ∈ zetaZerosBall t} mult(ρ) / (s - ρ)‖ ≤ C_pf * log |t|` on `closedBall (2 + it) 5`.
6. Pigeonhole good-ordinate selector (`exists_good_ordinate_in_Icc`) providing `t ∈ [T, T + 1]`
   with uniform horizontal `O((log T)^2)` `ζ'/ζ` bound on `[-1, 5]` and Backlund `O(log T)` integral bound!
-/

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Kirila2020.ZetaZeroEnum
import Kirila2020.FunctionalEqChi

noncomputable section
open scoped Classical ComplexConjugate

namespace Kirila2020DiscreteMoments

section EntireBlaschkeJensen
open Complex Metric Finset Set Real MeasureTheory Filter Topology

/-! ## Part 1: Global `dslope` Zero-Peeling for Entire Functions -/

/-- Iterative `dslope` peeling of an order-`m` zero at `ρ` from an entire function `f`. -/
lemma entire_peel_pow_of_nhds {f q : ℂ → ℂ} {ρ : ℂ} (m : ℕ)
    (hf : Differentiable ℂ f) (hq_cont : ContinuousAt q ρ) (hq_ne : q ρ ≠ 0)
    (heq : f =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ m * q z) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ z : ℂ, f z = (z - ρ) ^ m * h z) ∧ h ρ ≠ 0 := by
  induction m generalizing f with
  | zero =>
    have hfρ : f ρ = (ρ - ρ) ^ 0 * q ρ := heq.eq_of_nhds
    simp only [pow_zero, one_mul] at hfρ
    exact ⟨f, hf, fun z => by simp, hfρ ▸ hq_ne⟩
  | succ m ih =>
    have hfρ : f ρ = 0 := by
      have h0 := heq.eq_of_nhds
      simp [pow_succ'] at h0
      exact h0
    let f₁ : ℂ → ℂ := dslope f ρ
    have hf₁_diff : Differentiable ℂ f₁ := by
      rw [← differentiableOn_univ]
      exact (differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn
    have hf_mul : ∀ z : ℂ, f z = (z - ρ) * f₁ z := by
      intro z
      by_cases hz : z = ρ
      · subst hz; simp [hfρ]
      · dsimp [f₁]
        rw [dslope_of_ne f hz, slope_def_field, hfρ, sub_zero]
        exact (mul_div_cancel₀ _ (sub_ne_zero.mpr hz)).symm
    have hf₁_punct : ∀ᶠ z in 𝓝[≠] ρ, f₁ z = (z - ρ) ^ m * q z := by
      filter_upwards [heq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hne
      have hsub_ne : z - ρ ≠ 0 := sub_ne_zero.mpr hne
      have hmul_eq : (z - ρ) * f₁ z = (z - ρ) * ((z - ρ) ^ m * q z) := by
        rw [← hf_mul z, hz, pow_succ']; ring
      exact mul_left_cancel₀ hsub_ne hmul_eq
    have hf₁_at_ρ : f₁ ρ = (ρ - ρ) ^ m * q ρ := by
      have ht1 : Tendsto f₁ (𝓝[≠] ρ) (𝓝 (f₁ ρ)) :=
        hf₁_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hcont_rhs : ContinuousAt (fun z : ℂ => (z - ρ) ^ m * q z) ρ :=
        ((continuousAt_id.sub continuousAt_const).pow m).mul hq_cont
      have ht2 : Tendsto (fun z : ℂ => (z - ρ) ^ m * q z) (𝓝[≠] ρ) (𝓝 ((ρ - ρ) ^ m * q ρ)) :=
        hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique ht1 (ht2.congr' (hf₁_punct.mono fun z hz => hz.symm))
    have hf₁_nhds : f₁ =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ m * q z := by
      filter_upwards [eventually_nhdsWithin_iff.mp hf₁_punct] with z hz
      by_cases h : z = ρ
      · subst h; exact hf₁_at_ρ
      · exact hz h
    obtain ⟨h, hh_diff, hh_eq, hh_ne⟩ := ih hf₁_diff hf₁_nhds
    refine ⟨h, hh_diff, fun z => ?_, hh_ne⟩
    rw [hf_mul z, hh_eq z, pow_succ']; ring

/-- Single-point exact multiplicity peeling from a non-identically-zero entire function. -/
lemma entire_peel_one_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z₀ : ℂ} (hz₀ : f z₀ ≠ 0) (ρ : ℂ) :
    let m := analyticOrderNatAt f ρ
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
      (∀ z : ℂ, f z = (z - ρ) ^ m * h z) ∧
      h ρ ≠ 0 ∧
      (∀ w : ℂ, w ≠ ρ → (h w = 0 ↔ f w = 0) ∧ analyticOrderNatAt h w = analyticOrderNatAt f w) := by
  intro m
  have han_univ : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hord_ne_top : analyticOrderAt f ρ ≠ ⊤ := by
    intro htop
    have hzero_univ := han_univ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ ρ) (analyticOrderAt_eq_top.mp htop)
    exact hz₀ (hzero_univ (Set.mem_univ z₀))
  have han_ρ : AnalyticAt ℂ f ρ := han_univ ρ (Set.mem_univ ρ)
  obtain ⟨q, hq_an, hq_ne, hq_eq⟩ :=
    (han_ρ.analyticOrderNatAt_eq_iff hord_ne_top).mp (rfl : analyticOrderNatAt f ρ = m)
  have hq_eq' : f =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ m * q z :=
    hq_eq.mono fun z hz => by simpa only [smul_eq_mul] using hz
  obtain ⟨h, hh_diff, hh_eq, hh_ne⟩ :=
    entire_peel_pow_of_nhds m hf hq_an.continuousAt hq_ne hq_eq'
  refine ⟨h, hh_diff, hh_eq, hh_ne, fun w hw => ?_⟩
  have hpow_ne : (w - ρ) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hw)
  constructor
  · rw [hh_eq w]
    exact ⟨fun h0 => by rw [h0, mul_zero], fun h0 => (mul_eq_zero.mp h0).resolve_left hpow_ne⟩
  · have hf_fun : f = (fun z => (z - ρ) ^ m) * h := funext hh_eq
    have hp_an : AnalyticAt ℂ (fun z : ℂ => (z - ρ) ^ m) w :=
      ((analyticAt_id.sub analyticAt_const).pow m)
    have hh_univ : AnalyticOnNhd ℂ h Set.univ := hh_diff.differentiableOn.analyticOnNhd isOpen_univ
    have hh_an : AnalyticAt ℂ h w := hh_univ w trivial
    have ha0 : analyticOrderAt (fun z : ℂ => (z - ρ) ^ m) w = 0 :=
      hp_an.analyticOrderAt_eq_zero.mpr hpow_ne
    have hp_ne_top : analyticOrderAt (fun z : ℂ => (z - ρ) ^ m) w ≠ ⊤ := by simp [ha0]
    have hp_ord0 : analyticOrderNatAt (fun z : ℂ => (z - ρ) ^ m) w = 0 := by
      simp [analyticOrderNatAt, ha0]
    have hh_ne_top : analyticOrderAt h w ≠ ⊤ := by
      intro htop
      have hzero := hh_univ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ w) (analyticOrderAt_eq_top.mp htop)
      exact hh_ne (hzero (Set.mem_univ ρ))
    rw [hf_fun, analyticOrderNatAt_mul hp_an hh_an hp_ne_top hh_ne_top, hp_ord0, zero_add]

/-- **Global Finset Zero-Factorization for Entire Functions (`entire_factor_finset_zeros`)**:
Peels all zeros in any `S : Finset ℂ` with exact multiplicities `analyticOrderNatAt f ρ`,
yielding an entire quotient `h` that is nonvanishing on `S` and preserves zeros outside `S`. -/
theorem entire_factor_finset_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z₀ : ℂ} (hz₀ : f z₀ ≠ 0) (S : Finset ℂ) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
      (∀ z : ℂ, f z = (∏ ρ ∈ S, (z - ρ) ^ (analyticOrderNatAt f ρ)) * h z) ∧
      (∀ ρ ∈ S, h ρ ≠ 0) ∧
      (∀ w ∉ S, (h w = 0 ↔ f w = 0) ∧ analyticOrderNatAt h w = analyticOrderNatAt f w) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨f, hf, fun z => by simp, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => ⟨Iff.rfl, rfl⟩⟩
  | @insert a s ha ih =>
    obtain ⟨h₁, hh₁_diff, hh₁_eq, hh₁_ne, hh₁_out⟩ := ih
    have hex_nz : h₁ a ≠ 0 ∨ ∃ w, h₁ w ≠ 0 := by
      by_cases ha0 : a = z₀
      · subst ha0
        have := (hh₁_out a ha).1.not.mpr hz₀
        exact Or.inl this
      · by_cases hz₀_s : z₀ ∈ s
        · exact Or.inr ⟨z₀, hh₁_ne z₀ hz₀_s⟩
        · exact Or.inr ⟨z₀, (hh₁_out z₀ hz₀_s).1.not.mpr hz₀⟩
    obtain ⟨w₀, hw₀_ne⟩ : ∃ w₀, h₁ w₀ ≠ 0 := by
      rcases hex_nz with h | h
      · exact ⟨a, h⟩
      · exact h
    obtain ⟨h₂, hh₂_diff, hh₂_eq, hh₂_ne_a, hh₂_out⟩ := entire_peel_one_zero hh₁_diff hw₀_ne a
    have hord_a : analyticOrderNatAt h₁ a = analyticOrderNatAt f a := (hh₁_out a ha).2
    refine ⟨h₂, hh₂_diff, fun z => ?_, ?_, ?_⟩
    · rw [Finset.prod_insert ha, hh₁_eq z, hh₂_eq z, hord_a]
      ring
    · intro ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl | hρs
      · exact hh₂_ne_a
      · have hne_a : ρ ≠ a := fun h => ha (h ▸ hρs)
        exact (hh₂_out ρ hne_a).1.not.mpr (hh₁_ne ρ hρs)
    · intro w hw
      have hwa : w ≠ a := fun h => hw (h ▸ Finset.mem_insert_self a s)
      have hws : w ∉ s := fun h => hw (Finset.mem_insert_of_mem h)
      exact ⟨(hh₂_out w hwa).1.trans (hh₁_out w hws).1,
        (hh₂_out w hwa).2.trans (hh₁_out w hws).2⟩

/-! ## Part 2: Blaschke Sphere Identity, Jensen Zero-Count Bound, & Borel–Carathéodory Disk Bound -/

/-- Exact Blaschke sphere norm identity: when `‖z - c‖ = R` (`0 < R`),
`‖((R^2 : ℂ) - conj (ρ - c) * (z - c)) / R‖ = ‖z - ρ‖` for **every** `ρ : ℂ`. -/
lemma norm_blaschke_denom_eq_on_sphere {c ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : z ∈ Metric.sphere c R) :
    ‖(((R ^ (2 : ℕ) : ℝ) : ℂ) - conj (ρ - c) * (z - c)) / (R : ℂ)‖ = ‖z - ρ‖ := by
  let w := z - c
  let a := ρ - c
  have hw_norm : ‖w‖ = R := by simpa [w, dist_eq_norm] using Metric.mem_sphere.mp hz
  have hw_conj : w * conj w = ((R ^ (2 : ℕ) : ℝ) : ℂ) := by
    rw [Complex.mul_conj', hw_norm]; push_cast; rfl
  have halg : ((R ^ (2 : ℕ) : ℝ) : ℂ) - conj (ρ - c) * (z - c) = w * conj (w - a) := by
    change ((R ^ (2 : ℕ) : ℝ) : ℂ) - conj a * w = w * conj (w - a)
    rw [← hw_conj]
    dsimp [w, a]
    simp only [map_sub]
    ring
  have hwa : w - a = z - ρ := by dsimp [w, a]; ring
  rw [halg, norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hR, hw_norm, hwa]
  field_simp [ne_of_gt hR]

/-- **Blaschke–Maximum-Modulus Proof of Jensen's Zero-Multiplicity Bound**:
For any entire `f`, center `c` (`f c ≠ 0`), radii `0 < r < R`, and finite set `S ⊆ closedBall c r`,
`∑_{ρ ∈ S} analyticOrderNatAt f ρ ≤ log(M / ‖f c‖) / log(R / r)` whenever `‖f z‖ ≤ M` on `sphere c R`. -/
theorem entire_sum_order_closedBall_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c : ℂ} (hfc : f c ≠ 0) {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM_bound : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M)
    {S : Finset ℂ} (hS : ∀ ρ ∈ S, ρ ∈ Metric.closedBall c r) :
    ((∑ ρ ∈ S, analyticOrderNatAt f ρ : ℕ) : ℝ) ≤
      Real.log (M / ‖f c‖) / Real.log (R / r) := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨h, hh_diff, hh_eq, _, _⟩ := entire_factor_finset_zeros hf hfc S
  let b : ℂ → ℂ → ℂ := fun ρ z => (((R ^ (2 : ℕ) : ℝ) : ℂ) - conj (ρ - c) * (z - c)) / (R : ℂ)
  let g : ℂ → ℂ := fun z => h z * ∏ ρ ∈ S, (b ρ z) ^ (analyticOrderNatAt f ρ)
  have hg_diff : Differentiable ℂ g := by
    refine hh_diff.mul ?_
    have key : ∀ T : Finset ℂ, Differentiable ℂ (fun z => ∏ ρ ∈ T, (b ρ z) ^ (analyticOrderNatAt f ρ)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        have hb : Differentiable ℂ (b a) := by
          dsimp [b]
          exact ((differentiable_const _).sub
            ((differentiable_id.sub (differentiable_const c)).const_mul _)).div_const _
        exact (hb.pow _).mul ih
    exact key S
  have hg_sphere : ∀ z ∈ Metric.sphere c R, ‖g z‖ ≤ M := by
    intro z hz
    have hnorm_eq : ‖g z‖ = ‖f z‖ := by
      dsimp [g]
      rw [hh_eq z, norm_mul, norm_mul, mul_comm ‖h z‖]
      congr 1
      rw [norm_prod, norm_prod]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [norm_pow, norm_pow, norm_blaschke_denom_eq_on_sphere hR hz]
    rw [hnorm_eq]
    exact hM_bound z hz
  have hg_c_le_M : ‖g c‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball c R)
      Metric.isBounded_ball hg_diff.diffContOnCl
    · intro z hz
      rw [frontier_ball c (ne_of_gt hR)] at hz
      exact hg_sphere z hz
    · rw [closure_ball c (ne_of_gt hR)]
      exact Metric.mem_closedBall_self (le_of_lt hR)
  have hgc_eq : ‖g c‖ = ‖h c‖ * (R ^ (∑ ρ ∈ S, analyticOrderNatAt f ρ)) := by
    dsimp [g, b]
    simp only [sub_self, mul_zero, sub_zero]
    have hR_div : ((R ^ (2 : ℕ) : ℝ) : ℂ) / (R : ℂ) = (R : ℂ) := by
      push_cast; field_simp [ne_of_gt hR]
    simp_rw [hR_div, norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR, Finset.prod_pow_eq_pow_sum]
  have hfc_le : ‖f c‖ * ((R / r) ^ (∑ ρ ∈ S, analyticOrderNatAt f ρ)) ≤ ‖g c‖ := by
    rw [hh_eq c, norm_mul, norm_prod, hgc_eq]
    simp_rw [norm_pow]
    have hprod_r : ∏ ρ ∈ S, ‖c - ρ‖ ^ (analyticOrderNatAt f ρ) ≤
        r ^ (∑ ρ ∈ S, analyticOrderNatAt f ρ) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact prod_le_prod_of_nonneg (fun _ _ => by positivity) fun ρ hρ =>
        pow_le_pow_left₀ (norm_nonneg _)
          (by rw [norm_sub_rev, ← dist_eq_norm]; exact Metric.mem_closedBall.mp (hS ρ hρ)) _
    have hmul1 := mul_le_mul_of_nonneg_left hprod_r (norm_nonneg (h c))
    have hmul2 := mul_le_mul_of_nonneg_right hmul1
      (by positivity : 0 ≤ (R / r) ^ (∑ ρ ∈ S, analyticOrderNatAt f ρ))
    have hr_pow : (r ^ (∑ ρ ∈ S, analyticOrderNatAt f ρ)) *
        ((R / r) ^ (∑ ρ ∈ S, analyticOrderNatAt f ρ)) =
        R ^ (∑ ρ ∈ S, analyticOrderNatAt f ρ) := by
      rw [← mul_pow, mul_div_cancel₀ _ (ne_of_gt hr)]
    calc
      (∏ ρ ∈ S, ‖c - ρ‖ ^ analyticOrderNatAt f ρ) * ‖h c‖ *
          ((R / r) ^ (∑ ρ ∈ S, analyticOrderNatAt f ρ))
        = ‖h c‖ * (∏ ρ ∈ S, ‖c - ρ‖ ^ analyticOrderNatAt f ρ) *
            ((R / r) ^ (∑ ρ ∈ S, analyticOrderNatAt f ρ)) := by ring
      _ ≤ ‖h c‖ * (r ^ (∑ ρ ∈ S, analyticOrderNatAt f ρ)) *
            ((R / r) ^ (∑ ρ ∈ S, analyticOrderNatAt f ρ)) := hmul2
      _ = ‖h c‖ * (R ^ (∑ ρ ∈ S, analyticOrderNatAt f ρ)) := by rw [mul_assoc, hr_pow]
  have hfc_pos : 0 < ‖f c‖ := norm_pos_iff.mpr hfc
  have hpow_le : (R / r) ^ (∑ ρ ∈ S, analyticOrderNatAt f ρ) ≤ M / ‖f c‖ := by
    rw [le_div_iff₀ hfc_pos, mul_comm]
    exact le_trans hfc_le hg_c_le_M
  have hRr_gt1 : 1 < R / r := (one_lt_div hr).mpr hrR
  have hlog_Rr_pos : 0 < Real.log (R / r) := Real.log_pos hRr_gt1
  have hlog := Real.log_le_log (by positivity) hpow_le
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ hlog_Rr_pos).mpr (by linarith)

/-- **Blaschke–Borel–Carathéodory Log-Derivative Bound on Concentric Disks (`8 → 5`)**:
Given an entire `f` (`f c ≠ 0`, `‖f z‖ ≤ M` on `sphere c 8`, `‖f c‖ ≤ M`), if `Z : Finset ℂ` contains
all zeros of `f` in `ball c 8` (and lies in `ball c 8`), then for every `z ∈ closedBall c 5` with
`f z ≠ 0`, `‖logDeriv f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤
(1 / 3) * (∑ ρ ∈ Z, analyticOrderNatAt f ρ) + 12 * (Real.log (M / ‖f c‖) + 1)`. -/
theorem entire_logDeriv_sub_sum_zeros_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c : ℂ} (hfc : f c ≠ 0) {M : ℝ} (hfc_le_M : ‖f c‖ ≤ M)
    (hM_sphere8 : ∀ z ∈ Metric.sphere c 8, ‖f z‖ ≤ M)
    {Z : Finset ℂ} (hZ_in : ∀ ρ ∈ Z, ρ ∈ Metric.ball c 8)
    (hZ_all : ∀ z ∈ Metric.ball c 8, f z = 0 → z ∈ Z) :
    ∀ z ∈ Metric.closedBall c 5, f z ≠ 0 →
      ‖logDeriv f z - ∑ ρ ∈ Z, ((analyticOrderNatAt f ρ : ℂ) / (z - ρ))‖ ≤
        (1 / 3 : ℝ) * ((∑ ρ ∈ Z, analyticOrderNatAt f ρ : ℕ) : ℝ) +
          12 * (Real.log (M / ‖f c‖) + 1) := by
  have hfc_pos : 0 < ‖f c‖ := norm_pos_iff.mpr hfc
  have hM_pos : 0 < M := lt_of_lt_of_le hfc_pos hfc_le_M
  obtain ⟨h, hh_diff, hh_eq, hh_ne_Z, hh_out⟩ := entire_factor_finset_zeros hf hfc Z
  let b : ℂ → ℂ → ℂ := fun ρ z => ((64 : ℂ) - conj (ρ - c) * (z - c)) / (8 : ℂ)
  let g : ℂ → ℂ := fun z => h z * ∏ ρ ∈ Z, (b ρ z) ^ (analyticOrderNatAt f ρ)
  have hb_diff : ∀ ρ : ℂ, Differentiable ℂ (b ρ) := fun ρ => by
    dsimp [b]
    exact ((differentiable_const _).sub
      ((differentiable_id.sub (differentiable_const c)).const_mul _)).div_const _
  have hg_diff : Differentiable ℂ g := by
    refine hh_diff.mul ?_
    have key : ∀ T : Finset ℂ, Differentiable ℂ (fun z => ∏ ρ ∈ T, (b ρ z) ^ (analyticOrderNatAt f ρ)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact ((hb_diff a).pow _).mul ih
    exact key Z
  have hb_ne_ball8 : ∀ ρ ∈ Z, ∀ z ∈ Metric.ball c 8, b ρ z ≠ 0 := by
    intro ρ hρ z hz
    have hρ8 : ‖ρ - c‖ < 8 := by simpa [dist_eq_norm] using Metric.mem_ball.mp (hZ_in ρ hρ)
    have hz8 : ‖z - c‖ < 8 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have hprod_lt : ‖conj (ρ - c) * (z - c)‖ < 64 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg (ρ - c), norm_nonneg (z - c)]
    dsimp [b]
    refine div_ne_zero (sub_ne_zero.mpr fun heq => ?_) (by norm_num)
    have h64 : ‖(64 : ℂ)‖ = 64 := by norm_num
    rw [← heq, h64] at hprod_lt
    linarith
  have hg_ne_ball8 : ∀ z ∈ Metric.ball c 8, g z ≠ 0 := by
    intro z hz
    dsimp [g]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hb_ne_ball8 ρ hρ z hz))
    by_cases hzZ : z ∈ Z
    · exact hh_ne_Z z hzZ
    · exact (hh_out z hzZ).1.not.mpr fun hfz0 => hzZ (hZ_all z hz hfz0)
  have hg_le_M : ∀ z ∈ Metric.closedBall c 8, ‖g z‖ ≤ M := by
    intro z hz
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball c 8)
      Metric.isBounded_ball hg_diff.diffContOnCl
    · intro w hw
      rw [frontier_ball c (by norm_num : (8 : ℝ) ≠ 0)] at hw
      have hnorm_eq : ‖g w‖ = ‖f w‖ := by
        dsimp [g]
        rw [hh_eq w, norm_mul, norm_mul, mul_comm ‖h w‖]
        congr 1; rw [norm_prod, norm_prod]
        refine Finset.prod_congr rfl fun ρ _ => ?_
        have hb_eq : b ρ w =
            ((((8 : ℝ) ^ (2 : ℕ) : ℝ) : ℂ) - conj (ρ - c) * (w - c)) / ((8 : ℝ) : ℂ) := by
          dsimp [b]; norm_num
        rw [norm_pow, norm_pow, hb_eq, norm_blaschke_denom_eq_on_sphere (by norm_num : (0 : ℝ) < 8) hw]
      rw [hnorm_eq]
      exact hM_sphere8 w hw
    · rwa [closure_ball c (by norm_num : (8 : ℝ) ≠ 0)]
  have hb_c : ∀ ρ : ℂ, b ρ c = 8 := fun ρ => by dsimp [b]; norm_num
  have hfc_le_gc : ‖f c‖ ≤ ‖g c‖ := by
    dsimp [g]
    simp_rw [hb_c]
    rw [hh_eq c, norm_mul, norm_mul, mul_comm _ ‖h c‖, norm_prod, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg (h c))
    exact prod_le_prod_of_nonneg (fun _ _ => by positivity) fun ρ hρ => by
      rw [norm_pow, norm_pow, Complex.norm_ofNat]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [norm_sub_rev]
      exact le_of_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp (hZ_in ρ hρ))
  -- Analytic logarithm `L` of `g` on `ball c 8` via `DifferentiableOn.isExactOn_ball`!
  have hld_diff : DifferentiableOn ℂ (logDeriv g) (Metric.ball c 8) := by
    have heq_ld : Set.EqOn (fun z => deriv g z / g z) (logDeriv g) (Metric.ball c 8) :=
      fun _ _ => rfl
    exact (DifferentiableOn.fun_div hg_diff.deriv.differentiableOn hg_diff.differentiableOn
      hg_ne_ball8).congr heq_ld
  obtain ⟨L, hLc, hL_deriv⟩ := hld_diff.isExactOn_ball.with_val_at c 0
  have hL_exp : ∀ z ∈ Metric.ball c 8, g z * Complex.exp (-L z) = g c := by
    intro z hz
    let seg : ℝ → ℂ := fun t => c + (t : ℂ) * (z - c)
    have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ Metric.ball c 8 := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp [seg]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hz8 : ‖z - c‖ < 8 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      nlinarith [norm_nonneg (z - c), ht.2]
    let Φ : ℝ → ℂ := fun t => g (seg t) * Complex.exp (-L (seg t))
    have hΦ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Φ 0 t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hmem := hseg_mem t ht
      have hseg_d : HasDerivAt seg (z - c) t := by
        dsimp [seg]
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - c)).const_add c
      have hg_d : HasDerivAt (fun u : ℝ => g (seg u)) (deriv g (seg t) * (z - c)) t :=
        (hg_diff (seg t)).hasDerivAt.comp t hseg_d
      have hL_d : HasDerivAt (fun u : ℝ => L (seg u)) (logDeriv g (seg t) * (z - c)) t :=
        (hL_deriv (seg t) hmem).comp t hseg_d
      have hexp_d : HasDerivAt (fun u : ℝ => Complex.exp (-L (seg u)))
          (Complex.exp (-L (seg t)) * (-(logDeriv g (seg t) * (z - c)))) t :=
        hL_d.neg.cexp
      refine (hg_d.mul hexp_d).congr_deriv ?_
      rw [logDeriv_apply]
      have hg_ne := hg_ne_ball8 (seg t) hmem
      field_simp [hg_ne]
      ring
    have hconst := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Φ) (f' := fun _ => (0 : ℂ)) hΦ_deriv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hconst
    have h10 : Φ 1 = Φ 0 := by linear_combination -hconst
    dsimp [Φ, seg] at h10
    simp only [one_mul, add_sub_cancel, zero_mul, add_zero, hLc, neg_zero,
      Complex.exp_zero, mul_one] at h10
    exact h10
  set M_bc : ℝ := Real.log (M / ‖f c‖) + 1
  have hMbc_pos : 0 < M_bc := by
    have h1 : 1 ≤ M / ‖f c‖ := (one_le_div hfc_pos).mpr hfc_le_M
    have hlog_nn : 0 ≤ Real.log (M / ‖f c‖) := Real.log_nonneg h1
    dsimp [M_bc]; linarith
  have hL_re_le : ∀ z ∈ Metric.ball c 8, (L z).re ≤ M_bc := by
    intro z hz
    have hexp_eq := congrArg norm (hL_exp z hz)
    rw [norm_mul, Complex.norm_exp, Complex.neg_re] at hexp_eq
    have hgc_pos : 0 < ‖g c‖ := lt_of_lt_of_le hfc_pos hfc_le_gc
    have hgz_pos : 0 < ‖g z‖ := norm_pos_iff.mpr (hg_ne_ball8 z hz)
    have hexp_val : Real.exp ((L z).re) = ‖g z‖ / ‖g c‖ := by
      rw [Real.exp_neg] at hexp_eq
      rw [eq_div_iff (ne_of_gt hgc_pos)]
      have hmul := congrArg (· * Real.exp ((L z).re)) hexp_eq
      rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos _)), mul_one] at hmul
      linarith [hmul]
    have hratio_le : ‖g z‖ / ‖g c‖ ≤ M / ‖f c‖ :=
      div_le_div₀ (le_of_lt hM_pos) (hg_le_M z (Metric.ball_subset_closedBall hz)) hfc_pos hfc_le_gc
    have hlog := Real.log_le_log (div_pos hgz_pos hgc_pos) hratio_le
    rw [← hexp_val, Real.log_exp] at hlog
    dsimp [M_bc]; linarith
  -- Apply `Complex.borelCaratheodory_zero` on `ball 0 7` to `w ↦ L (c + w)`!
  have hL_cb6 : ∀ z ∈ Metric.closedBall c 6, ‖L z‖ ≤ 12 * M_bc := by
    intro z hz
    let L₀ : ℂ → ℂ := fun w => L (c + w)
    have hL₀_diff : DifferentiableOn ℂ L₀ (Metric.ball 0 7) := by
      intro w hw
      have hcw : c + w ∈ Metric.ball c 8 := by
        rw [Metric.mem_ball, dist_self_add_left]
        exact lt_trans (by simpa using Metric.mem_ball.mp hw) (by norm_num)
      exact ((hL_deriv (c + w) hcw).differentiableAt.comp w
        (differentiableAt_id.const_add c)).differentiableWithinAt
    have hL₀_maps : Set.MapsTo L₀ (Metric.ball 0 7) {w : ℂ | w.re ≤ M_bc} := by
      intro w hw
      have hcw : c + w ∈ Metric.ball c 8 := by
        rw [Metric.mem_ball, dist_self_add_left]
        exact lt_trans (by simpa using Metric.mem_ball.mp hw) (by norm_num)
      exact hL_re_le (c + w) hcw
    have hw6 : z - c ∈ Metric.closedBall (0 : ℂ) 6 := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    have hw7 : z - c ∈ Metric.ball (0 : ℂ) 7 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (by simpa using hw6) (by norm_num)
    have hbc := Complex.borelCaratheodory_zero hMbc_pos hL₀_diff hL₀_maps
      (by norm_num : (0 : ℝ) < 7) hw7 (by dsimp [L₀]; simp [hLc])
    have hc_add : c + (z - c) = z := by ring
    dsimp [L₀] at hbc
    rw [hc_add] at hbc
    have hzc_le6 : ‖z - c‖ ≤ 6 := by simpa using hw6
    have hden_ge1 : 1 ≤ 7 - ‖z - c‖ := by linarith
    calc
      ‖L z‖ ≤ 2 * M_bc * ‖z - c‖ / (7 - ‖z - c‖) := hbc
      _ ≤ 2 * M_bc * ‖z - c‖ := div_le_self (by positivity) hden_ge1
      _ ≤ 2 * M_bc * 6 := mul_le_mul_of_nonneg_left hzc_le6 (by positivity)
      _ = 12 * M_bc := by ring
  -- Cauchy derivative bound on `ball z 1 ⊆ closedBall c 6` for `z ∈ closedBall c 5`!
  have hld_g_cb5 : ∀ z ∈ Metric.closedBall c 5, ‖logDeriv g z‖ ≤ 12 * M_bc := by
    intro z hz
    have hsub6 : Metric.closedBall z 1 ⊆ Metric.closedBall c 6 := by
      intro w hw
      rw [Metric.mem_closedBall] at hz hw ⊢
      linarith [dist_triangle w z c]
    have hsub8 : Metric.closedBall z 1 ⊆ Metric.ball c 8 := fun w hw => by
      have hw6 := Metric.mem_closedBall.mp (hsub6 hw)
      exact Metric.mem_ball.mpr (lt_of_le_of_lt hw6 (by norm_num))
    have hL_diff_cl : DiffContOnCl ℂ L (Metric.ball z 1) := by
      have hd : DifferentiableOn ℂ L (Metric.closedBall z 1) := fun w hw =>
        (hL_deriv w (hsub8 hw)).differentiableAt.differentiableWithinAt
      exact ⟨hd.mono Metric.ball_subset_closedBall,
        hd.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    have hderiv_eq : deriv L z = logDeriv g z :=
      (hL_deriv z (hsub8 (Metric.mem_closedBall_self zero_le_one))).deriv
    rw [← hderiv_eq]
    have hcauchy := norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hL_diff_cl
      (fun w hw => hL_cb6 w (hsub6 (Metric.sphere_subset_closedBall hw)))
    simpa using hcauchy
  -- Assemble `logDeriv f z` on `closedBall c 5`!
  intro z hz hfz_ne
  have hz8 : z ∈ Metric.ball c 8 :=
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by norm_num))
  have hzc5 : ‖z - c‖ ≤ 5 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
  let Z_pos := Z.filter (fun ρ => analyticOrderNatAt f ρ ≠ 0)
  have hz_ne_Zpos : ∀ ρ ∈ Z_pos, z - ρ ≠ 0 := by
    intro ρ hρ
    refine sub_ne_zero.mpr fun hzr => ?_
    subst hzr
    exact hfz_ne (apply_eq_zero_of_analyticOrderNatAt_ne_zero (Finset.mem_filter.mp hρ).2)
  have hprod_eq_pos : ∀ w : ℂ,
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
  have hprod_b_pos : ∀ w : ℂ,
      (∏ ρ ∈ Z, (b ρ w) ^ (analyticOrderNatAt f ρ)) =
        ∏ ρ ∈ Z_pos, (b ρ w) ^ (analyticOrderNatAt f ρ) := by
    intro w
    rw [← Finset.prod_filter_mul_prod_filter_not Z (fun ρ => analyticOrderNatAt f ρ ≠ 0)]
    have h1 : ∏ ρ ∈ Z.filter (fun ρ => ¬analyticOrderNatAt f ρ ≠ 0),
        (b ρ w) ^ (analyticOrderNatAt f ρ) = 1 :=
      Finset.prod_eq_one fun ρ hρ => by
        have h0 : analyticOrderNatAt f ρ = 0 := Classical.not_not.mp (Finset.mem_filter.mp hρ).2
        simp [h0]
    rw [h1, mul_one]
  have hrel : (fun w => f w * ∏ ρ ∈ Z_pos, (b ρ w) ^ (analyticOrderNatAt f ρ)) =
      (fun w => (∏ ρ ∈ Z_pos, (w - ρ) ^ (analyticOrderNatAt f ρ)) * g w) := by
    ext w; dsimp [g]; rw [hh_eq w, hprod_eq_pos w, hprod_b_pos w]; ring
  have hb_prod_ne : (∏ ρ ∈ Z_pos, (b ρ z) ^ (analyticOrderNatAt f ρ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ =>
      pow_ne_zero _ (hb_ne_ball8 ρ (Finset.mem_filter.mp hρ).1 z hz8)
  have hz_prod_ne : (∏ ρ ∈ Z_pos, (z - ρ) ^ (analyticOrderNatAt f ρ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hz_ne_Zpos ρ hρ)
  have hdiff_b_prod : DifferentiableAt ℂ (fun w => ∏ ρ ∈ Z_pos, (b ρ w) ^ (analyticOrderNatAt f ρ)) z := by
    have key : ∀ T : Finset ℂ, Differentiable ℂ (fun w => ∏ ρ ∈ T, (b ρ w) ^ (analyticOrderNatAt f ρ)) := by
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact ((hb_diff a).pow _).mul ih
    exact (key Z_pos) z
  have hdiff_z_prod : DifferentiableAt ℂ (fun w => ∏ ρ ∈ Z_pos, (w - ρ) ^ (analyticOrderNatAt f ρ)) z := by
    have key : ∀ T : Finset ℂ, Differentiable ℂ (fun w => ∏ ρ ∈ T, (w - ρ) ^ (analyticOrderNatAt f ρ)) := by
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact ((differentiable_id.sub (differentiable_const a)).pow _).mul ih
    exact (key Z_pos) z
  have hld_lhs : logDeriv (fun w => f w * ∏ ρ ∈ Z_pos, (b ρ w) ^ (analyticOrderNatAt f ρ)) z =
      logDeriv f z + ∑ ρ ∈ Z_pos, (analyticOrderNatAt f ρ : ℂ) * logDeriv (b ρ) z := by
    have hm := logDeriv_mul z hfz_ne hb_prod_ne (hf z) hdiff_b_prod
    change logDeriv (f * fun w => ∏ ρ ∈ Z_pos, (b ρ w) ^ (analyticOrderNatAt f ρ)) z = _
    rw [hm]
    congr 1
    have hp := logDeriv_prod (x := z) (s := Z_pos) (f := fun ρ w => (b ρ w) ^ (analyticOrderNatAt f ρ))
      (fun ρ hρ => pow_ne_zero _ (hb_ne_ball8 ρ (Finset.mem_filter.mp hρ).1 z hz8))
      (fun ρ _ => ((hb_diff ρ z).pow _))
    have hfn : (∏ ρ ∈ Z_pos, fun w => (b ρ w) ^ (analyticOrderNatAt f ρ)) =
        (fun w => ∏ ρ ∈ Z_pos, (b ρ w) ^ (analyticOrderNatAt f ρ)) := by ext w; simp
    rw [← hfn, hp]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simpa using logDeriv_fun_pow (hb_diff ρ z) (analyticOrderNatAt f ρ)
  have hld_rhs : logDeriv (fun w => (∏ ρ ∈ Z_pos, (w - ρ) ^ (analyticOrderNatAt f ρ)) * g w) z =
      (∑ ρ ∈ Z_pos, ((analyticOrderNatAt f ρ : ℂ) / (z - ρ))) + logDeriv g z := by
    have hm := logDeriv_mul z hz_prod_ne (hg_ne_ball8 z hz8) hdiff_z_prod (hg_diff z)
    change logDeriv ((fun w => ∏ ρ ∈ Z_pos, (w - ρ) ^ (analyticOrderNatAt f ρ)) * g) z = _
    rw [hm]
    congr 1
    have hp := logDeriv_prod (x := z) (s := Z_pos) (f := fun ρ w => (w - ρ) ^ (analyticOrderNatAt f ρ))
      (fun ρ hρ => pow_ne_zero _ (hz_ne_Zpos ρ hρ))
      (fun ρ _ => (differentiableAt_id.sub (differentiableAt_const ρ)).pow _)
    have hfn : (∏ ρ ∈ Z_pos, fun w => (w - ρ) ^ (analyticOrderNatAt f ρ)) =
        (fun w => ∏ ρ ∈ Z_pos, (w - ρ) ^ (analyticOrderNatAt f ρ)) := by ext w; simp
    rw [← hfn, hp]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hpow := logDeriv_fun_pow
      ((differentiableAt_id (x := z)).sub_const ρ) (analyticOrderNatAt f ρ)
    dsimp [id] at hpow
    have hlin : logDeriv (fun w : ℂ => w - ρ) z = 1 / (z - ρ) := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'']
    rw [hpow, hlin]
    ring
  have hsum_Z_eq : (∑ ρ ∈ Z_pos, ((analyticOrderNatAt f ρ : ℂ) / (z - ρ))) =
      ∑ ρ ∈ Z, ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Z (fun ρ => analyticOrderNatAt f ρ ≠ 0)]
    have h0 : ∑ ρ ∈ Z.filter (fun ρ => ¬analyticOrderNatAt f ρ ≠ 0),
        ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)) = 0 :=
      Finset.sum_eq_zero fun ρ hρ => by
        have hz0 : analyticOrderNatAt f ρ = 0 := Classical.not_not.mp (Finset.mem_filter.mp hρ).2
        simp [hz0]
    rw [h0, add_zero]
  have hld_eq := congrArg (fun F => logDeriv F z) hrel
  rw [hld_lhs, hld_rhs, hsum_Z_eq] at hld_eq
  have hdiff_expr : logDeriv f z - ∑ ρ ∈ Z, ((analyticOrderNatAt f ρ : ℂ) / (z - ρ)) =
      logDeriv g z - ∑ ρ ∈ Z_pos, (analyticOrderNatAt f ρ : ℂ) * logDeriv (b ρ) z := by
    linear_combination hld_eq
  -- Bound each `‖logDeriv (b ρ) z‖ ≤ 1 / 3` on `closedBall c 5`!
  have hb_ld_le : ∀ ρ ∈ Z_pos, ‖logDeriv (b ρ) z‖ ≤ 1 / 3 := by
    intro ρ hρ
    have hρZ := (Finset.mem_filter.mp hρ).1
    have hρ8 : ‖ρ - c‖ < 8 := by simpa [dist_eq_norm] using Metric.mem_ball.mp (hZ_in ρ hρZ)
    have hderiv_b : HasDerivAt (b ρ) (-conj (ρ - c) / (8 : ℂ)) z := by
      dsimp [b]
      have hd1 : HasDerivAt (fun w : ℂ => w - c) 1 z := (hasDerivAt_id z).sub_const c
      have hd2 : HasDerivAt (fun w : ℂ => (64 : ℂ) - conj (ρ - c) * (w - c))
          (-(conj (ρ - c) * 1)) z := (hd1.const_mul (conj (ρ - c))).const_sub _
      simpa [neg_div] using hd2.div_const (8 : ℂ)
    have hld_b : logDeriv (b ρ) z = -conj (ρ - c) / ((64 : ℂ) - conj (ρ - c) * (z - c)) := by
      rw [logDeriv_apply, hderiv_b.deriv]
      dsimp [b]
      field_simp
    rw [hld_b, norm_div, norm_neg, Complex.norm_conj]
    have hden_ge24 : 24 ≤ ‖(64 : ℂ) - conj (ρ - c) * (z - c)‖ := by
      have htri := norm_sub_norm_le (64 : ℂ) (conj (ρ - c) * (z - c))
      have h64 : ‖(64 : ℂ)‖ = 64 := by norm_num
      rw [h64, norm_mul, Complex.norm_conj] at htri
      nlinarith [norm_nonneg (ρ - c), norm_nonneg (z - c), hzc5, hρ8]
    calc
      ‖ρ - c‖ / ‖(64 : ℂ) - conj (ρ - c) * (z - c)‖
        ≤ 8 / 24 := div_le_div₀ (by norm_num) (le_of_lt hρ8) (by norm_num) hden_ge24
      _ = 1 / 3 := by norm_num
  have hsum_b_le : ‖∑ ρ ∈ Z_pos, (analyticOrderNatAt f ρ : ℂ) * logDeriv (b ρ) z‖ ≤
      (1 / 3 : ℝ) * ((∑ ρ ∈ Z, analyticOrderNatAt f ρ : ℕ) : ℝ) := by
    calc
      ‖∑ ρ ∈ Z_pos, (analyticOrderNatAt f ρ : ℂ) * logDeriv (b ρ) z‖
        ≤ ∑ ρ ∈ Z_pos, ‖(analyticOrderNatAt f ρ : ℂ) * logDeriv (b ρ) z‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z_pos, ((analyticOrderNatAt f ρ : ℝ) * (1 / 3 : ℝ)) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hb_ld_le ρ hρ) (Nat.cast_nonneg _)
      _ ≤ ∑ ρ ∈ Z, ((analyticOrderNatAt f ρ : ℝ) * (1 / 3 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Z)
            (fun _ _ _ => by positivity)
      _ = (1 / 3 : ℝ) * ((∑ ρ ∈ Z, analyticOrderNatAt f ρ : ℕ) : ℝ) := by
          rw [← Finset.sum_mul, Nat.cast_sum]; ring
  rw [hdiff_expr]
  exact le_trans (norm_sub_le _ _) (by linarith [hld_g_cb5 z hz, hsum_b_le])

/-! ## Part 3: Polynomial Vertical-Strip Bounds for `riemannZeta₁` (`-8 ≤ s.re, |s.im| ≥ 5`) -/

/-- Exact reflection bound on the critical line: `‖Gamma (1/2 + y * I)‖ ≤ 3 * exp (-π * |y| / 2)`. -/
lemma norm_Gamma_half_add_im_le (y : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      3 * Real.exp (-Real.pi * |y| / 2) := by
  set z : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
  have h1_sub : 1 - z = conj z := by
    dsimp [z]; (apply Complex.ext <;> simp); ring
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  rw [h1_sub, Complex.Gamma_conj] at hrefl
  have hnorm_sq : ‖Complex.Gamma z‖ ^ (2 : ℕ) = Real.pi / ‖Complex.sin (Real.pi * z)‖ := by
    have hn := congrArg norm hrefl
    rw [norm_mul, Complex.norm_conj, ← sq, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hn
    exact hn
  -- Evaluate `Complex.sin (π * (1/2 + y * I)) = (exp(π y) + exp(-π y)) / 2`!
  have hsin_eq : Complex.sin (Real.pi * z) =
      (((Real.exp (Real.pi * y) + Real.exp (-Real.pi * y)) / 2 : ℝ) : ℂ) := by
    rw [Complex.sin]
    have hz1 : -(Real.pi * z) * Complex.I =
        ((Real.pi * y : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp [z]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hz2 : (Real.pi * z) * Complex.I =
        ((-Real.pi * y : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp [z]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hz1, hz2, sub_eq_add_neg ((Real.pi * y : ℝ) : ℂ), Complex.exp_add, Complex.exp_add]
    have he1 : Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -Complex.I := by
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I]
      simp
    have he2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I]
      simp
    rw [he1, he2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    have hrw : (-(Real.pi * y)) = -Real.pi * y := by ring
    push_cast [hrw]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hsin_ge : Real.exp (Real.pi * |y|) / 2 ≤ ‖Complex.sin (Real.pi * z)‖ := by
    rw [hsin_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (Real.exp (Real.pi * y) + Real.exp (-Real.pi * y)) / 2)]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      linarith [Real.exp_pos (-Real.pi * y)]
    · rw [abs_of_nonpos hy]
      have hrw : Real.pi * (-y) = -Real.pi * y := by ring
      rw [hrw]
      linarith [Real.exp_pos (Real.pi * y)]
  have hsq_le : ‖Complex.Gamma z‖ ^ (2 : ℕ) ≤ 9 * Real.exp (-Real.pi * |y|) := by
    rw [hnorm_sq]
    have hdiv : Real.pi / ‖Complex.sin (Real.pi * z)‖ ≤ Real.pi / (Real.exp (Real.pi * |y|) / 2) :=
      div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity) hsin_ge
    have hrw : Real.pi / (Real.exp (Real.pi * |y|) / 2) = 2 * Real.pi * Real.exp (-Real.pi * |y|) := by
      rw [show -Real.pi * |y| = -(Real.pi * |y|) by ring, Real.exp_neg]
      field_simp [ne_of_gt (Real.exp_pos _)]
    rw [hrw] at hdiv
    have hpi4 : 2 * Real.pi ≤ 9 := by linarith [Real.pi_le_four]
    exact le_trans hdiv (mul_le_mul_of_nonneg_right hpi4 (le_of_lt (Real.exp_pos _)))
  have hrhs_sq : (3 * Real.exp (-Real.pi * |y| / 2)) ^ (2 : ℕ) = 9 * Real.exp (-Real.pi * |y|) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 1 <;> [norm_num; exact congrArg Real.exp (by ring)]
  rw [← hrhs_sq] at hsq_le
  nlinarith [norm_nonneg (Complex.Gamma z), Real.exp_pos (-Real.pi * |y| / 2)]

/-- Vertical-strip Gamma * cos cancellation bound: for `1 / 2 ≤ w.re ≤ 9` and `2 ≤ |w.im|`,
`‖Gamma w * cos (π * w / 2)‖ ≤ 3 * exp 15 * (|w.im| + 10) ^ 9`. -/
lemma norm_Gamma_mul_cos_le {w : ℂ} (hre_lo : (1 / 2 : ℝ) ≤ w.re) (hre_hi : w.re ≤ 9)
    (him2 : 2 ≤ |w.im|) :
    ‖Complex.Gamma w * Complex.cos (Real.pi * w / 2)‖ ≤
      3 * Real.exp 15 * ((|w.im| + 10) ^ (9 : ℕ)) := by
  set y := w.im
  let k : ℕ := ⌊w.re - 1 / 2⌋₊
  have hk_le8 : k ≤ 8 := by
    have : w.re - 1 / 2 < 9 := by linarith
    exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by linarith)).mpr this)
  let δ : ℝ := w.re - 1 / 2 - (k : ℝ)
  have hδ0 : 0 ≤ δ := by
    dsimp [δ, k]; linarith [Nat.floor_le (by linarith : 0 ≤ w.re - 1 / 2)]
  have hδ1 : δ ≤ 1 := by
    dsimp [δ, k]; linarith [Nat.lt_floor_add_one (w.re - 1 / 2)]
  let w₀ : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
  let w₁ : ℂ := w₀ + (δ : ℂ)
  -- Step 1: `‖Gamma w₁‖ ≤ 3 * exp 15 * (|y| + 10) * exp (-π |y| / 2)` via digamma integral!
  have hw₀_re : 0 < w₀.re := by simp [w₀]
  have hratio := Gamma_add_real_div_eq_exp_integral_digamma hw₀_re hδ0
  have hint_norm : ‖∫ v in (0 : ℝ)..δ, Complex.digamma (w₀ + (v : ℂ))‖ ≤
      Real.log (|y| + 2) + 15 := by
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := Real.log (|y| + 2) + 15) fun v hv => ?_) ?_
    · rw [Set.uIoc_of_le hδ0] at hv
      have hre_pos : 0 < (w₀ + (v : ℂ)).re := by simp [w₀]; linarith [hv.1]
      have hre_4 : (w₀ + (v : ℂ)).re ≤ 4 := by simp [w₀]; linarith [hv.2, hδ1]
      have him_eq : |(w₀ + (v : ℂ)).im| = |y| := by simp [w₀]
      have hd := norm_digamma_le hre_pos hre_4 (by rw [him_eq]; linarith)
      rwa [him_eq] at hd
    · rw [abs_of_nonneg (sub_nonneg.mpr hδ0), sub_zero]
      have hnn : 0 ≤ Real.log (|y| + 2) + 15 := by
        linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ |y| + 2)]
      nlinarith [hδ1]
  have hw₁_norm : ‖Complex.Gamma w₁‖ ≤
      3 * Real.exp 15 * (|y| + 10) * Real.exp (-Real.pi * |y| / 2) := by
    have hGw₀_ne : Complex.Gamma w₀ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw₀_re
    have hGw₁_eq : Complex.Gamma w₁ =
        Complex.exp (∫ v in (0 : ℝ)..δ, Complex.digamma (w₀ + (v : ℂ))) * Complex.Gamma w₀ :=
      (div_eq_iff hGw₀_ne).mp hratio
    rw [hGw₁_eq, norm_mul, Complex.norm_exp]
    have hexp_le : Real.exp ((∫ v in (0 : ℝ)..δ, Complex.digamma (w₀ + (v : ℂ))).re) ≤
        Real.exp 15 * (|y| + 10) := by
      calc
        Real.exp ((∫ v in (0 : ℝ)..δ, Complex.digamma (w₀ + (v : ℂ))).re)
          ≤ Real.exp (Real.log (|y| + 2) + 15) :=
            Real.exp_le_exp.mpr (le_trans (Complex.re_le_norm _) hint_norm)
        _ = (|y| + 2) * Real.exp 15 := by
            rw [Real.exp_add, Real.exp_log (by positivity)]
        _ ≤ Real.exp 15 * (|y| + 10) := by nlinarith [Real.exp_pos 15]
    calc
      Real.exp ((∫ v in (0 : ℝ)..δ, Complex.digamma (w₀ + (v : ℂ))).re) * ‖Complex.Gamma w₀‖
        ≤ (Real.exp 15 * (|y| + 10)) * (3 * Real.exp (-Real.pi * |y| / 2)) :=
          mul_le_mul hexp_le (norm_Gamma_half_add_im_le y) (norm_nonneg _) (by positivity)
      _ = 3 * Real.exp 15 * (|y| + 10) * Real.exp (-Real.pi * |y| / 2) := by ring
  -- Step 2: Shift `w₁ → w₁ + k = w` by `k ≤ 8` applications of `Complex.Gamma_add_one`!
  have hw_eq : w = w₁ + (k : ℂ) := by
    dsimp [w₁, w₀, δ, y]
    (apply Complex.ext <;> simp); ring
  have hk_step : ∀ j : ℕ, j ≤ 8 →
      ‖Complex.Gamma (w₁ + (j : ℂ))‖ ≤
        3 * Real.exp 15 * ((|y| + 10) ^ (j + 1)) * Real.exp (-Real.pi * |y| / 2) := by
    intro j hj
    induction j with
    | zero => simpa using hw₁_norm
    | succ m ihm =>
      have hm_le8 : m ≤ 8 := Nat.le_of_succ_le hj
      have hw1m_ne0 : w₁ + (m : ℂ) ≠ 0 := by
        intro h0
        have : (w₁ + (m : ℂ)).re = 0 := by rw [h0]; simp
        simp [w₁, w₀] at this
        linarith [hδ0, Nat.cast_nonneg (α := ℝ) m]
      have hadd1 : w₁ + ((m + 1 : ℕ) : ℂ) = (w₁ + (m : ℂ)) + 1 := by push_cast; ring
      rw [hadd1, Complex.Gamma_add_one _ hw1m_ne0, norm_mul]
      have hlin_norm : ‖w₁ + (m : ℂ)‖ ≤ |y| + 10 := by
        have h1 : w₁ + (m : ℂ) = ((1 / 2 + δ + (m : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
          dsimp [w₁, w₀]; push_cast; ring
        rw [h1]
        refine le_trans (norm_add_le _ _) ?_
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_I, mul_one]
        have hm_r : (m : ℝ) ≤ 7 := by exact_mod_cast (show m ≤ 7 by omega)
        rw [abs_of_nonneg (by positivity)]
        linarith [hδ1]
      calc
        ‖w₁ + (m : ℂ)‖ * ‖Complex.Gamma (w₁ + (m : ℂ))‖
          ≤ (|y| + 10) * (3 * Real.exp 15 * ((|y| + 10) ^ (m + 1)) * Real.exp (-Real.pi * |y| / 2)) :=
            mul_le_mul hlin_norm (ihm hm_le8) (norm_nonneg _) (by positivity)
        _ = 3 * Real.exp 15 * ((|y| + 10) ^ (m + 1 + 1)) * Real.exp (-Real.pi * |y| / 2) := by
            rw [pow_succ]; ring
  have hw_Gamma : ‖Complex.Gamma w‖ ≤
      3 * Real.exp 15 * ((|y| + 10) ^ (9 : ℕ)) * Real.exp (-Real.pi * |y| / 2) := by
    rw [hw_eq]
    refine le_trans (hk_step k hk_le8) ?_
    apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_right₀ (by linarith [abs_nonneg y]) (by omega)
  -- Step 3: Bound `‖Complex.cos (π * w / 2)‖ ≤ exp (π * |y| / 2)` and cancel exponentials!
  have hcos_le : ‖Complex.cos (Real.pi * w / 2)‖ ≤ Real.exp (Real.pi * |y| / 2) := by
    rw [Complex.cos]
    have hn1 : ‖Complex.exp ((Real.pi * w / 2) * Complex.I)‖ = Real.exp (-Real.pi * y / 2) := by
      rw [Complex.norm_exp]
      refine congrArg Real.exp ?_
      simp [Complex.mul_re, y]
      ring
    have hn2 : ‖Complex.exp (-(Real.pi * w / 2) * Complex.I)‖ = Real.exp (Real.pi * y / 2) := by
      rw [Complex.norm_exp]
      refine congrArg Real.exp ?_
      simp [Complex.mul_re, y]
    rw [norm_div, Complex.norm_ofNat]
    have htri := norm_add_le (Complex.exp ((Real.pi * w / 2) * Complex.I))
      (Complex.exp (-(Real.pi * w / 2) * Complex.I))
    rw [hn1, hn2] at htri
    have h1 : Real.exp (-Real.pi * y / 2) ≤ Real.exp (Real.pi * |y| / 2) :=
      Real.exp_le_exp.mpr (by
        have := neg_abs_le y
        nlinarith [Real.pi_pos])
    have h2 : Real.exp (Real.pi * y / 2) ≤ Real.exp (Real.pi * |y| / 2) :=
      Real.exp_le_exp.mpr (by
        have := le_abs_self y
        nlinarith [Real.pi_pos])
    linarith
  rw [norm_mul]
  calc
    ‖Complex.Gamma w‖ * ‖Complex.cos (Real.pi * w / 2)‖
      ≤ (3 * Real.exp 15 * ((|y| + 10) ^ (9 : ℕ)) * Real.exp (-Real.pi * |y| / 2)) *
          Real.exp (Real.pi * |y| / 2) :=
        mul_le_mul hw_Gamma hcos_le (norm_nonneg _) (by positivity)
    _ = 3 * Real.exp 15 * ((|y| + 10) ^ (9 : ℕ)) *
          Real.exp (-Real.pi * |y| / 2 + Real.pi * |y| / 2) := by
        rw [mul_assoc, ← Real.exp_add]
    _ = 3 * Real.exp 15 * ((|y| + 10) ^ (9 : ℕ)) := by
        rw [show -Real.pi * |y| / 2 + Real.pi * |y| / 2 = 0 by ring, Real.exp_zero, mul_one]

/-- **Polynomial Vertical-Strip Bound for `riemannZeta₁`** across `-8 ≤ s.re ≤ 12` and `5 ≤ |s.im|`:
`‖riemannZeta₁ s‖ ≤ 24 * exp 15 * (|s.im| + 15) ^ 12`. -/
theorem norm_riemannZeta₁_vertical_strip_le {s : ℂ}
    (hre_lo : (-8 : ℝ) ≤ s.re) (hre_hi : s.re ≤ 12) (him5 : 5 ≤ |s.im|) :
    ‖riemannZeta₁ s‖ ≤ 24 * Real.exp 15 * ((|s.im| + 15) ^ (12 : ℕ)) := by
  have norm_le_re_im : ∀ z : ℂ, ‖z‖ ≤ |z.re| + |z.im| := fun z => by
    conv_lhs => rw [← Complex.re_add_im z]
    refine le_trans (norm_add_le _ _) ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one]
  have h_lin : ∀ w : ℂ, (-8 : ℝ) ≤ w.re → w.re ≤ 12 →
      ‖w + 1‖ ≤ |w.im| + 15 ∧ ‖w‖ ≤ |w.im| + 15 ∧ ‖w - 1‖ ≤ |w.im| + 15 := by
    intro w h1 h2
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans (norm_le_re_im (w + 1)) ?_
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      have : |w.re + 1| ≤ 13 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · refine le_trans (norm_le_re_im w) ?_
      have : |w.re| ≤ 12 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · refine le_trans (norm_le_re_im (w - 1)) ?_
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      have : |w.re - 1| ≤ 13 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  have h_right_half : ∀ w : ℂ, (1 / 2 : ℝ) ≤ w.re → w.re ≤ 12 →
      ‖riemannZeta₁ w‖ ≤ (|w.im| + 15) ^ (3 : ℕ) := by
    intro w hw1 hw2
    obtain ⟨hp1, hp0, hm1⟩ := h_lin w (by linarith) hw2
    have hem := norm_riemannZeta₁_le_of_re_pos (by linarith : 0 < w.re)
    have hden : (8 : ℝ) ≤ 8 * (w.re + 1) := by linarith
    have h2 : ‖w - 1‖ * ‖w‖ * ‖w + 1‖ / (8 * (w.re + 1)) ≤
        ((|w.im| + 15) ^ (3 : ℕ)) / 8 := by
      have hnum : ‖w - 1‖ * ‖w‖ * ‖w + 1‖ ≤ (|w.im| + 15) ^ (3 : ℕ) := by
        calc
          ‖w - 1‖ * ‖w‖ * ‖w + 1‖
            ≤ ((|w.im| + 15) * (|w.im| + 15)) * (|w.im| + 15) :=
              mul_le_mul (mul_le_mul hm1 hp0 (norm_nonneg _) (by positivity))
                hp1 (norm_nonneg _) (by positivity)
          _ = (|w.im| + 15) ^ (3 : ℕ) := by ring
      exact div_le_div₀ (by positivity) hnum (by norm_num) hden
    have h_le3 : |w.im| + 15 ≤ (|w.im| + 15) ^ (3 : ℕ) := by
      have ha : 1 ≤ |w.im| + 15 := by linarith [abs_nonneg w.im]
      nlinarith [sq_nonneg (|w.im| + 15)]
    have h1 : ‖w + 1‖ / 2 ≤ ((|w.im| + 15) ^ (3 : ℕ)) / 2 := by linarith
    have hp3 : 0 ≤ (|w.im| + 15) ^ (3 : ℕ) := by positivity
    linarith
  by_cases hs_half : (1 / 2 : ℝ) ≤ s.re
  · have hr := h_right_half s hs_half hre_hi
    have hpow : (|s.im| + 15) ^ (3 : ℕ) ≤ (|s.im| + 15) ^ (12 : ℕ) :=
      pow_le_pow_right₀ (by linarith [abs_nonneg s.im]) (by norm_num)
    have h1_le : (1 : ℝ) ≤ 24 * Real.exp 15 := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 15)]
    calc
      ‖riemannZeta₁ s‖ ≤ (|s.im| + 15) ^ (3 : ℕ) := hr
      _ = 1 * ((|s.im| + 15) ^ (3 : ℕ)) := (one_mul _).symm
      _ ≤ (24 * Real.exp 15) * ((|s.im| + 15) ^ (12 : ℕ)) :=
          mul_le_mul h1_le hpow (by positivity) (by positivity)
  · -- Left strip `-8 ≤ s.re < 1/2`: reflect to `w = 1 - s` (`1/2 < w.re ≤ 9`)!
    set w : ℂ := 1 - s
    have hw_lo : (1 / 2 : ℝ) ≤ w.re := by simp [w]; linarith
    have hw_hi : w.re ≤ 9 := by simp [w]; linarith
    have hw_im : |w.im| = |s.im| := by simp [w]
    have hw_not_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n hn => by
      have : w.re = -(n : ℝ) := by rw [hn]; simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne1 : w ≠ 1 := fun h1 => by
      have : |w.im| = 0 := by rw [h1]; simp
      linarith [hw_im]
    have hs_ne1 : s ≠ 1 := fun h1 => by
      have : |s.im| = 0 := by rw [h1]; simp
      linarith
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
    have h1w : 1 - w = s := by dsimp [w]; ring
    rw [h1w] at hfe
    have hz1_eq : riemannZeta₁ s =
        ((s - 1) / (w - 1)) * (2 * ((2 * Real.pi : ℂ) ^ (-w))) *
          (Complex.Gamma w * Complex.cos (Real.pi * w / 2)) * riemannZeta₁ w := by
      have hs_eq := riemannZeta_eq_inv_sub_mul hs_ne1
      have hw_eq := riemannZeta_eq_inv_sub_mul hw_ne1
      have hs_z1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
        rw [hs_eq, mul_inv_cancel_left₀ (sub_ne_zero.mpr hs_ne1)]
      rw [hs_z1, hfe, hw_eq]
      have hw1_ne : w - 1 ≠ 0 := sub_ne_zero.mpr hw_ne1
      field_simp [hw1_ne]
    rw [hz1_eq, norm_mul, norm_mul, norm_mul]
    have h_rat : ‖(s - 1) / (w - 1)‖ ≤ 4 := by
      rw [norm_div]
      have hsm1 := (h_lin s hre_lo hre_hi).2.2
      have hwm1_ge : |s.im| ≤ ‖w - 1‖ := by
        have him : (w - 1).im = -s.im := by simp [w]
        have := Complex.abs_im_le_norm (w - 1)
        rwa [him, abs_neg] at this
      rw [div_le_iff₀ (by linarith)]
      linarith [him5]
    have h_2pi : ‖2 * ((2 * Real.pi : ℂ) ^ (-w))‖ ≤ 2 := by
      rw [norm_mul, Complex.norm_ofNat]
      have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      have hr : (2 * Real.pi) ^ ((-w).re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by simp; linarith)
      linarith
    have h_Gc := norm_Gamma_mul_cos_le hw_lo hw_hi (by linarith [hw_im, him5])
    have h_zw := h_right_half w hw_lo (by linarith)
    rw [hw_im] at h_Gc h_zw
    have h12 : ((|s.im| + 10) ^ (9 : ℕ)) * ((|s.im| + 15) ^ (3 : ℕ)) ≤
        (|s.im| + 15) ^ (12 : ℕ) := by
      have hp9 : (|s.im| + 10) ^ (9 : ℕ) ≤ (|s.im| + 15) ^ (9 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (by linarith) 9
      calc
        ((|s.im| + 10) ^ (9 : ℕ)) * ((|s.im| + 15) ^ (3 : ℕ))
          ≤ ((|s.im| + 15) ^ (9 : ℕ)) * ((|s.im| + 15) ^ (3 : ℕ)) :=
            mul_le_mul_of_nonneg_right hp9 (by positivity)
        _ = (|s.im| + 15) ^ (12 : ℕ) := by rw [← pow_add]
    calc
      ‖(s - 1) / (w - 1)‖ * ‖2 * ((2 * Real.pi : ℂ) ^ (-w))‖ *
          ‖Complex.Gamma w * Complex.cos (Real.pi * w / 2)‖ * ‖riemannZeta₁ w‖
        ≤ (4 * 2) * (3 * Real.exp 15 * ((|s.im| + 10) ^ (9 : ℕ))) * ((|s.im| + 15) ^ (3 : ℕ)) := by
          apply mul_le_mul
          · apply mul_le_mul
            · exact mul_le_mul h_rat h_2pi (norm_nonneg _) (by norm_num)
            · exact h_Gc
            · exact norm_nonneg _
            · norm_num
          · exact h_zw
          · exact norm_nonneg _
          · positivity
      _ = 24 * Real.exp 15 * (((|s.im| + 10) ^ (9 : ℕ)) * ((|s.im| + 15) ^ (3 : ℕ))) := by ring
      _ ≤ 24 * Real.exp 15 * ((|s.im| + 15) ^ (12 : ℕ)) :=
          mul_le_mul_of_nonneg_left h12 (by positivity)

/-- Lower bound `1 / 4 ≤ ‖riemannZeta (2 + t * I)‖` and `1 ≤ ‖riemannZeta₁ (2 + t * I)‖` (`|t| ≥ 4`). -/
theorem one_le_norm_riemannZeta₁_two_add_im {t : ℝ} (ht : 4 ≤ |t|) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta (2 + (t : ℂ) * Complex.I)‖ ∧
    1 ≤ ‖riemannZeta₁ (2 + (t : ℂ) * Complex.I)‖ := by
  set c : ℂ := 2 + (t : ℂ) * Complex.I
  have hc_re : 1 < c.re := by simp [c]
  have htsum := zeta_eq_tsum_one_div_nat_add_one_cpow hc_re
  have hsum_norm : Summable (fun n : ℕ => ‖1 / ((n : ℂ) + 1) ^ c‖) := by
    refine (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2) |>
      (summable_nat_add_iff 1).mpr).congr fun n => ?_
    rw [norm_div, norm_one]
    have hcast : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp [c]
  have hsum_c : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ c) := hsum_norm.of_norm
  have hsplit : riemannZeta c = 1 + ∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ c := by
    rw [htsum, hsum_c.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one]
    refine congrArg (1 + ·) (tsum_congr fun n => ?_)
    push_cast; ring_nf
  -- Bound `∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2 ≤ 1 / 4 + 1 / 2 = 3 / 4`!
  have htail_le : ‖∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ c‖ ≤ 3 / 4 := by
    have hnorm_eq : ∀ n : ℕ, ‖1 / ((n : ℂ) + 2) ^ c‖ = 1 / (((n : ℝ) + 2) ^ (2 : ℕ)) := by
      intro n
      rw [norm_div, norm_one]
      have hcast : ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      have hc2 : c.re = 2 := by simp [c]
      rw [hc2, Real.rpow_ofNat]
    have hsum_r : Summable (fun n : ℕ => 1 / (((n : ℝ) + 2) ^ (2 : ℕ))) :=
      ((summable_nat_add_iff 1).mpr hsum_norm).congr fun n => by
        have h := hnorm_eq n
        have hn : ((n + 1 : ℕ) : ℂ) + 1 = (n : ℂ) + 2 := by push_cast; ring
        rwa [hn]
    have hsum_c2_norm : Summable (fun n : ℕ => ‖1 / ((n : ℂ) + 2) ^ c‖) :=
      hsum_r.congr fun n => (hnorm_eq n).symm
    have hpart_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / (((n : ℝ) + 2) ^ (2 : ℕ))) ≤ 3 / 4 := by
      intro N
      cases N with
      | zero => simp; norm_num
      | succ M =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_add]
        have h_tele : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1 / ((((j + 1 : ℕ) : ℝ) + 2) ^ (2 : ℕ))) ≤
            (1 / 2 : ℝ) - 1 / ((k : ℝ) + 2) := by
          intro k
          induction k with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ]
            have hstep : 1 / ((((m + 1 : ℕ) : ℝ) + 2) ^ (2 : ℕ)) ≤
                1 / ((m : ℝ) + 2) - 1 / (((m + 1 : ℕ) : ℝ) + 2) := by
              have hp1 : 0 < (m : ℝ) + 2 := by positivity
              have hp2 : 0 < ((m + 1 : ℕ) : ℝ) + 2 := by positivity
              rw [div_sub_div _ _ (ne_of_gt hp1) (ne_of_gt hp2)]
              have hnum : 1 * (((m + 1 : ℕ) : ℝ) + 2) - ((m : ℝ) + 2) * 1 = 1 := by push_cast; ring
              rw [hnum]
              exact one_div_le_one_div_of_le (mul_pos hp1 hp2) (by push_cast; nlinarith)
            linarith
        have hk := h_tele M
        have hpos_end : 0 ≤ 1 / ((M : ℝ) + 2) := by positivity
        have h0 : (1 : ℝ) / ((2 : ℝ) ^ (2 : ℕ)) = 1 / 4 := by norm_num
        rw [h0]
        linarith
    calc
      ‖∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ c‖
        ≤ ∑' n : ℕ, ‖1 / ((n : ℂ) + 2) ^ c‖ := norm_tsum_le_tsum_norm hsum_c2_norm
      _ = ∑' n : ℕ, (1 / (((n : ℝ) + 2) ^ (2 : ℕ))) := tsum_congr hnorm_eq
      _ ≤ 3 / 4 := le_of_tendsto hsum_r.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpart_le)
  have hzeta_ge : (1 / 4 : ℝ) ≤ ‖riemannZeta c‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ c)
    rw [sub_neg_eq_add, ← hsplit, norm_one, norm_neg] at htri
    linarith
  refine ⟨hzeta_ge, ?_⟩
  have hc_ne1 : c ≠ 1 := fun h1 => by
    have him : c.im = 0 := by rw [h1]; simp
    have hct : c.im = t := by simp [c]
    have ht0 : |t| = 0 := by rw [← hct, him, abs_zero]
    linarith
  have hz1 : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    rw [riemannZeta_eq_inv_sub_mul hc_ne1, mul_inv_cancel_left₀ (sub_ne_zero.mpr hc_ne1)]
  have hcm1_ge4 : 4 ≤ ‖c - 1‖ := by
    have him : (c - 1).im = t := by simp [c]
    have := Complex.abs_im_le_norm (c - 1)
    rw [him] at this; linarith
  rw [hz1, norm_mul]
  nlinarith

/-! ## Part 4: Specialized Zeta Local Zero-Density, Partial Fractions, & Good Ordinates -/

/-- Finite set of zeros of `riemannZeta` in the open ball `ball (2 + t * I) 8`. -/
def zetaZerosBall (t : ℝ) : Finset ℂ :=
  ((isCompact_closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) 8).inter_riemannZetaZeros_finite.toFinset).filter
    (fun ρ => ρ ∈ Metric.ball ((2 : ℂ) + (t : ℂ) * Complex.I) 8)

theorem mem_zetaZerosBall_iff {t : ℝ} {ρ : ℂ} :
    ρ ∈ zetaZerosBall t ↔
      ρ ∈ Metric.ball ((2 : ℂ) + (t : ℂ) * Complex.I) 8 ∧ riemannZeta ρ = 0 := by
  simp only [zetaZerosBall, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
    mem_riemannZetaZeros]
  exact ⟨fun ⟨⟨_, hz⟩, hb⟩ => ⟨hb, hz⟩,
    fun ⟨hb, hz⟩ => ⟨⟨Metric.ball_subset_closedBall hb, hz⟩, hb⟩⟩

/-- Exact equality `analyticOrderNatAt riemannZeta₁ z = zetaZeroMult z` for all `z ≠ 1`. -/
lemma analyticOrderNatAt_riemannZeta₁_eq {z : ℂ} (hz1 : z ≠ 1) :
    analyticOrderNatAt riemannZeta₁ z = zetaZeroMult z := by
  unfold zetaZeroMult
  have heq : riemannZeta =ᶠ[𝓝 z] ((fun w : ℂ => (w - 1)⁻¹) * riemannZeta₁) := by
    filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
    exact riemannZeta_eq_inv_sub_mul hw
  have han_inv : AnalyticAt ℂ (fun w : ℂ => (w - 1)⁻¹) z :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hz1)
  have han_z1 : AnalyticAt ℂ riemannZeta₁ z :=
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ) z trivial
  have hord_eq : analyticOrderAt riemannZeta z =
      analyticOrderAt ((fun w : ℂ => (w - 1)⁻¹) * riemannZeta₁) z :=
    analyticOrderAt_congr heq
  have ha0 : analyticOrderAt (fun w : ℂ => (w - 1)⁻¹) z = 0 :=
    han_inv.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hz1))
  have hinv_ne_top : analyticOrderAt (fun w : ℂ => (w - 1)⁻¹) z ≠ ⊤ := by simp [ha0]
  have hinv0 : analyticOrderNatAt (fun w : ℂ => (w - 1)⁻¹) z = 0 := by
    simp [analyticOrderNatAt, ha0]
  have hz1_univ : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
  have hz1_ne_top : analyticOrderAt riemannZeta₁ z ≠ ⊤ := by
    intro htop
    have hzero := hz1_univ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) (analyticOrderAt_eq_top.mp htop)
    have h1_eq := hzero (Set.mem_univ (1 : ℂ))
    rw [riemannZeta₁_one] at h1_eq
    exact one_ne_zero h1_eq
  have h1 : analyticOrderNatAt ((fun w : ℂ => (w - 1)⁻¹) * riemannZeta₁) z =
      analyticOrderNatAt riemannZeta₁ z := by
    rw [analyticOrderNatAt_mul han_inv han_z1 hinv_ne_top hz1_ne_top, hinv0, zero_add]
  unfold analyticOrderNatAt at h1 ⊢
  rw [hord_eq, h1]

/-- **Local Zero-Multiplicity Bound (`sum_zetaZeroMult_ball_le`)**:
For `15 ≤ |t|`, `∑ ρ ∈ zetaZerosBall t, zetaZeroMult ρ ≤ 200 * Real.log |t|`. -/
theorem sum_zetaZeroMult_ball_le {t : ℝ} (ht : 15 ≤ |t|) :
    ((∑ ρ ∈ zetaZerosBall t, zetaZeroMult ρ : ℕ) : ℝ) ≤ 200 * Real.log |t| := by
  set c : ℂ := 2 + (t : ℂ) * Complex.I
  have hlogt_gt2 : 2 < Real.log |t| := by
    have he2 : Real.exp 2 < 15 := by
      have h3 : (Real.exp 1) ^ (2 : ℕ) < (3 : ℝ) ^ (2 : ℕ) :=
        pow_lt_pow_left₀ Real.exp_one_lt_three (le_of_lt (Real.exp_pos 1)) (by norm_num)
      have hrw : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hrw] at h3; norm_num at h3; linarith
    have hl := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le he2 ht)
    rwa [Real.log_exp] at hl
  have hfc1 := (one_le_norm_riemannZeta₁_two_add_im (by linarith : 4 ≤ |t|)).2
  have hfc_ne : riemannZeta₁ c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hfc1)
  set M10 : ℝ := 24 * Real.exp 15 * ((3 * |t|) ^ (12 : ℕ))
  have h_sphere10 : ∀ z ∈ Metric.sphere c 10, ‖riemannZeta₁ z‖ ≤ M10 := by
    intro z hz
    have hzc : ‖z - c‖ = 10 := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hz
    have hre_diff : |z.re - 2| ≤ 10 := by
      simpa [c] using le_trans (Complex.abs_re_le_norm (z - c)) (le_of_eq hzc)
    have him_diff : |z.im - t| ≤ 10 := by
      simpa [c] using le_trans (Complex.abs_im_le_norm (z - c)) (le_of_eq hzc)
    have hre_lo : (-8 : ℝ) ≤ z.re := by linarith [(abs_le.mp hre_diff).1]
    have hre_hi : z.re ≤ 12 := by linarith [(abs_le.mp hre_diff).2]
    have him_lo : 5 ≤ |z.im| := by
      have htri := abs_sub_abs_le_abs_sub t z.im
      rw [abs_sub_comm] at htri
      linarith
    have him_hi : |z.im| + 15 ≤ 3 * |t| := by
      have htri : |z.im| ≤ |t| + |z.im - t| := by
        have := abs_add_le t (z.im - t); simpa using this
      linarith
    refine le_trans (norm_riemannZeta₁_vertical_strip_le hre_lo hre_hi him_lo) ?_
    dsimp [M10]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) him_hi 12) (by positivity)
  have hjensen := entire_sum_order_closedBall_le differentiable_riemannZeta₁ hfc_ne
    (r := 8) (R := 10) (M := M10) (by norm_num) (by norm_num) h_sphere10
    (S := zetaZerosBall t) (fun ρ hρ => Metric.ball_subset_closedBall (mem_zetaZerosBall_iff.mp hρ).1)
  have hsum_eq : (∑ ρ ∈ zetaZerosBall t, analyticOrderNatAt riemannZeta₁ ρ) =
      ∑ ρ ∈ zetaZerosBall t, zetaZeroMult ρ := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hb := (mem_zetaZerosBall_iff.mp hρ).1
    have hzc : ‖ρ - c‖ < 8 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hb
    have him_diff : |ρ.im - t| < 8 := by
      simpa [c] using lt_of_le_of_lt (Complex.abs_im_le_norm (ρ - c)) hzc
    have hρ_ne1 : ρ ≠ 1 := fun h1 => by
      rw [h1] at him_diff; simp at him_diff; linarith
    exact analyticOrderNatAt_riemannZeta₁_eq hρ_ne1
  rw [hsum_eq] at hjensen
  -- Bound `Real.log (M10 / ‖riemannZeta₁ c‖) / Real.log (10 / 8) ≤ 200 * Real.log |t|`!
  have hlog_10_8 : (1 / 5 : ℝ) ≤ Real.log (10 / 8) := by
    have h := div_one_add_le_log_one_add (u := (1 / 4 : ℝ)) (by norm_num)
    have h1 : (1 / 4 : ℝ) / (1 + 1 / 4) = 1 / 5 := by norm_num
    have h2 : (1 : ℝ) + 1 / 4 = 10 / 8 := by norm_num
    rw [h1, h2] at h; exact h
  have hM_div : M10 / ‖riemannZeta₁ c‖ ≤ M10 := div_le_self (by dsimp [M10]; positivity) hfc1
  have hlog_M10 : Real.log M10 ≤ 40 * Real.log |t| := by
    dsimp [M10]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos 15)),
      Real.log_exp, Real.log_pow, Real.log_mul (by norm_num) (by linarith)]
    have hlog24 : Real.log 24 ≤ 5 := by
      have : (24 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
      have h25 : (2 : ℝ) ^ (5 : ℕ) ≤ Real.exp 5 := by
        have hrw : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        rw [hrw]; exact pow_le_pow_left₀ zero_le_two (le_of_lt Real.exp_one_gt_two) 5
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr (le_trans this h25)
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    push_cast
    linarith [hlogt_gt2]
  have hlog_num : Real.log (M10 / ‖riemannZeta₁ c‖) ≤ 40 * Real.log |t| :=
    le_trans (Real.log_le_log (div_pos (by dsimp [M10]; positivity) (by linarith)) hM_div) hlog_M10
  calc
    ((∑ ρ ∈ zetaZerosBall t, zetaZeroMult ρ : ℕ) : ℝ)
      ≤ Real.log (M10 / ‖riemannZeta₁ c‖) / Real.log (10 / 8) := hjensen
    _ ≤ (40 * Real.log |t|) / (1 / 5 : ℝ) :=
        div_le_div₀ (by positivity) hlog_num (by norm_num) hlog_10_8
    _ = 200 * Real.log |t| := by ring

/-- **Strip Zero-Multiplicity Corollary (`zetaCountUpTo_strip_le`)**:
For `15 ≤ T`, `((zetaCountUpTo (T + 2) - zetaCountUpTo (T - 2) : ℕ) : ℝ) ≤ 200 * Real.log T`. -/
theorem zetaCountUpTo_strip_le {T : ℝ} (hT : 15 ≤ T) :
    ((zetaCountUpTo (T + 2) - zetaCountUpTo (T - 2) : ℕ) : ℝ) ≤ 200 * Real.log T := by
  rw [zetaCountUpTo_sub_eq_sum_Ioc (by linarith) (by linarith)]
  have hsub : zetaZeroSetIoc (T - 2) (T + 2) ⊆ zetaZerosBall T := by
    intro ρ hρ
    obtain ⟨hnt, hlo, hhi⟩ := (mem_zetaZeroSetIoc (by linarith : 0 ≤ T - 2)).mp hρ
    obtain ⟨hre0, hre1⟩ := nontrivialZero_re_mem_Ioo hnt
    refine mem_zetaZerosBall_iff.mpr ⟨?_, hnt.1⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖ρ - ((2 : ℂ) + (T : ℂ) * Complex.I)‖ ^ (2 : ℕ) < 8 ^ (2 : ℕ) := by
      have hre : (ρ - ((2 : ℂ) + (T : ℂ) * Complex.I)).re = ρ.re - 2 := by simp
      have him : (ρ - ((2 : ℂ) + (T : ℂ) * Complex.I)).im = ρ.im - T := by simp
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hre_sq : (ρ.re - 2) * (ρ.re - 2) ≤ 4 := by nlinarith
      have him_sq : (ρ.im - T) * (ρ.im - T) ≤ 4 := by nlinarith
      nlinarith
    nlinarith [norm_nonneg (ρ - ((2 : ℂ) + (T : ℂ) * Complex.I))]
  have hle_nat : ∑ ρ ∈ zetaZeroSetIoc (T - 2) (T + 2), zetaZeroMult ρ ≤
      ∑ ρ ∈ zetaZerosBall T, zetaZeroMult ρ :=
    Finset.sum_le_sum_of_subset hsub
  have habsT : |T| = T := abs_of_pos (by linarith)
  have hball := sum_zetaZeroMult_ball_le (t := T) (by rw [habsT]; exact hT)
  rw [habsT] at hball
  exact le_trans (Nat.cast_le.mpr hle_nat) hball

/-- **Landau Partial-Fraction Expansion for `logDeriv riemannZeta`** on `closedBall (2 + t * I) 5`:
For `15 ≤ |t|` and any `s ∈ closedBall (2 + t * I) 5` with `riemannZeta s ≠ 0`,
`‖logDeriv riemannZeta s - ∑ ρ ∈ zetaZerosBall t, (zetaZeroMult ρ : ℂ) / (s - ρ)‖ ≤ 600 * Real.log |t|`. -/
theorem logDeriv_riemannZeta_sub_sum_zeros_le {t : ℝ} (ht : 15 ≤ |t|)
    {s : ℂ} (hs : s ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) 5)
    (hzeta_ne : riemannZeta s ≠ 0) :
    ‖logDeriv riemannZeta s - ∑ ρ ∈ zetaZerosBall t, ((zetaZeroMult ρ : ℂ) / (s - ρ))‖ ≤
      600 * Real.log |t| := by
  set c : ℂ := 2 + (t : ℂ) * Complex.I
  have hlogt_gt2 : 2 < Real.log |t| := by
    have he2 : Real.exp 2 < 15 := by
      have h3 : (Real.exp 1) ^ (2 : ℕ) < (3 : ℝ) ^ (2 : ℕ) :=
        pow_lt_pow_left₀ Real.exp_one_lt_three (le_of_lt (Real.exp_pos 1)) (by norm_num)
      have hrw : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hrw] at h3; norm_num at h3; linarith
    have hl := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le he2 ht)
    rwa [Real.log_exp] at hl
  have hfc1 := (one_le_norm_riemannZeta₁_two_add_im (by linarith : 4 ≤ |t|)).2
  have hfc_ne : riemannZeta₁ c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hfc1)
  set M8 : ℝ := max (‖riemannZeta₁ c‖) (24 * Real.exp 15 * ((3 * |t|) ^ (12 : ℕ)))
  have h_sphere8 : ∀ z ∈ Metric.sphere c 8, ‖riemannZeta₁ z‖ ≤ M8 := by
    intro z hz
    have hzc : ‖z - c‖ = 8 := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hz
    have hre_diff : |z.re - 2| ≤ 8 := by
      simpa [c] using le_trans (Complex.abs_re_le_norm (z - c)) (le_of_eq hzc)
    have him_diff : |z.im - t| ≤ 8 := by
      simpa [c] using le_trans (Complex.abs_im_le_norm (z - c)) (le_of_eq hzc)
    have him_lo : 5 ≤ |z.im| := by
      have htri := abs_sub_abs_le_abs_sub t z.im
      rw [abs_sub_comm] at htri; linarith
    have him_hi : |z.im| + 15 ≤ 3 * |t| := by
      have htri : |z.im| ≤ |t| + |z.im - t| := by
        have := abs_add_le t (z.im - t); simpa using this
      linarith
    refine le_trans (norm_riemannZeta₁_vertical_strip_le
      (by linarith [(abs_le.mp hre_diff).1]) (by linarith [(abs_le.mp hre_diff).2]) him_lo) ?_
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) him_hi 12) (by positivity)
  have hc_in_strip : ‖riemannZeta₁ c‖ ≤ 24 * Real.exp 15 * ((3 * |t|) ^ (12 : ℕ)) := by
    have him_c : |c.im| = |t| := by simp [c]
    have hc_re1 : (-8 : ℝ) ≤ c.re := by simp [c]; norm_num
    have hc_re2 : c.re ≤ 12 := by simp [c]; norm_num
    have hb := norm_riemannZeta₁_vertical_strip_le hc_re1 hc_re2 (by rw [him_c]; linarith)
    rw [him_c] at hb
    exact le_trans hb (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 12) (by positivity))
  have hM8_eq : M8 = 24 * Real.exp 15 * ((3 * |t|) ^ (12 : ℕ)) := max_eq_right hc_in_strip
  have hs_im_ge10 : 10 ≤ |s.im| := by
    have hsc : ‖s - c‖ ≤ 5 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hs
    have him_diff : |s.im - t| ≤ 5 := by
      simpa [c] using le_trans (Complex.abs_im_le_norm (s - c)) hsc
    have htri := abs_sub_abs_le_abs_sub t s.im
    rw [abs_sub_comm] at htri; linarith
  have hs_ne1 : s ≠ 1 := fun h1 => by rw [h1] at hs_im_ge10; simp at hs_im_ge10; linarith
  have hz1_s_ne : riemannZeta₁ s ≠ 0 := by
    intro h0
    apply hzeta_ne
    rw [riemannZeta_eq_inv_sub_mul hs_ne1, h0, mul_zero]
  have hZ_all : ∀ z ∈ Metric.ball c 8, riemannZeta₁ z = 0 → z ∈ zetaZerosBall t := by
    intro z hz hz0
    have hzc : ‖z - c‖ < 8 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have him_diff : |z.im - t| < 8 := by
      simpa [c] using lt_of_le_of_lt (Complex.abs_im_le_norm (z - c)) hzc
    have hz_ne1 : z ≠ 1 := fun h1 => by rw [h1] at him_diff; simp at him_diff; linarith
    refine mem_zetaZerosBall_iff.mpr ⟨hz, ?_⟩
    rw [riemannZeta_eq_inv_sub_mul hz_ne1, hz0, mul_zero]
  have hbc := entire_logDeriv_sub_sum_zeros_le differentiable_riemannZeta₁ hfc_ne
    (le_max_left _ _) h_sphere8
    (fun ρ hρ => (mem_zetaZerosBall_iff.mp hρ).1) hZ_all s hs hz1_s_ne
  have hsum_congr : (∑ ρ ∈ zetaZerosBall t,
      ((analyticOrderNatAt riemannZeta₁ ρ : ℂ) / (s - ρ))) =
      ∑ ρ ∈ zetaZerosBall t, ((zetaZeroMult ρ : ℂ) / (s - ρ)) := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hb := (mem_zetaZerosBall_iff.mp hρ).1
    have hrc : ‖ρ - c‖ < 8 := by simpa [c, dist_eq_norm] using Metric.mem_ball.mp hb
    have him_diff : |ρ.im - t| < 8 := by
      simpa [c] using lt_of_le_of_lt (Complex.abs_im_le_norm (ρ - c)) hrc
    have hρ_ne1 : ρ ≠ 1 := fun h1 => by rw [h1] at him_diff; simp at him_diff; linarith
    rw [analyticOrderNatAt_riemannZeta₁_eq hρ_ne1]
  have hsum_nat_eq : (∑ ρ ∈ zetaZerosBall t, analyticOrderNatAt riemannZeta₁ ρ) =
      ∑ ρ ∈ zetaZerosBall t, zetaZeroMult ρ := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hb := (mem_zetaZerosBall_iff.mp hρ).1
    have hrc : ‖ρ - c‖ < 8 := by simpa [c, dist_eq_norm] using Metric.mem_ball.mp hb
    have him_diff : |ρ.im - t| < 8 := by
      simpa [c] using lt_of_le_of_lt (Complex.abs_im_le_norm (ρ - c)) hrc
    have hρ_ne1 : ρ ≠ 1 := fun h1 => by rw [h1] at him_diff; simp at him_diff; linarith
    exact analyticOrderNatAt_riemannZeta₁_eq hρ_ne1
  rw [hsum_congr, hsum_nat_eq] at hbc
  -- Relate `logDeriv riemannZeta s` and `logDeriv riemannZeta₁ s`!
  have hld_zeta : logDeriv riemannZeta s = -(s - 1)⁻¹ + logDeriv riemannZeta₁ s := by
    let p : ℂ → ℂ := fun w => w - 1
    have heq : (p * riemannZeta) =ᶠ[𝓝 s] riemannZeta₁ := by
      filter_upwards [isOpen_ne.mem_nhds hs_ne1] with w hw
      dsimp [p]
      rw [riemannZeta_eq_inv_sub_mul hw, mul_inv_cancel_left₀ (sub_ne_zero.mpr hw)]
    have hp_diff : DifferentiableAt ℂ p s :=
      differentiableAt_id.sub (differentiableAt_const (1 : ℂ))
    have hmul := logDeriv_mul s (show p s ≠ 0 from sub_ne_zero.mpr hs_ne1) hzeta_ne hp_diff
      (differentiableAt_riemannZeta hs_ne1)
    rw [(logDeriv_congr_nhds heq).eq_of_nhds] at hmul
    have hp_ld : logDeriv p s = (s - 1)⁻¹ := by
      dsimp [p]
      rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
    rw [hp_ld] at hmul
    linear_combination -hmul
  have hinv_le : ‖-(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_neg, norm_inv]
    have hge10 : 10 ≤ ‖s - 1‖ := by
      have him : |(s - 1).im| = |s.im| := by simp
      linarith [him, hs_im_ge10, Complex.abs_im_le_norm (s - 1)]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hlog_M8 : Real.log (M8 / ‖riemannZeta₁ c‖) ≤ 40 * Real.log |t| := by
    have h1 : M8 / ‖riemannZeta₁ c‖ ≤ M8 := div_le_self (by rw [hM8_eq]; positivity) hfc1
    refine le_trans (Real.log_le_log (div_pos (by rw [hM8_eq]; positivity) (by linarith)) h1) ?_
    rw [hM8_eq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos 15)), Real.log_exp, Real.log_pow,
      Real.log_mul (by norm_num) (by linarith)]
    have hlog24 : Real.log 24 ≤ 5 := by
      have : (24 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
      have h25 : (2 : ℝ) ^ (5 : ℕ) ≤ Real.exp 5 := by
        have hrw : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        rw [hrw]; exact pow_le_pow_left₀ zero_le_two (le_of_lt Real.exp_one_gt_two) 5
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr (le_trans this h25)
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    push_cast; linarith [hlogt_gt2]
  have hmult_le := sum_zetaZeroMult_ball_le ht
  rw [hld_zeta, show -(s - 1)⁻¹ + logDeriv riemannZeta₁ s -
      ∑ ρ ∈ zetaZerosBall t, ((zetaZeroMult ρ : ℂ) / (s - ρ)) =
      -(s - 1)⁻¹ + (logDeriv riemannZeta₁ s -
        ∑ ρ ∈ zetaZerosBall t, ((zetaZeroMult ρ : ℂ) / (s - ρ))) by ring]
  refine le_trans (norm_add_le _ _) ?_
  linarith [hinv_le, hbc, hmult_le, hlog_M8, hlogt_gt2]

/-- Discrete `(S.card + 1)`-grid pigeonhole: in any unit interval `[T, T + 1]`, finds `t` at distance
at least `1 / (2 * S.card + 2)` from every point of `S : Finset ℝ`. -/
theorem exists_grid_point_far_from_finset (T : ℝ) (S : Finset ℝ) :
    ∃ t ∈ Set.Icc T (T + 1), ∀ γ ∈ S,
      1 / (2 * (S.card : ℝ) + 2) ≤ |t - γ| := by
  let N : ℕ := S.card + 1
  have hN_pos : 0 < (N : ℝ) := by dsimp [N]; positivity
  let pt : ℕ → ℝ := fun j => T + (j : ℝ) / (N : ℝ)
  let δ : ℝ := 1 / (2 * (S.card : ℝ) + 2)
  have h2N : 2 * (N : ℝ) = 2 * (S.card : ℝ) + 2 := by dsimp [N]; push_cast; ring
  let bad : Finset ℕ := (Finset.range N).filter (fun j => ∃ γ ∈ S, |pt j - γ| < δ)
  have hbad_lt : bad.card < (Finset.range N).card := by
    let f : ℕ → ℝ := fun j => if h : ∃ γ ∈ S, |pt j - γ| < δ then Classical.choose h else 0
    have hf_maps : ∀ j ∈ bad, f j ∈ S := by
      intro j hj
      have hex := (Finset.mem_filter.mp hj).2
      dsimp [f]; simp only [hex, ↓reduceDIte]
      exact (Classical.choose_spec hex).1
    have hf_inj : Set.InjOn f bad := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hex₁ := (Finset.mem_filter.mp hj₁).2
      have hex₂ := (Finset.mem_filter.mp hj₂).2
      have hd₁ : |pt j₁ - f j₁| < δ := by
        dsimp [f]; simp only [hex₁, ↓reduceDIte]; exact (Classical.choose_spec hex₁).2
      have hd₂ : |pt j₂ - f j₂| < δ := by
        dsimp [f]; simp only [hex₂, ↓reduceDIte]; exact (Classical.choose_spec hex₂).2
      rw [← heq] at hd₂
      have hdiff_lt : |pt j₁ - pt j₂| < 1 / (N : ℝ) := by
        have htri : |pt j₁ - pt j₂| ≤ |pt j₁ - f j₁| + |pt j₂ - f j₁| := by
          have := abs_sub_le (pt j₁) (f j₁) (pt j₂)
          rwa [abs_sub_comm (f j₁) (pt j₂)] at this
        have hsum : 2 * δ = 1 / (N : ℝ) := by dsimp [δ]; rw [← h2N]; ring
        linarith
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonpos (by linarith)]; linarith
        · have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      have hpt_diff : |pt j₁ - pt j₂| = |(j₁ : ℝ) - (j₂ : ℝ)| / (N : ℝ) := by
        dsimp [pt]
        have hrw : T + (j₁ : ℝ) / (N : ℝ) - (T + (j₂ : ℝ) / (N : ℝ)) =
            ((j₁ : ℝ) - (j₂ : ℝ)) / (N : ℝ) := by ring
        rw [hrw, abs_div, abs_of_pos hN_pos]
      rw [hpt_diff, div_lt_div_iff_of_pos_right hN_pos] at hdiff_lt
      linarith
    have hcard_le := Finset.card_le_card_of_injOn f hf_maps hf_inj
    rw [Finset.card_range]
    dsimp [N]
    omega
  obtain ⟨j₀, hj₀_range, hj₀_good⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨pt j₀, ?_, ?_⟩
  · have hj₀_le : (j₀ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_of_lt (Finset.mem_range.mp hj₀_range)
    exact ⟨by dsimp [pt]; exact le_add_of_nonneg_right (by positivity),
      by dsimp [pt]; linarith [(div_le_one hN_pos).mpr hj₀_le]⟩
  · intro γ hγ
    by_contra hlt
    exact hj₀_good (Finset.mem_filter.mpr ⟨hj₀_range, ⟨γ, hγ, lt_of_not_ge hlt⟩⟩)

/-- Standalone continuity of a single complex pole along a horizontal line via `HasDerivAt`. -/
private lemma continuous_pole_complex (m : ℕ) (t : ℝ) (ρ : ℂ) (hβ : t - ρ.im ≠ 0) :
    Continuous (fun σ : ℝ => (m : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ρ)) := by
  have hne : ∀ σ : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I - ρ ≠ 0 := fun σ h0 => by
    have him : (((σ : ℂ) + (t : ℂ) * Complex.I - ρ)).im = 0 := by rw [h0]; simp
    simp at him
    exact hβ (by linarith)
  refine continuous_iff_continuousAt.mpr fun σ => ?_
  have hd_den : HasDerivAt (fun u : ℝ => (u : ℂ) + (t : ℂ) * Complex.I - ρ) 1 σ := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := σ)).add_const ((t : ℂ) * Complex.I)).sub_const ρ
  have hd := (hd_den.inv (hne σ)).const_mul (m : ℂ)
  simpa only [div_eq_mul_inv, Pi.inv_apply] using hd.continuousAt

/-- Standalone continuity of the imaginary part of a single pole along a horizontal line. -/
private lemma continuous_pole_im (m : ℕ) (t : ℝ) (ρ : ℂ) (hβ : t - ρ.im ≠ 0) :
    Continuous (fun σ : ℝ => (((m : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ρ))).im) :=
  Complex.continuous_im.comp (continuous_pole_complex m t ρ hβ)

/-- Standalone Backlund `arctan` bound for a single horizontal pole integral. -/
private lemma abs_integral_pole_im_le (m : ℕ) (t : ℝ) (ρ : ℂ) (hβ : t - ρ.im ≠ 0) :
    |∫ σ in (1 / 2 : ℝ)..2, (((m : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ρ))).im| ≤
      Real.pi * (m : ℝ) := by
  let β : ℝ := t - ρ.im
  have hpole_eq : ∀ σ : ℝ, (((m : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ρ))).im =
      -(m : ℝ) * (β / ((σ - ρ.re) ^ (2 : ℕ) + β ^ (2 : ℕ))) := by
    intro σ
    have hw : (σ : ℂ) + (t : ℂ) * Complex.I - ρ =
        ((σ - ρ.re : ℝ) : ℂ) + (β : ℂ) * Complex.I := by
      dsimp [β]; apply Complex.ext <;> simp
    rw [hw, Complex.div_im]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, zero_sub]
    have hre : (((σ - ρ.re : ℝ) : ℂ) + (β : ℂ) * Complex.I).re = σ - ρ.re := by simp
    have him : (((σ - ρ.re : ℝ) : ℂ) + (β : ℂ) * Complex.I).im = β := by simp
    rw [Complex.normSq_apply, hre, him]
    ring
  let F : ℝ → ℝ := fun σ => -(m : ℝ) * Real.arctan ((σ - ρ.re) / β)
  have h_ftc : (∫ σ in (1 / 2 : ℝ)..2, (((m : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ρ))).im) =
      F 2 - F (1 / 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
      (fun σ _ => ?_)
      ((continuous_pole_im m t ρ hβ).intervalIntegrable _ _)
    have hd1 : HasDerivAt (fun u : ℝ => (u - ρ.re) / β) (1 / β) σ := by
      simpa using ((hasDerivAt_id σ).sub_const ρ.re).div_const β
    have hd2 := ((Real.hasDerivAt_arctan' ((σ - ρ.re) / β)).comp σ hd1).const_mul (-(m : ℝ))
    refine hd2.congr_deriv ?_
    rw [hpole_eq σ]
    dsimp [β] at *
    field_simp [hβ]
    ring
  rw [h_ftc]
  dsimp [F]
  have hrw : -(m : ℝ) * Real.arctan ((2 - ρ.re) / β) -
      -(m : ℝ) * Real.arctan ((1 / 2 - ρ.re) / β) =
      (m : ℝ) * (Real.arctan ((1 / 2 - ρ.re) / β) - Real.arctan ((2 - ρ.re) / β)) := by
    ring
  rw [hrw, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have ha1 := Real.neg_pi_div_two_lt_arctan ((1 / 2 - ρ.re) / β)
  have ha2 := Real.arctan_lt_pi_div_two ((1 / 2 - ρ.re) / β)
  have hb1 := Real.neg_pi_div_two_lt_arctan ((2 - ρ.re) / β)
  have hb2 := Real.arctan_lt_pi_div_two ((2 - ρ.re) / β)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Good Horizontal Ordinate Selector (`exists_good_ordinate_in_Icc`)**:
For any `15 ≤ T`, there exists `t ∈ [T, T + 1]` such that along the entire horizontal segment
`σ ∈ [-1, 5]`:
1. `riemannZeta (σ + t * I) ≠ 0`,
2. `‖logDeriv riemannZeta (σ + t * I)‖ ≤ 90000 * (Real.log T) ^ 2`, and
3. Backlund's argument-variation integral satisfies
   `|∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (σ + t * I)).im| ≤ 2000 * Real.log T`! -/
theorem exists_good_ordinate_in_Icc {T : ℝ} (hT : 15 ≤ T) :
    ∃ t ∈ Set.Icc T (T + 1),
      (∀ σ ∈ Set.Icc (-1 : ℝ) 5, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) ∧
      (∀ σ ∈ Set.Icc (-1 : ℝ) 5,
        ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          90000 * ((Real.log T) ^ (2 : ℕ))) ∧
      |∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).im| ≤
        2000 * Real.log T := by
  let Z := zetaZerosBall T
  let S : Finset ℝ := Z.image Complex.im
  obtain ⟨t, ht_icc, ht_far⟩ := exists_grid_point_far_from_finset T S
  have habsT : |T| = T := abs_of_pos (by linarith)
  have hlogT_gt2 : 2 < Real.log T := by
    have he2 : Real.exp 2 < 15 := by
      have h3 : (Real.exp 1) ^ (2 : ℕ) < (3 : ℝ) ^ (2 : ℕ) :=
        pow_lt_pow_left₀ Real.exp_one_lt_three (le_of_lt (Real.exp_pos 1)) (by norm_num)
      have hrw : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hrw] at h3; norm_num at h3; linarith
    have hl := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le he2 hT)
    rwa [Real.log_exp] at hl
  have hmult_T : ((∑ ρ ∈ Z, zetaZeroMult ρ : ℕ) : ℝ) ≤ 200 * Real.log T := by
    have h := sum_zetaZeroMult_ball_le (t := T) (by rw [habsT]; exact hT)
    rwa [habsT] at h
  have hS_card : (S.card : ℝ) ≤ 200 * Real.log T := by
    have h1 : S.card ≤ Z.card := Finset.card_image_le
    have h2 : Z.card ≤ ∑ ρ ∈ Z, zetaZeroMult ρ := by
      have h_each : ∀ ρ ∈ Z, 1 ≤ zetaZeroMult ρ := by
        intro ρ hρ
        obtain ⟨hb, hz0⟩ := mem_zetaZerosBall_iff.mp hρ
        have hrc : ‖ρ - ((2 : ℂ) + (T : ℂ) * Complex.I)‖ < 8 := by
          simpa [dist_eq_norm] using Metric.mem_ball.mp hb
        have him_diff : |ρ.im - T| < 8 := by
          simpa using lt_of_le_of_lt
            (Complex.abs_im_le_norm (ρ - ((2 : ℂ) + (T : ℂ) * Complex.I))) hrc
        have hρ1 : ρ ≠ 1 := fun h1 => by rw [h1] at him_diff; simp at him_diff; linarith
        exact (zetaZeroMult_pos_iff hρ1).mpr hz0
      calc
        Z.card = ∑ _ρ ∈ Z, 1 := by simp
        _ ≤ ∑ ρ ∈ Z, zetaZeroMult ρ := Finset.sum_le_sum h_each
    exact le_trans (Nat.cast_le.mpr (le_trans h1 h2)) hmult_T
  -- Every `s = σ + t * I` (`σ ∈ [-1, 5], t ∈ [T, T+1]`) lies in `closedBall (2 + T * I) 5`!
  have hs_in_cb5 : ∀ σ ∈ Set.Icc (-1 : ℝ) 5,
      ((σ : ℂ) + (t : ℂ) * Complex.I) ∈ Metric.closedBall ((2 : ℂ) + (T : ℂ) * Complex.I) 5 := by
    intro σ hσ
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖((σ : ℂ) + (t : ℂ) * Complex.I) - ((2 : ℂ) + (T : ℂ) * Complex.I)‖ ^ (2 : ℕ) ≤
        5 ^ (2 : ℕ) := by
      have hre : (((σ : ℂ) + (t : ℂ) * Complex.I) - ((2 : ℂ) + (T : ℂ) * Complex.I)).re =
          σ - 2 := by simp
      have him : (((σ : ℂ) + (t : ℂ) * Complex.I) - ((2 : ℂ) + (T : ℂ) * Complex.I)).im =
          t - T := by simp
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have h1 : (σ - 2) * (σ - 2) ≤ 9 := by nlinarith [hσ.1, hσ.2]
      have h2 : (t - T) * (t - T) ≤ 1 := by nlinarith [ht_icc.1, ht_icc.2]
      nlinarith
    nlinarith [norm_nonneg (((σ : ℂ) + (t : ℂ) * Complex.I) - ((2 : ℂ) + (T : ℂ) * Complex.I))]
  -- 1. Nonvanishing along `[-1, 5] + t * I`
  have h_nz : ∀ σ ∈ Set.Icc (-1 : ℝ) 5, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro σ hσ hz0
    have hcb5 := hs_in_cb5 σ hσ
    have hb8 : ((σ : ℂ) + (t : ℂ) * Complex.I) ∈ Metric.ball ((2 : ℂ) + (T : ℂ) * Complex.I) 8 :=
      Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hcb5) (by norm_num))
    have hmemZ : ((σ : ℂ) + (t : ℂ) * Complex.I) ∈ Z := mem_zetaZerosBall_iff.mpr ⟨hb8, hz0⟩
    have ht_in_S : t ∈ S := by
      have him : (((σ : ℂ) + (t : ℂ) * Complex.I)).im = t := by simp
      exact him ▸ Finset.mem_image_of_mem Complex.im hmemZ
    have hpos_dist := ht_far t ht_in_S
    rw [sub_self, abs_zero] at hpos_dist
    have : 0 < 1 / (2 * (S.card : ℝ) + 2) := by positivity
    linarith
  -- 2. Horizontal `O((log T)^2)` bound on `[-1, 5] + t * I`
  have h_inv_dist : ∀ ρ ∈ Z, ∀ σ : ℝ,
      ‖((σ : ℂ) + (t : ℂ) * Complex.I - ρ)⁻¹‖ ≤ 402 * Real.log T := by
    intro ρ hρ σ
    have hγ_mem : ρ.im ∈ S := Finset.mem_image_of_mem Complex.im hρ
    have hfar := ht_far ρ.im hγ_mem
    have hpos_δ : 0 < 1 / (2 * (S.card : ℝ) + 2) := by positivity
    have hnorm_ge : 1 / (2 * (S.card : ℝ) + 2) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I - ρ‖ := by
      have him : (((σ : ℂ) + (t : ℂ) * Complex.I - ρ)).im = t - ρ.im := by simp
      have := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I - ρ)
      rw [him] at this
      exact le_trans hfar this
    rw [norm_inv]
    calc
      ‖(σ : ℂ) + (t : ℂ) * Complex.I - ρ‖⁻¹
        ≤ (1 / (2 * (S.card : ℝ) + 2))⁻¹ := inv_anti₀ hpos_δ hnorm_ge
      _ = 2 * (S.card : ℝ) + 2 := by rw [one_div, inv_inv]
      _ ≤ 2 * (200 * Real.log T) + 2 := by linarith [hS_card]
      _ ≤ 402 * Real.log T := by linarith [hlogT_gt2]
  have h_horiz : ∀ σ ∈ Set.Icc (-1 : ℝ) 5,
      ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        90000 * ((Real.log T) ^ (2 : ℕ)) := by
    intro σ hσ
    have hpf := logDeriv_riemannZeta_sub_sum_zeros_le (t := T) (by rw [habsT]; exact hT)
      (hs_in_cb5 σ hσ) (h_nz σ hσ)
    rw [habsT] at hpf
    have hsum_poles : ‖∑ ρ ∈ Z, ((zetaZeroMult ρ : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ρ))‖ ≤
        (200 * Real.log T) * (402 * Real.log T) := by
      calc
        ‖∑ ρ ∈ Z, ((zetaZeroMult ρ : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ρ))‖
          ≤ ∑ ρ ∈ Z, ‖(zetaZeroMult ρ : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ρ)‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ Z, ((zetaZeroMult ρ : ℝ) * (402 * Real.log T)) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            rw [div_eq_mul_inv, norm_mul, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (h_inv_dist ρ hρ σ) (Nat.cast_nonneg _)
        _ = ((∑ ρ ∈ Z, zetaZeroMult ρ : ℕ) : ℝ) * (402 * Real.log T) := by
            rw [← Finset.sum_mul, Nat.cast_sum]
        _ ≤ (200 * Real.log T) * (402 * Real.log T) :=
            mul_le_mul_of_nonneg_right hmult_T (by linarith [hlogT_gt2])
    have hsplit : logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) =
        (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) -
          ∑ ρ ∈ Z, ((zetaZeroMult ρ : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ρ))) +
        ∑ ρ ∈ Z, ((zetaZeroMult ρ : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ρ)) := by ring
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    nlinarith [hpf, hsum_poles, hlogT_gt2]
  -- 3. Backlund `arctan` bound `|∫_{1/2}^2 Im (ζ'/ζ(σ + t I)) dσ| ≤ 2000 * Real.log T`!
  refine ⟨t, ht_icc, h_nz, h_horiz, ?_⟩
  have hβ_ne_Z : ∀ ρ ∈ Z, t - ρ.im ≠ 0 := fun ρ hρ h0 => by
    have hfar := ht_far ρ.im (Finset.mem_image_of_mem Complex.im hρ)
    have hpos : 0 < 1 / (2 * (S.card : ℝ) + 2) := by positivity
    rw [h0, abs_zero] at hfar; linarith
  let seg : ℝ → ℂ := fun u => (u : ℂ) + (t : ℂ) * Complex.I
  have hseg_cont : Continuous seg := by
    clear * -; exact Complex.continuous_ofReal.add continuous_const
  have hcont_ld : ContinuousOn (fun σ : ℝ => logDeriv riemannZeta (seg σ))
      (Set.Icc (1 / 2 : ℝ) 2) := by
    intro σ hσ
    have hσ_mem : σ ∈ Set.Icc (-1 : ℝ) 5 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hz_ne1 : seg σ ≠ 1 := fun h1 => by
      have him : (seg σ).im = 0 := by rw [h1]; simp
      simp [seg] at him; linarith [ht_icc.1]
    have han_z : AnalyticAt ℂ riemannZeta (seg σ) := analyticOn_riemannZeta (seg σ) hz_ne1
    have hcont_z : ContinuousAt (logDeriv riemannZeta) (seg σ) :=
      han_z.deriv.continuousAt.div han_z.continuousAt (h_nz σ hσ_mem)
    exact (ContinuousAt.comp (f := seg) (g := logDeriv riemannZeta)
      hcont_z hseg_cont.continuousAt).continuousWithinAt
  let err : ℝ → ℝ := fun σ =>
    (logDeriv riemannZeta (seg σ) -
      ∑ ρ ∈ Z, ((zetaZeroMult ρ : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ρ))).im
  let poleIm : ℂ → ℝ → ℝ := fun ρ σ =>
    (((zetaZeroMult ρ : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ρ))).im
  have hcont_err : ContinuousOn err (Set.Icc (1 / 2 : ℝ) 2) := by
    have hsum_c : Continuous (fun σ : ℝ =>
        ∑ ρ ∈ Z, ((zetaZeroMult ρ : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ρ))) := by
      have key : ∀ (T₀ : Finset ℂ), (∀ ρ ∈ T₀, t - ρ.im ≠ 0) →
          Continuous (fun σ : ℝ =>
            ∑ ρ ∈ T₀, ((zetaZeroMult ρ : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - ρ))) := by
        intro T₀ hT₀
        induction T₀ using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuous_pole_complex (zetaZeroMult a) t a
            (hT₀ a (Finset.mem_insert_self a s))).add
            (ih fun ρ hρ => hT₀ ρ (Finset.mem_insert_of_mem hρ))
      exact key Z hβ_ne_Z
    exact Complex.continuous_im.comp_continuousOn (hcont_ld.sub hsum_c.continuousOn)
  have hint_split : (∫ σ in (1 / 2 : ℝ)..2,
      (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).im) =
      (∫ σ in (1 / 2 : ℝ)..2, err σ) +
        ∑ ρ ∈ Z, ∫ σ in (1 / 2 : ℝ)..2, poleIm ρ σ := by
    have hpt : ∀ σ : ℝ, (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).im =
        err σ + ∑ ρ ∈ Z, poleIm ρ σ := by
      intro σ
      dsimp [err, poleIm, seg]
      rw [← Complex.im_sum]
      simp
    simp_rw [hpt]
    have hi_err : IntervalIntegrable err volume (1 / 2) 2 := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
    have hi_poles : ∀ ρ ∈ Z, IntervalIntegrable (poleIm ρ) volume (1 / 2) 2 := fun ρ hρ =>
      (continuous_pole_im (zetaZeroMult ρ) t ρ (hβ_ne_Z ρ hρ)).intervalIntegrable _ _
    have hi_sum : IntervalIntegrable (fun σ : ℝ => ∑ ρ ∈ Z, poleIm ρ σ) volume (1 / 2) 2 := by
      have hfn : (∑ ρ ∈ Z, poleIm ρ) = (fun σ : ℝ => ∑ ρ ∈ Z, poleIm ρ σ) := by ext σ; simp
      rw [← hfn]
      exact IntervalIntegrable.sum Z hi_poles
    rw [intervalIntegral.integral_add hi_err hi_sum,
      intervalIntegral.integral_finsetSum hi_poles]
  -- Bound `|∫_{1/2}^2 err σ dσ| ≤ (3 / 2) * 600 * Real.log T = 900 * Real.log T`!
  have herr_int : |∫ σ in (1 / 2 : ℝ)..2, err σ| ≤ 900 * Real.log T := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 2 : ℝ)) (b := 2)
      (C := 600 * Real.log T) fun σ hσ => by
        rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ
        have hσ_mem : σ ∈ Set.Icc (-1 : ℝ) 5 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        have hpf := logDeriv_riemannZeta_sub_sum_zeros_le (t := T) (by rw [habsT]; exact hT)
          (hs_in_cb5 σ hσ_mem) (h_nz σ hσ_mem)
        rw [habsT] at hpf
        rw [Real.norm_eq_abs]
        exact le_trans (Complex.abs_im_le_norm _) hpf
    rw [Real.norm_eq_abs] at hnorm
    calc
      |∫ σ in (1 / 2 : ℝ)..2, err σ|
        ≤ (600 * Real.log T) * |2 - (1 / 2 : ℝ)| := hnorm
      _ = 900 * Real.log T := by norm_num; ring
  have hsum_poles_int : |∑ ρ ∈ Z, ∫ σ in (1 / 2 : ℝ)..2, poleIm ρ σ| ≤ 800 * Real.log T := by
    calc
      |∑ ρ ∈ Z, ∫ σ in (1 / 2 : ℝ)..2, poleIm ρ σ|
        ≤ ∑ ρ ∈ Z, |∫ σ in (1 / 2 : ℝ)..2, poleIm ρ σ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ρ ∈ Z, Real.pi * (zetaZeroMult ρ : ℝ) :=
          Finset.sum_le_sum fun ρ hρ =>
            abs_integral_pole_im_le (zetaZeroMult ρ) t ρ (hβ_ne_Z ρ hρ)
      _ = Real.pi * ((∑ ρ ∈ Z, zetaZeroMult ρ : ℕ) : ℝ) := by
          rw [← Finset.mul_sum, Nat.cast_sum]
      _ ≤ 4 * (200 * Real.log T) :=
          mul_le_mul Real.pi_le_four hmult_T (Nat.cast_nonneg _) (by norm_num)
      _ = 800 * Real.log T := by ring
  rw [hint_split]
  exact le_trans (abs_add_le _ _) (by linarith [herr_int, hsum_poles_int, hlogT_gt2])

end EntireBlaschkeJensen

end Kirila2020DiscreteMoments
