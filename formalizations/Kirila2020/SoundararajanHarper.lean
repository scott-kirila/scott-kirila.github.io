/-
Copyright (c) 2026 Scott Kirila. All rights reserved.
Released under Apache 2.0 license.

# Soundararajan (2009) & Harper (2013) Log-Derivative & Shifted-Log Inputs
(`Kirila2020.SoundararajanHarper`)

Proves unconditionally from Mathlib `v4.36.0`'s `riemannZeta` (parameterized solely over
`RiemannZetaZerosOnLine`) the complete Soundararajan (2009, *Annals of Mathematics* 170:2,
pp. 981–993) and Harper (2013, §2) inputs used in Proposition 3.1 and Section 7 of Kirila (2020,
*Mathematika* 66:2):
1. Horizontal real-calculus derivative of `log ‖f(σ + i t)‖` (zero `Complex.log` branch cuts) and
   open-neighborhood single- and double-pole Cauchy residue formulas on rectangles via `dslope`.
2. Global half-plane bound `‖digamma z‖ ≤ 3 log(‖z‖ + 2) + 12` (`1/2 ≤ z.re`) and quantitative
   finite-box Hadamard partial-fraction approximation for `Re (logDeriv riemannXi s)`.
3. Soundararajan's integrated Hadamard inequality (Eq. 3.5, `soundararajan_eq35`).
4. Quantitative finite-height Fejér–Perron kernel identity, half-integer left-contour reflection
   at `a_L = -(2K + 1/2)`, trivial-zero simplicity (`order ≤ 1`), and the unified master
   `log ‖ζ(σ₀ + i t)‖` upper bound proving both Soundararajan's Lemma 1 (Eq. 3.7) and Harper's
   shifted `log ‖ζ(1/2 + iγ + α)‖` inequality (Eq. 7.1).
-/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import Kirila2020.ZeroCountingRvM

noncomputable section
open scoped Classical ComplexConjugate Topology
open MeasureTheory

namespace Kirila2020DiscreteMoments

/-! ## Part 1: Horizontal `log ‖f‖` Derivative & Rectangle Double-Pole Cauchy Formulas -/

private lemma continuous_sum_finset_sh {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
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

private lemma integral_sum_finset_sh {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ y : ℝ in a..b, ∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y : ℝ in a..b, f i y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s ha ih =>
    have hstep : (fun y : ℝ => ∑ i ∈ insert i₀ s, f i y) =
        (fun y : ℝ => f i₀ y + ∑ i ∈ s, f i y) := by
      ext y; exact Finset.sum_insert ha
    have hc_s : Continuous (fun y : ℝ => ∑ i ∈ s, f i y) :=
      continuous_sum_finset_sh s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hstep, intervalIntegral.integral_add
      ((hf i₀ (Finset.mem_insert_self i₀ s)).intervalIntegrable a b)
      (hc_s.intervalIntegrable a b),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma continuousOn_sum_finset_real_sh {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun y : ℝ => ∑ i ∈ s, f i y) S := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) S)
  | @insert j r hj ihr =>
    have hs2 : (fun y : ℝ => ∑ i ∈ insert j r, f i y) =
        (fun y : ℝ => f j y + ∑ i ∈ r, f i y) := by
      ext y; exact Finset.sum_insert hj
    rw [hs2]
    exact (hf j (Finset.mem_insert_self j r)).add
      (ihr fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset_real_sh {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.uIcc a b)) :
    (∫ y : ℝ in a..b, ∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y : ℝ in a..b, f i y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s ha ih =>
    have hstep : (fun y : ℝ => ∑ i ∈ insert i₀ s, f i y) =
        (fun y : ℝ => f i₀ y + ∑ i ∈ s, f i y) := by
      ext y; exact Finset.sum_insert ha
    have hc_s : ContinuousOn (fun y : ℝ => ∑ i ∈ s, f i y) (Set.uIcc a b) :=
      continuousOn_sum_finset_real_sh s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hstep, intervalIntegral.integral_add
      ((hf i₀ (Finset.mem_insert_self i₀ s)).intervalIntegrable)
      hc_s.intervalIntegrable,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma continuous_one_div_sub_sh {γ : ℝ → ℂ} {q : ℂ}
    (hγ : Continuous γ) (hne : ∀ t, γ t ≠ q) :
    Continuous (fun t : ℝ => (1 : ℂ) / (γ t - q)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hc : ContinuousAt (fun u : ℝ => γ u - q) t := (hγ.sub continuous_const).continuousAt
  simpa only [one_div, Pi.inv_def] using hc.inv₀ (sub_ne_zero.mpr (hne t))

private lemma continuous_one_div_sub_sq_sh {γ : ℝ → ℂ} {q : ℂ}
    (hγ : Continuous γ) (hne : ∀ t, γ t ≠ q) :
    Continuous (fun t : ℝ => (1 : ℂ) / (γ t - q) ^ (2 : ℕ)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hc : ContinuousAt (fun u : ℝ => (γ u - q) ^ (2 : ℕ)) t :=
    ((hγ.sub continuous_const).pow 2).continuousAt
  simpa only [one_div, Pi.inv_def] using hc.inv₀ (pow_ne_zero 2 (sub_ne_zero.mpr (hne t)))

/-- Exact identity `Real.log ‖w‖ = (1 / 2) * Real.log (Complex.normSq w)` for all `w : ℂ` (including `0`). -/
private lemma log_norm_eq_half_log_normSq (w : ℂ) :
    Real.log ‖w‖ = (1 / 2 : ℝ) * Real.log (Complex.normSq w) := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [Complex.normSq_eq_norm_sq, Real.log_pow]
    ring

/-- Zero-diamond horizontal real/imaginary derivatives: for any `ℂ`-differentiable `f` at `σ + t * I`,
`u ↦ (f (u + t * I)).re` and `u ↦ (f (u + t * I)).im` have derivatives `(deriv f (σ + t * I)).re`
and `(deriv f (σ + t * I)).im` at `σ` (proved directly via `slope` without `NormedSpace ℝ ℂ` diamonds). -/
lemma hasDerivAt_re_im_horiz {f : ℂ → ℂ} {σ t : ℝ}
    (hd : DifferentiableAt ℂ f ((σ : ℂ) + (t : ℂ) * Complex.I)) :
    HasDerivAt (fun u : ℝ => (f ((u : ℂ) + (t : ℂ) * Complex.I)).re)
      (deriv f ((σ : ℂ) + (t : ℂ) * Complex.I)).re σ ∧
    HasDerivAt (fun u : ℝ => (f ((u : ℂ) + (t : ℂ) * Complex.I)).im)
      (deriv f ((σ : ℂ) + (t : ℂ) * Complex.I)).im σ := by
  let c : ℝ → ℂ := fun u => (u : ℂ) + (t : ℂ) * Complex.I
  have hc_cont : Continuous c := Complex.continuous_ofReal.add continuous_const
  have hc_sub : ∀ u : ℝ, c u - c σ = ((u - σ : ℝ) : ℂ) := fun u => by
    dsimp only [c]; push_cast; ring
  have hc_tend : Filter.Tendsto c (nhdsWithin σ ({σ}ᶜ)) (nhdsWithin (c σ) ({c σ}ᶜ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ σ)
    rw [Set.mem_compl_singleton_iff]
    intro heq
    have h0 : ((u - σ : ℝ) : ℂ) = 0 := by rw [← hc_sub u, sub_eq_zero.mpr heq]
    exact sub_ne_zero.mpr hu (Complex.ofReal_eq_zero.mp h0)
  have hsl_c : Filter.Tendsto (fun u : ℝ => slope f (c σ) (c u))
      (nhdsWithin σ ({σ}ᶜ)) (nhds (deriv f (c σ))) :=
    (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp hc_tend
  have hsl_eq : ∀ u : ℝ, slope f (c σ) (c u) =
      (((u - σ)⁻¹ : ℝ) : ℂ) * (f (c u) - f (c σ)) := fun u => by
    rw [slope_def_field, hc_sub u, Complex.ofReal_inv, div_eq_inv_mul]
  constructor
  · refine hasDerivAt_iff_tendsto_slope.mpr ?_
    refine (Complex.continuous_re.continuousAt.tendsto.comp hsl_c).congr fun u => ?_
    rw [Function.comp_apply, hsl_eq u, Complex.re_ofReal_mul, slope_def_field]
    dsimp only [c]
    rw [Complex.sub_re, inv_mul_eq_div]
  · refine hasDerivAt_iff_tendsto_slope.mpr ?_
    refine (Complex.continuous_im.continuousAt.tendsto.comp hsl_c).congr fun u => ?_
    rw [Function.comp_apply, hsl_eq u, Complex.im_ofReal_mul, slope_def_field]
    dsimp only [c]
    rw [Complex.sub_im, inv_mul_eq_div]

/-- Zero-branch-cut horizontal derivative: `(d / dσ) Real.log ‖f(σ + t * I)‖ = (logDeriv f (σ + t * I)).re`. -/
lemma hasDerivAt_log_norm_horiz {f : ℂ → ℂ} {σ t : ℝ}
    (hd : DifferentiableAt ℂ f ((σ : ℂ) + (t : ℂ) * Complex.I))
    (hnz : f ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.log ‖f ((u : ℂ) + (t : ℂ) * Complex.I)‖)
      (logDeriv f ((σ : ℂ) + (t : ℂ) * Complex.I)).re σ := by
  obtain ⟨hd_re, hd_im⟩ := hasDerivAt_re_im_horiz hd
  have hd_nsq : HasDerivAt (fun u : ℝ => Complex.normSq (f ((u : ℂ) + (t : ℂ) * Complex.I)))
      (2 * (f ((σ : ℂ) + (t : ℂ) * Complex.I)).re * (deriv f ((σ : ℂ) + (t : ℂ) * Complex.I)).re +
        2 * (f ((σ : ℂ) + (t : ℂ) * Complex.I)).im * (deriv f ((σ : ℂ) + (t : ℂ) * Complex.I)).im) σ := by
    have hfn : (fun u : ℝ => Complex.normSq (f ((u : ℂ) + (t : ℂ) * Complex.I))) =
        (fun u : ℝ => (f ((u : ℂ) + (t : ℂ) * Complex.I)).re ^ (2 : ℕ) +
          (f ((u : ℂ) + (t : ℂ) * Complex.I)).im ^ (2 : ℕ)) := by
      ext u; simp [Complex.normSq_apply, sq]
    rw [hfn]
    exact (((hd_re.pow 2).add (hd_im.pow 2)).congr_deriv (by ring))
  have hnsq_pos : 0 < Complex.normSq (f ((σ : ℂ) + (t : ℂ) * Complex.I)) := Complex.normSq_pos.mpr hnz
  have hd_log := (hd_nsq.log (ne_of_gt hnsq_pos)).const_mul (1 / 2 : ℝ)
  have hfn_log : (fun u : ℝ => Real.log ‖f ((u : ℂ) + (t : ℂ) * Complex.I)‖) =
      (fun u : ℝ => (1 / 2 : ℝ) * Real.log (Complex.normSq (f ((u : ℂ) + (t : ℂ) * Complex.I)))) := by
    ext u; exact log_norm_eq_half_log_normSq _
  rw [hfn_log]
  refine hd_log.congr_deriv ?_
  rw [logDeriv_apply, Complex.div_re]
  field_simp [ne_of_gt hnsq_pos]

/-- Single-pole Cauchy Integral Formula on `[a, b] × [c, d]` for `g` holomorphic on an open neighborhood `U`. -/
lemma rectBoundaryIntegral_div_sub_on {g : ℂ → ℂ} {U : Set ℂ}
    (hopen : IsOpen U) (hg : DifferentiableOn ℂ g U)
    {a b c d : ℝ} {s : ℂ} (hrect : Set.Icc a b ×ℂ Set.Icc c d ⊆ U)
    (ha : a < s.re) (hb : s.re < b) (hc : c < s.im) (hd : s.im < d) :
    rectBoundaryIntegral (fun z => g z / (z - s)) a b c d =
      2 * (Real.pi : ℂ) * Complex.I * g s := by
  have hab : a ≤ b := le_of_lt (lt_trans ha hb)
  have hcd : c ≤ d := le_of_lt (lt_trans hc hd)
  have han : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hopen
  have hd_ds : DifferentiableOn ℂ (dslope g s) (Set.Icc a b ×ℂ Set.Icc c d) :=
    ((han.dslope s).differentiableOn).mono hrect
  have hdecomp : ∀ z : ℂ, z ≠ s → g z / (z - s) = dslope g s z + g s * ((1 : ℂ) / (z - s)) := by
    intro z hne
    rw [dslope_of_ne g hne, slope_def_field]
    have hsub : z - s ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hsub]; ring
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (c : ℂ) * Complex.I ≠ s := fun x h => by
    have : (((x : ℂ) + (c : ℂ) * Complex.I)).im = s.im := congrArg Complex.im h
    simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + (d : ℂ) * Complex.I ≠ s := fun x h => by
    have : (((x : ℂ) + (d : ℂ) * Complex.I)).im = s.im := congrArg Complex.im h
    simp at this; linarith
  have hne_left : ∀ y : ℝ, (a : ℂ) + (y : ℂ) * Complex.I ≠ s := fun y h => by
    have : (((a : ℂ) + (y : ℂ) * Complex.I)).re = s.re := congrArg Complex.re h
    simp at this; linarith
  have hne_right : ∀ y : ℝ, (b : ℂ) + (y : ℂ) * Complex.I ≠ s := fun y h => by
    have : (((b : ℂ) + (y : ℂ) * Complex.I)).re = s.re := congrArg Complex.re h
    simp at this; linarith
  have hcongr := rectBoundaryIntegral_congr
    (f := fun z => g z / (z - s))
    (g := fun z => dslope g s z + g s * ((1 : ℂ) / (z - s)))
    (a := a) (b := b) (c := c) (d := d) hab hcd
    (fun x _ => hdecomp _ (hne_bot x))
    (fun x _ => hdecomp _ (hne_top x))
    (fun y _ => hdecomp _ (hne_left y))
    (fun y _ => hdecomp _ (hne_right y))
  have hc_h : Continuous (fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_t : Continuous (fun x : ℝ => (x : ℂ) + (d : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_l : Continuous (fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc_r : Continuous (fun y : ℝ => (b : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hm_b : ∀ x ∈ Set.Icc a b, (x : ℂ) + (c : ℂ) * Complex.I ∈ Set.Icc a b ×ℂ Set.Icc c d := by
    intro x hx; exact Complex.mem_reProdIm.mpr ⟨by simpa using hx, ⟨by simp, by simp [hcd]⟩⟩
  have hm_t : ∀ x ∈ Set.Icc a b, (x : ℂ) + (d : ℂ) * Complex.I ∈ Set.Icc a b ×ℂ Set.Icc c d := by
    intro x hx; exact Complex.mem_reProdIm.mpr ⟨by simpa using hx, ⟨by simp [hcd], by simp⟩⟩
  have hm_l : ∀ y ∈ Set.Icc c d, (a : ℂ) + (y : ℂ) * Complex.I ∈ Set.Icc a b ×ℂ Set.Icc c d := by
    intro y hy; exact Complex.mem_reProdIm.mpr ⟨⟨by simp, by simp [hab]⟩, by simpa using hy⟩
  have hm_r : ∀ y ∈ Set.Icc c d, (b : ℂ) + (y : ℂ) * Complex.I ∈ Set.Icc a b ×ℂ Set.Icc c d := by
    intro y hy; exact Complex.mem_reProdIm.mpr ⟨⟨by simp [hab], by simp⟩, by simpa using hy⟩
  have hp_cont : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ t, γ t ≠ s) →
      Continuous (fun t : ℝ => g s * ((1 : ℂ) / (γ t - s))) := fun hγ hne =>
    continuous_const.mul (continuous_one_div_sub_sh hγ hne)
  rw [hcongr, rectBoundaryIntegral_add
    (f := dslope g s) (g := fun z => g s * ((1 : ℂ) / (z - s)))
    (a := a) (b := b) (c := c) (d := d) hab hcd
    (hd_ds.continuousOn.comp hc_h.continuousOn hm_b)
    (hd_ds.continuousOn.comp hc_t.continuousOn hm_t)
    (hd_ds.continuousOn.comp hc_l.continuousOn hm_l)
    (hd_ds.continuousOn.comp hc_r.continuousOn hm_r)
    (hp_cont hc_h hne_bot).continuousOn
    (hp_cont hc_t hne_top).continuousOn
    (hp_cont hc_l hne_left).continuousOn
    (hp_cont hc_r hne_right).continuousOn,
    rectBoundaryIntegral_eq_zero_of_differentiableOn (a := a) (b := b) (c := c) (d := d) hab hcd hd_ds,
    zero_add, rectBoundaryIntegral_const_mul, rectBoundaryIntegral_inv_sub ha hb hc hd]
  ring

/-- Exact vanishing `rectBoundaryIntegral (fun z => 1 / (z - s)^2) a b c d = 0` for `s ∈ (a, b) × (c, d)`. -/
lemma rectBoundaryIntegral_inv_sub_sq {a b c d : ℝ} {s : ℂ}
    (ha : a < s.re) (hb : s.re < b) (hc : c < s.im) (hd : s.im < d) :
    rectBoundaryIntegral (fun z => (1 : ℂ) / (z - s) ^ (2 : ℕ)) a b c d = 0 := by
  have hhor : ∀ {y : ℝ}, y ≠ s.im →
      (∫ x : ℝ in a..b, (1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) - s) ^ (2 : ℕ)) =
        (-(((b : ℂ) + (y : ℂ) * Complex.I - s)⁻¹)) - (-(((a : ℂ) + (y : ℂ) * Complex.I - s)⁻¹)) := by
    intro y hy
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I - s ≠ 0 := fun x h0 => by
      have : (((x : ℂ) + (y : ℂ) * Complex.I - s)).im = 0 := by rw [h0]; simp
      simp at this; exact hy (sub_eq_zero.mp this)
    have hder : ∀ x : ℝ, HasDerivAt (fun u : ℝ => -(((u : ℂ) + (y : ℂ) * Complex.I - s)⁻¹))
        ((1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) - s) ^ (2 : ℕ)) x := by
      intro x
      have hd_z : HasDerivAt (fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I - s) 1 x :=
        (((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * Complex.I)).sub_const s
      have hd_i : HasDerivAt (fun u : ℝ => (((u : ℂ) + (y : ℂ) * Complex.I - s)⁻¹))
          (-(1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I - s) ^ (2 : ℕ))) x :=
        hd_z.inv (hne x)
      exact (hd_i.neg).congr_deriv (by ring)
    have hcont : Continuous (fun x : ℝ => (1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) - s) ^ (2 : ℕ)) :=
      continuous_one_div_sub_sq_sh (Complex.continuous_ofReal.add continuous_const) fun x h => hne x (sub_eq_zero.mpr h)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) (hcont.intervalIntegrable a b)
  have hvert : ∀ {x : ℝ}, x ≠ s.re →
      (∫ y : ℝ in c..d, (1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) - s) ^ (2 : ℕ)) =
        (Complex.I * (((x : ℂ) + (d : ℂ) * Complex.I - s)⁻¹)) -
          (Complex.I * (((x : ℂ) + (c : ℂ) * Complex.I - s)⁻¹)) := by
    intro x hx
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * Complex.I - s ≠ 0 := fun y h0 => by
      have : (((x : ℂ) + (y : ℂ) * Complex.I - s)).re = 0 := by rw [h0]; simp
      simp at this; exact hx (sub_eq_zero.mp this)
    have hder : ∀ y : ℝ, HasDerivAt (fun v : ℝ => Complex.I * (((x : ℂ) + (v : ℂ) * Complex.I - s)⁻¹))
        ((1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) - s) ^ (2 : ℕ)) y := by
      intro y
      have hd_z : HasDerivAt (fun v : ℝ => (x : ℂ) + (v : ℂ) * Complex.I - s) Complex.I y := by
        have h1 : HasDerivAt (fun v : ℝ => (v : ℂ) * Complex.I) Complex.I y := by
          simpa using ((hasDerivAt_id y).ofReal_comp).mul_const Complex.I
        exact (h1.const_add (x : ℂ)).sub_const s
      have hd_i : HasDerivAt (fun v : ℝ => (((x : ℂ) + (v : ℂ) * Complex.I - s)⁻¹))
          (-Complex.I / (((x : ℂ) + (y : ℂ) * Complex.I - s) ^ (2 : ℕ))) y :=
        hd_z.inv (hne y)
      refine (hd_i.const_mul Complex.I).congr_deriv ?_
      have hI2 : Complex.I * (-Complex.I) = 1 := by simp
      calc Complex.I * (-Complex.I / (((x : ℂ) + (y : ℂ) * Complex.I - s) ^ (2 : ℕ)))
        _ = (Complex.I * (-Complex.I)) / (((x : ℂ) + (y : ℂ) * Complex.I) - s) ^ (2 : ℕ) := by ring
        _ = (1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) - s) ^ (2 : ℕ) := by rw [hI2]
    have hcont : Continuous (fun y : ℝ => (1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) - s) ^ (2 : ℕ)) :=
      continuous_one_div_sub_sq_sh (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun y h => hne y (sub_eq_zero.mpr h)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y) (hcont.intervalIntegrable c d)
  unfold rectBoundaryIntegral
  rw [hhor (ne_of_lt hc), hhor (ne_of_gt hd), hvert (ne_of_gt hb), hvert (ne_of_lt ha)]
  simp only [mul_sub, ← mul_assoc, Complex.I_mul_I]
  ring

/-- Double-pole Cauchy Integral Formula on `[a, b] × [c, d]` for `g` holomorphic on an open neighborhood `U`:
`rectBoundaryIntegral (fun z => g z / (z - s)^2) a b c d = 2 * π * I * deriv g s`. -/
lemma rectBoundaryIntegral_div_sub_sq_on {g : ℂ → ℂ} {U : Set ℂ}
    (hopen : IsOpen U) (hg : DifferentiableOn ℂ g U)
    {a b c d : ℝ} {s : ℂ} (hrect : Set.Icc a b ×ℂ Set.Icc c d ⊆ U)
    (ha : a < s.re) (hb : s.re < b) (hc : c < s.im) (hd : s.im < d) :
    rectBoundaryIntegral (fun z => g z / (z - s) ^ (2 : ℕ)) a b c d =
      2 * (Real.pi : ℂ) * Complex.I * deriv g s := by
  have hab : a ≤ b := le_of_lt (lt_trans ha hb)
  have hcd : c ≤ d := le_of_lt (lt_trans hc hd)
  have han : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hopen
  let g₂ : ℂ → ℂ := dslope (dslope g s) s
  have hd_g₂ : DifferentiableOn ℂ g₂ (Set.Icc a b ×ℂ Set.Icc c d) :=
    (((han.dslope s).dslope s).differentiableOn).mono hrect
  have hdecomp : ∀ z : ℂ, z ≠ s →
      g z / (z - s) ^ (2 : ℕ) =
        g₂ z + (deriv g s * ((1 : ℂ) / (z - s)) + g s * ((1 : ℂ) / (z - s) ^ (2 : ℕ))) := by
    intro z hne
    have h1 := sub_smul_dslope g s z
    have h2 := sub_smul_dslope (dslope g s) s z
    rw [dslope_same] at h2
    simp only [smul_eq_mul] at h1 h2
    have hsub : z - s ≠ 0 := sub_ne_zero.mpr hne
    have hgz : g z = g s + (z - s) * (deriv g s + (z - s) * g₂ z) := by
      dsimp [g₂]; linear_combination -h1 - (z - s) * h2
    rw [hgz]
    field_simp [hsub]; ring
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (c : ℂ) * Complex.I ≠ s := fun x h => by
    have : (((x : ℂ) + (c : ℂ) * Complex.I)).im = s.im := congrArg Complex.im h
    simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + (d : ℂ) * Complex.I ≠ s := fun x h => by
    have : (((x : ℂ) + (d : ℂ) * Complex.I)).im = s.im := congrArg Complex.im h
    simp at this; linarith
  have hne_left : ∀ y : ℝ, (a : ℂ) + (y : ℂ) * Complex.I ≠ s := fun y h => by
    have : (((a : ℂ) + (y : ℂ) * Complex.I)).re = s.re := congrArg Complex.re h
    simp at this; linarith
  have hne_right : ∀ y : ℝ, (b : ℂ) + (y : ℂ) * Complex.I ≠ s := fun y h => by
    have : (((b : ℂ) + (y : ℂ) * Complex.I)).re = s.re := congrArg Complex.re h
    simp at this; linarith
  have hc_h : Continuous (fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_t : Continuous (fun x : ℝ => (x : ℂ) + (d : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_l : Continuous (fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc_r : Continuous (fun y : ℝ => (b : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hm_b : ∀ x ∈ Set.Icc a b, (x : ℂ) + (c : ℂ) * Complex.I ∈ Set.Icc a b ×ℂ Set.Icc c d := by
    intro x hx; exact Complex.mem_reProdIm.mpr ⟨by simpa using hx, ⟨by simp, by simp [hcd]⟩⟩
  have hm_t : ∀ x ∈ Set.Icc a b, (x : ℂ) + (d : ℂ) * Complex.I ∈ Set.Icc a b ×ℂ Set.Icc c d := by
    intro x hx; exact Complex.mem_reProdIm.mpr ⟨by simpa using hx, ⟨by simp [hcd], by simp⟩⟩
  have hm_l : ∀ y ∈ Set.Icc c d, (a : ℂ) + (y : ℂ) * Complex.I ∈ Set.Icc a b ×ℂ Set.Icc c d := by
    intro y hy; exact Complex.mem_reProdIm.mpr ⟨⟨by simp, by simp [hab]⟩, by simpa using hy⟩
  have hm_r : ∀ y ∈ Set.Icc c d, (b : ℂ) + (y : ℂ) * Complex.I ∈ Set.Icc a b ×ℂ Set.Icc c d := by
    intro y hy; exact Complex.mem_reProdIm.mpr ⟨⟨by simp [hab], by simp⟩, by simpa using hy⟩
  have hp1_cont : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ t, γ t ≠ s) →
      Continuous (fun t : ℝ => deriv g s * ((1 : ℂ) / (γ t - s))) := fun hγ hne =>
    continuous_const.mul (continuous_one_div_sub_sh hγ hne)
  have hp2_cont : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ t, γ t ≠ s) →
      Continuous (fun t : ℝ => g s * ((1 : ℂ) / (γ t - s) ^ (2 : ℕ))) := fun hγ hne =>
    continuous_const.mul (continuous_one_div_sub_sq_sh hγ hne)
  have hcongr := rectBoundaryIntegral_congr
    (f := fun z => g z / (z - s) ^ (2 : ℕ))
    (g := fun z => g₂ z + (deriv g s * ((1 : ℂ) / (z - s)) + g s * ((1 : ℂ) / (z - s) ^ (2 : ℕ))))
    (a := a) (b := b) (c := c) (d := d) hab hcd
    (fun x _ => hdecomp _ (hne_bot x))
    (fun x _ => hdecomp _ (hne_top x))
    (fun y _ => hdecomp _ (hne_left y))
    (fun y _ => hdecomp _ (hne_right y))
  rw [hcongr, rectBoundaryIntegral_add
    (f := g₂)
    (g := fun z => deriv g s * ((1 : ℂ) / (z - s)) + g s * ((1 : ℂ) / (z - s) ^ (2 : ℕ)))
    (a := a) (b := b) (c := c) (d := d) hab hcd
    (hd_g₂.continuousOn.comp hc_h.continuousOn hm_b)
    (hd_g₂.continuousOn.comp hc_t.continuousOn hm_t)
    (hd_g₂.continuousOn.comp hc_l.continuousOn hm_l)
    (hd_g₂.continuousOn.comp hc_r.continuousOn hm_r)
    ((hp1_cont hc_h hne_bot).add (hp2_cont hc_h hne_bot)).continuousOn
    ((hp1_cont hc_t hne_top).add (hp2_cont hc_t hne_top)).continuousOn
    ((hp1_cont hc_l hne_left).add (hp2_cont hc_l hne_left)).continuousOn
    ((hp1_cont hc_r hne_right).add (hp2_cont hc_r hne_right)).continuousOn,
    rectBoundaryIntegral_eq_zero_of_differentiableOn (a := a) (b := b) (c := c) (d := d) hab hcd hd_g₂,
    zero_add,
    rectBoundaryIntegral_add
      (f := fun z => deriv g s * ((1 : ℂ) / (z - s)))
      (g := fun z => g s * ((1 : ℂ) / (z - s) ^ (2 : ℕ)))
      (a := a) (b := b) (c := c) (d := d) hab hcd
      (hp1_cont hc_h hne_bot).continuousOn
      (hp1_cont hc_t hne_top).continuousOn
      (hp1_cont hc_l hne_left).continuousOn
      (hp1_cont hc_r hne_right).continuousOn
      (hp2_cont hc_h hne_bot).continuousOn
      (hp2_cont hc_t hne_top).continuousOn
      (hp2_cont hc_l hne_left).continuousOn
      (hp2_cont hc_r hne_right).continuousOn,
    rectBoundaryIntegral_const_mul, rectBoundaryIntegral_const_mul,
    rectBoundaryIntegral_inv_sub ha hb hc hd,
    rectBoundaryIntegral_inv_sub_sq ha hb hc hd]
  ring

/-- Two distinct interior simple poles cancel around `[a, b] × [c, d]`:
`rectBoundaryIntegral (fun z => (1 / (z - ρ)) * (1 / (z - s))) a b c d = 0`. -/
lemma rectBoundaryIntegral_inv_mul_inv_sub {a b c d : ℝ} {ρ s : ℂ}
    (hρs : ρ ≠ s)
    (hρ : a < ρ.re ∧ ρ.re < b ∧ c < ρ.im ∧ ρ.im < d)
    (hs : a < s.re ∧ s.re < b ∧ c < s.im ∧ s.im < d) :
    rectBoundaryIntegral (fun z => ((1 : ℂ) / (z - ρ)) * ((1 : ℂ) / (z - s))) a b c d = 0 := by
  have hab : a ≤ b := le_of_lt (lt_trans hs.1 hs.2.1)
  have hcd : c ≤ d := le_of_lt (lt_trans hs.2.2.1 hs.2.2.2)
  have hpf : ∀ z : ℂ, z ≠ ρ → z ≠ s →
      ((1 : ℂ) / (z - ρ)) * ((1 : ℂ) / (z - s)) =
        ((1 : ℂ) / (ρ - s)) * ((1 : ℂ) / (z - ρ)) + (-(1 : ℂ) / (ρ - s)) * ((1 : ℂ) / (z - s)) := by
    intro z hzρ hzs
    have h1 : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
    have h2 : z - s ≠ 0 := sub_ne_zero.mpr hzs
    have h3 : ρ - s ≠ 0 := sub_ne_zero.mpr hρs
    field_simp [h1, h2, h3]; ring
  have hne_b : ∀ q : ℂ, c < q.im → ∀ x : ℝ, (x : ℂ) + (c : ℂ) * Complex.I ≠ q := fun q h x heq => by
    have : (((x : ℂ) + (c : ℂ) * Complex.I)).im = q.im := congrArg Complex.im heq
    simp at this; linarith
  have hne_t : ∀ q : ℂ, q.im < d → ∀ x : ℝ, (x : ℂ) + (d : ℂ) * Complex.I ≠ q := fun q h x heq => by
    have : (((x : ℂ) + (d : ℂ) * Complex.I)).im = q.im := congrArg Complex.im heq
    simp at this; linarith
  have hne_l : ∀ q : ℂ, a < q.re → ∀ y : ℝ, (a : ℂ) + (y : ℂ) * Complex.I ≠ q := fun q h y heq => by
    have : (((a : ℂ) + (y : ℂ) * Complex.I)).re = q.re := congrArg Complex.re heq
    simp at this; linarith
  have hne_r : ∀ q : ℂ, q.re < b → ∀ y : ℝ, (b : ℂ) + (y : ℂ) * Complex.I ≠ q := fun q h y heq => by
    have : (((b : ℂ) + (y : ℂ) * Complex.I)).re = q.re := congrArg Complex.re heq
    simp at this; linarith
  have hc_h : Continuous (fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_t : Continuous (fun x : ℝ => (x : ℂ) + (d : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_l : Continuous (fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc_r : Continuous (fun y : ℝ => (b : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hp_cont : ∀ (α q : ℂ) {γ : ℝ → ℂ}, Continuous γ → (∀ t, γ t ≠ q) →
      Continuous (fun t : ℝ => α * ((1 : ℂ) / (γ t - q))) := by
    intro α q γ hγ hne
    exact continuous_const.mul (continuous_one_div_sub_sh hγ hne)
  rw [rectBoundaryIntegral_congr
    (f := fun z => ((1 : ℂ) / (z - ρ)) * ((1 : ℂ) / (z - s)))
    (g := fun z => ((1 : ℂ) / (ρ - s)) * ((1 : ℂ) / (z - ρ)) + (-(1 : ℂ) / (ρ - s)) * ((1 : ℂ) / (z - s)))
    (a := a) (b := b) (c := c) (d := d) hab hcd
    (fun x _ => hpf _ (hne_b ρ hρ.2.2.1 x) (hne_b s hs.2.2.1 x))
    (fun x _ => hpf _ (hne_t ρ hρ.2.2.2 x) (hne_t s hs.2.2.2 x))
    (fun y _ => hpf _ (hne_l ρ hρ.1 y) (hne_l s hs.1 y))
    (fun y _ => hpf _ (hne_r ρ hρ.2.1 y) (hne_r s hs.2.1 y)),
    rectBoundaryIntegral_add
      (f := fun z => ((1 : ℂ) / (ρ - s)) * ((1 : ℂ) / (z - ρ)))
      (g := fun z => (-(1 : ℂ) / (ρ - s)) * ((1 : ℂ) / (z - s)))
      (a := a) (b := b) (c := c) (d := d) hab hcd
      (hp_cont _ ρ hc_h (hne_b ρ hρ.2.2.1)).continuousOn
      (hp_cont _ ρ hc_t (hne_t ρ hρ.2.2.2)).continuousOn
      (hp_cont _ ρ hc_l (hne_l ρ hρ.1)).continuousOn
      (hp_cont _ ρ hc_r (hne_r ρ hρ.2.1)).continuousOn
      (hp_cont _ s hc_h (hne_b s hs.2.2.1)).continuousOn
      (hp_cont _ s hc_t (hne_t s hs.2.2.2)).continuousOn
      (hp_cont _ s hc_l (hne_l s hs.1)).continuousOn
      (hp_cont _ s hc_r (hne_r s hs.2.1)).continuousOn,
    rectBoundaryIntegral_const_mul, rectBoundaryIntegral_const_mul,
    rectBoundaryIntegral_inv_sub hρ.1 hρ.2.1 hρ.2.2.1 hρ.2.2.2,
    rectBoundaryIntegral_inv_sub hs.1 hs.2.1 hs.2.2.1 hs.2.2.2]
  ring

/-- Product `(1 / (z - ρ)) * (1 / (z - s)^2)` of distinct interior simple and double poles vanishes around `[a, b] × [c, d]`. -/
lemma rectBoundaryIntegral_inv_mul_inv_sub_sq {a b c d : ℝ} {ρ s : ℂ}
    (hρs : ρ ≠ s)
    (hρ : a < ρ.re ∧ ρ.re < b ∧ c < ρ.im ∧ ρ.im < d)
    (hs : a < s.re ∧ s.re < b ∧ c < s.im ∧ s.im < d) :
    rectBoundaryIntegral (fun z => ((1 : ℂ) / (z - ρ)) * ((1 : ℂ) / (z - s) ^ (2 : ℕ))) a b c d = 0 := by
  have hab : a ≤ b := le_of_lt (lt_trans hs.1 hs.2.1)
  have hcd : c ≤ d := le_of_lt (lt_trans hs.2.2.1 hs.2.2.2)
  let c₁ : ℂ := (1 : ℂ) / (ρ - s) ^ (2 : ℕ)
  let c₂ : ℂ := -(1 : ℂ) / (ρ - s)
  have hpf : ∀ z : ℂ, z ≠ ρ → z ≠ s →
      ((1 : ℂ) / (z - ρ)) * ((1 : ℂ) / (z - s) ^ (2 : ℕ)) =
        c₁ * ((1 : ℂ) / (z - ρ)) + ((-c₁) * ((1 : ℂ) / (z - s)) + c₂ * ((1 : ℂ) / (z - s) ^ (2 : ℕ))) := by
    intro z hzρ hzs
    dsimp [c₁, c₂]
    have h1 : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
    have h2 : z - s ≠ 0 := sub_ne_zero.mpr hzs
    have h3 : ρ - s ≠ 0 := sub_ne_zero.mpr hρs
    field_simp [h1, h2, h3]; ring
  have hne_b : ∀ q : ℂ, c < q.im → ∀ x : ℝ, (x : ℂ) + (c : ℂ) * Complex.I ≠ q := fun q h x heq => by
    have : (((x : ℂ) + (c : ℂ) * Complex.I)).im = q.im := congrArg Complex.im heq
    simp at this; linarith
  have hne_t : ∀ q : ℂ, q.im < d → ∀ x : ℝ, (x : ℂ) + (d : ℂ) * Complex.I ≠ q := fun q h x heq => by
    have : (((x : ℂ) + (d : ℂ) * Complex.I)).im = q.im := congrArg Complex.im heq
    simp at this; linarith
  have hne_l : ∀ q : ℂ, a < q.re → ∀ y : ℝ, (a : ℂ) + (y : ℂ) * Complex.I ≠ q := fun q h y heq => by
    have : (((a : ℂ) + (y : ℂ) * Complex.I)).re = q.re := congrArg Complex.re heq
    simp at this; linarith
  have hne_r : ∀ q : ℂ, q.re < b → ∀ y : ℝ, (b : ℂ) + (y : ℂ) * Complex.I ≠ q := fun q h y heq => by
    have : (((b : ℂ) + (y : ℂ) * Complex.I)).re = q.re := congrArg Complex.re heq
    simp at this; linarith
  have hc_h : Continuous (fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_t : Continuous (fun x : ℝ => (x : ℂ) + (d : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_l : Continuous (fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc_r : Continuous (fun y : ℝ => (b : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hp1 : ∀ (α q : ℂ) {γ : ℝ → ℂ}, Continuous γ → (∀ t, γ t ≠ q) →
      Continuous (fun t : ℝ => α * ((1 : ℂ) / (γ t - q))) := by
    intro α q γ hγ hne
    exact continuous_const.mul (continuous_one_div_sub_sh hγ hne)
  have hp2 : ∀ (α q : ℂ) {γ : ℝ → ℂ}, Continuous γ → (∀ t, γ t ≠ q) →
      Continuous (fun t : ℝ => α * ((1 : ℂ) / (γ t - q) ^ (2 : ℕ))) := by
    intro α q γ hγ hne
    exact continuous_const.mul (continuous_one_div_sub_sq_sh hγ hne)
  rw [rectBoundaryIntegral_congr
    (f := fun z => ((1 : ℂ) / (z - ρ)) * ((1 : ℂ) / (z - s) ^ (2 : ℕ)))
    (g := fun z => c₁ * ((1 : ℂ) / (z - ρ)) + ((-c₁) * ((1 : ℂ) / (z - s)) + c₂ * ((1 : ℂ) / (z - s) ^ (2 : ℕ))))
    (a := a) (b := b) (c := c) (d := d) hab hcd
    (fun x _ => hpf _ (hne_b ρ hρ.2.2.1 x) (hne_b s hs.2.2.1 x))
    (fun x _ => hpf _ (hne_t ρ hρ.2.2.2 x) (hne_t s hs.2.2.2 x))
    (fun y _ => hpf _ (hne_l ρ hρ.1 y) (hne_l s hs.1 y))
    (fun y _ => hpf _ (hne_r ρ hρ.2.1 y) (hne_r s hs.2.1 y)),
    rectBoundaryIntegral_add
      (f := fun z => c₁ * ((1 : ℂ) / (z - ρ)))
      (g := fun z => (-c₁) * ((1 : ℂ) / (z - s)) + c₂ * ((1 : ℂ) / (z - s) ^ (2 : ℕ)))
      (a := a) (b := b) (c := c) (d := d) hab hcd
      (hp1 c₁ ρ hc_h (hne_b ρ hρ.2.2.1)).continuousOn
      (hp1 c₁ ρ hc_t (hne_t ρ hρ.2.2.2)).continuousOn
      (hp1 c₁ ρ hc_l (hne_l ρ hρ.1)).continuousOn
      (hp1 c₁ ρ hc_r (hne_r ρ hρ.2.1)).continuousOn
      ((hp1 (-c₁) s hc_h (hne_b s hs.2.2.1)).add (hp2 c₂ s hc_h (hne_b s hs.2.2.1))).continuousOn
      ((hp1 (-c₁) s hc_t (hne_t s hs.2.2.2)).add (hp2 c₂ s hc_t (hne_t s hs.2.2.2))).continuousOn
      ((hp1 (-c₁) s hc_l (hne_l s hs.1)).add (hp2 c₂ s hc_l (hne_l s hs.1))).continuousOn
      ((hp1 (-c₁) s hc_r (hne_r s hs.2.1)).add (hp2 c₂ s hc_r (hne_r s hs.2.1))).continuousOn,
    rectBoundaryIntegral_add
      (f := fun z => (-c₁) * ((1 : ℂ) / (z - s)))
      (g := fun z => c₂ * ((1 : ℂ) / (z - s) ^ (2 : ℕ)))
      (a := a) (b := b) (c := c) (d := d) hab hcd
      (hp1 (-c₁) s hc_h (hne_b s hs.2.2.1)).continuousOn
      (hp1 (-c₁) s hc_t (hne_t s hs.2.2.2)).continuousOn
      (hp1 (-c₁) s hc_l (hne_l s hs.1)).continuousOn
      (hp1 (-c₁) s hc_r (hne_r s hs.2.1)).continuousOn
      (hp2 c₂ s hc_h (hne_b s hs.2.2.1)).continuousOn
      (hp2 c₂ s hc_t (hne_t s hs.2.2.2)).continuousOn
      (hp2 c₂ s hc_l (hne_l s hs.1)).continuousOn
      (hp2 c₂ s hc_r (hne_r s hs.2.1)).continuousOn,
    rectBoundaryIntegral_const_mul, rectBoundaryIntegral_const_mul, rectBoundaryIntegral_const_mul,
    rectBoundaryIntegral_inv_sub hρ.1 hρ.2.1 hρ.2.2.1 hρ.2.2.2,
    rectBoundaryIntegral_inv_sub hs.1 hs.2.1 hs.2.2.1 hs.2.2.2,
    rectBoundaryIntegral_inv_sub_sq hs.1 hs.2.1 hs.2.2.1 hs.2.2.2]
  ring

/-! ## Part 2: Global Half-Plane `digamma` / `riemannXi` Bounds & Finite-Box Hadamard Formula -/

private lemma harmonic_sum_le_one_add_log (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (1 / ((k + 1 : ℕ) : ℝ)) ≤ 1 + Real.log ((m + 1 : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((d + 1 + 1 : ℕ) : ℝ) ≤
        Real.log ((d + 2 : ℕ) : ℝ) - Real.log ((d + 1 : ℕ) : ℝ) := by
      have h := div_one_add_le_log_one_add (u := 1 / ((d + 1 : ℕ) : ℝ)) (by positivity)
      have hlhs : (1 / ((d + 1 : ℕ) : ℝ)) / (1 + 1 / ((d + 1 : ℕ) : ℝ)) =
          1 / ((d + 1 + 1 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hd1_pos]; push_cast; ring
      have hrhs : 1 + 1 / ((d + 1 : ℕ) : ℝ) = ((d + 2 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hd1_pos]; push_cast; ring
      rw [hlhs, hrhs, Real.log_div (by positivity) (ne_of_gt hd1_pos)] at h
      exact h
    linarith [ih]

/-- Global right-half-plane bound `‖Complex.digamma z‖ ≤ 3 * Real.log (‖z‖ + 2) + 12` for all `z : ℂ`
with `(1 / 2 : ℝ) ≤ z.re` (including `z.im = 0` and arbitrarily large `z.re`). -/
theorem norm_digamma_le_of_half_le_re {z : ℂ} (hz : (1 / 2 : ℝ) ≤ z.re) :
    ‖Complex.digamma z‖ ≤ 3 * Real.log (‖z‖ + 2) + 12 := by
  have hz_pos : 0 < z.re := by linarith
  have hs := summable_digammaGaussTerm hz_pos
  rw [digamma_eq_gauss_tsum hz_pos]
  let N : ℕ := ⌈‖z‖⌉₊ + 1
  have hN_ge1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN_gt_z : ‖z‖ < (N : ℝ) := by
    dsimp [N]; push_cast; linarith [Nat.le_ceil ‖z‖]
  have hN_le_z2 : (N : ℝ) ≤ ‖z‖ + 2 := by
    dsimp [N]; push_cast
    linarith [Nat.ceil_lt_add_one (norm_nonneg z)]
  rw [← hs.sum_add_tsum_nat_add N]
  have h_head : ‖∑ k ∈ Finset.range N, digammaGaussTerm k z‖ ≤ 3 * (1 + Real.log (N : ℝ)) := by
    have hpt : ∀ k ∈ Finset.range N, ‖digammaGaussTerm k z‖ ≤ 3 / ((k + 1 : ℕ) : ℝ) := by
      intro k _
      unfold digammaGaussTerm
      have hre : (k : ℝ) + 1 / 2 ≤ ‖z + (k : ℂ)‖ :=
        le_trans (by simp; linarith) (Complex.re_le_norm (z + (k : ℂ)))
      have hn1 : ‖(1 : ℂ) / ((k : ℂ) + 1)‖ = 1 / ((k + 1 : ℕ) : ℝ) := by
        rw [norm_div, norm_one]
        have hc : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hn2 : ‖(1 : ℂ) / (z + (k : ℂ))‖ ≤ 2 / ((k + 1 : ℕ) : ℝ) := by
        rw [norm_div, norm_one]
        have h1 : 1 / ‖z + (k : ℂ)‖ ≤ 1 / ((k : ℝ) + 1 / 2) :=
          one_div_le_one_div_of_le (by positivity) hre
        have h2 : 1 / ((k : ℝ) + 1 / 2) ≤ 2 / ((k + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast; linarith
        exact le_trans h1 h2
      refine le_trans (norm_sub_le _ _) ?_
      have h123 : 1 / ((k + 1 : ℕ) : ℝ) + 2 / ((k + 1 : ℕ) : ℝ) = 3 / ((k + 1 : ℕ) : ℝ) := by ring
      linarith [hn1, hn2, h123]
    have hharm : ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ)) ≤ 1 + Real.log (N : ℝ) :=
      harmonic_sum_le_one_add_log ⌈‖z‖⌉₊
    calc
      ‖∑ k ∈ Finset.range N, digammaGaussTerm k z‖
        ≤ ∑ k ∈ Finset.range N, ‖digammaGaussTerm k z‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, (3 / ((k + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hpt
      _ = 3 * ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 3 * (1 + Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hharm (by norm_num)
  have h_tail : ‖∑' j : ℕ, digammaGaussTerm (j + N) z‖ ≤ 6 := by
    let maj : ℕ → ℝ := fun j => (2 * (N : ℝ)) *
      (1 / (((N + j : ℕ) : ℝ) - 1 / 2) - 1 / (((N + j : ℕ) : ℝ) + 1 / 2))
    have htele_sum : ∀ M : ℕ, ∑ j ∈ Finset.range M, maj j =
        (2 * (N : ℝ)) * (1 / ((N : ℝ) - 1 / 2) - 1 / (((N + M : ℕ) : ℝ) - 1 / 2)) := by
      intro M
      induction M with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        dsimp [maj]
        have heq_m : ((N + (m + 1) : ℕ) : ℝ) - 1 / 2 = ((N + m : ℕ) : ℝ) + 1 / 2 := by
          push_cast; ring
        rw [heq_m]; ring
    have hmaj_nn : ∀ j : ℕ, 0 ≤ maj j := by
      intro j; dsimp [maj]
      have hp1 : 0 < ((N + j : ℕ) : ℝ) - 1 / 2 := by
        have : (1 : ℝ) ≤ ((N + j : ℕ) : ℝ) := by exact_mod_cast le_trans hN_ge1 (Nat.le_add_right N j)
        linarith
      exact mul_nonneg (by positivity)
        (sub_nonneg.mpr (one_div_le_one_div_of_le hp1 (by linarith)))
    have hmaj_hasSum : HasSum maj ((2 * (N : ℝ)) * (1 / ((N : ℝ) - 1 / 2))) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg hmaj_nn]
      have ht0 : Filter.Tendsto (fun M : ℕ => 1 / (((N + M : ℕ) : ℝ) - 1 / 2)) Filter.atTop (nhds 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        rw [Filter.tendsto_atTop]
        intro B
        refine Filter.eventually_atTop.mpr ⟨⌈max B 0 + 1⌉₊, fun M hM => ?_⟩
        have hM_r : max B 0 + 1 ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hM)
        have hNM : (M : ℝ) ≤ ((N + M : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
        linarith [le_max_left B 0]
      have hc1 : Filter.Tendsto (fun _ : ℕ => 1 / ((N : ℝ) - 1 / 2)) Filter.atTop
          (nhds (1 / ((N : ℝ) - 1 / 2))) := tendsto_const_nhds
      have hlim : Filter.Tendsto
          (fun M : ℕ => (2 * (N : ℝ)) * (1 / ((N : ℝ) - 1 / 2) - 1 / (((N + M : ℕ) : ℝ) - 1 / 2)))
          Filter.atTop (nhds ((2 * (N : ℝ)) * (1 / ((N : ℝ) - 1 / 2)))) := by
        simpa using (hc1.sub ht0).const_mul (2 * (N : ℝ))
      exact hlim.congr fun M => (htele_sum M).symm
    have hterm_le : ∀ j : ℕ, ‖digammaGaussTerm (j + N) z‖ ≤ maj j := by
      intro j
      unfold digammaGaussTerm
      have hk1_ne : ((j + N : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j + N)
      have hre : ((N + j : ℕ) : ℝ) + 1 / 2 ≤ ‖z + ((j + N : ℕ) : ℂ)‖ :=
        le_trans (by simp; linarith) (Complex.re_le_norm (z + ((j + N : ℕ) : ℂ)))
      have hp1 : 0 < ((N + j : ℕ) : ℝ) - 1 / 2 := by
        have : (1 : ℝ) ≤ ((N + j : ℕ) : ℝ) := by exact_mod_cast le_trans hN_ge1 (Nat.le_add_right N j)
        linarith
      have hzk_ne : z + ((j + N : ℕ) : ℂ) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hre)
      have halg : (1 : ℂ) / (((j + N : ℕ) : ℂ) + 1) - 1 / (z + ((j + N : ℕ) : ℂ)) =
          (z - 1) / ((((j + N : ℕ) : ℂ) + 1) * (z + ((j + N : ℕ) : ℂ))) := by
        field_simp [hk1_ne, hzk_ne]; ring
      rw [halg, norm_div, norm_mul]
      have hnum : ‖z - 1‖ ≤ 2 * (N : ℝ) := by
        have h1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa using norm_sub_le z (1 : ℂ)
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
        linarith
      have hk1_ge : ((N + j : ℕ) : ℝ) - 1 / 2 ≤ ‖((j + N : ℕ) : ℂ) + 1‖ :=
        le_trans (by simp; linarith) (Complex.re_le_norm (((j + N : ℕ) : ℂ) + 1))
      have hmaj_eq : maj j = (2 * (N : ℝ)) /
          ((((N + j : ℕ) : ℝ) - 1 / 2) * (((N + j : ℕ) : ℝ) + 1 / 2)) := by
        dsimp [maj]
        rw [div_sub_div _ _ (ne_of_gt hp1) (by linarith)]
        ring
      rw [hmaj_eq]
      exact div_le_div₀ (by positivity) hnum (by positivity)
        (mul_le_mul hk1_ge hre (by linarith) (norm_nonneg _))
    have hs_shift : Summable (fun j : ℕ => ‖digammaGaussTerm (j + N) z‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj_hasSum.summable
    have hval_le : (2 * (N : ℝ)) * (1 / ((N : ℝ) - 1 / 2)) ≤ 6 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
      rw [mul_one_div, div_le_iff₀ (by linarith)]
      linarith
    exact le_trans (norm_tsum_le_tsum_norm hs_shift)
      (le_trans (hs_shift.tsum_le_tsum hterm_le hmaj_hasSum.summable)
        (le_trans (le_of_eq hmaj_hasSum.tsum_eq) hval_le))
  have hγ_le : ‖-(Real.eulerMascheroniConstant : ℂ)‖ ≤ 2 := by
    have hγ_pos : 0 < Real.eulerMascheroniConstant := by
      linarith [Real.one_half_lt_eulerMascheroniConstant]
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ_pos]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hlog_mono : Real.log (N : ℝ) ≤ Real.log (‖z‖ + 2) :=
    Real.log_le_log (by positivity) hN_le_z2
  rw [← add_assoc]
  have ht1 := norm_add_le (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range N, digammaGaussTerm k z)
    (∑' j : ℕ, digammaGaussTerm (j + N) z)
  have ht2 := norm_add_le (-(Real.eulerMascheroniConstant : ℂ))
    (∑ k ∈ Finset.range N, digammaGaussTerm k z)
  linarith

/-- Global right-half-plane bound `‖logDeriv riemannXi w‖ ≤ 2 * Real.log (‖w‖ + 4) + 25` for `2 ≤ w.re`. -/
lemma norm_logDeriv_riemannXi_le_of_two_le_re {w : ℂ} (hw : 2 ≤ w.re) :
    ‖logDeriv riemannXi w‖ ≤ 2 * Real.log (‖w‖ + 4) + 25 := by
  have hw_pos : 0 < w.re := by linarith
  have hw1 : w ≠ 1 := fun h => by rw [h] at hw; norm_num at hw
  have hzeta_nz := riemannZeta_ne_zero_of_one_le_re (s := w) (by linarith)
  rw [logDeriv_riemannXi_eq hw_pos hw1 hzeta_nz]
  have hb1 : ‖(1 : ℂ) / w‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le zero_lt_one (le_trans (by linarith) (Complex.re_le_norm w)) |>.trans (by norm_num)
  have hb2 : ‖(1 : ℂ) / (w - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have hre1 : (1 : ℝ) ≤ ‖w - 1‖ := le_trans (by simp; linarith) (Complex.re_le_norm (w - 1))
    exact (one_div_le_one_div_of_le zero_lt_one hre1).trans (by norm_num)
  have hb3 : ‖(1 / 2 : ℂ) * (Real.log Real.pi : ℂ)‖ ≤ 2 := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
    have hl : Real.log Real.pi ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos Real.pi_pos, Real.pi_le_four]
    linarith
  have hb4 : ‖(1 / 2 : ℂ) * Complex.digamma (w / 2)‖ ≤ (3 / 2) * Real.log (‖w‖ + 4) + 6 := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    have hd := norm_digamma_le_of_half_le_re (z := w / 2) (by simp; linarith)
    have hnw : ‖w / 2‖ + 2 ≤ ‖w‖ + 4 := by
      rw [norm_div, Complex.norm_ofNat]; linarith [norm_nonneg w]
    have hl : Real.log (‖w / 2‖ + 2) ≤ Real.log (‖w‖ + 4) :=
      Real.log_le_log (by positivity) hnw
    linarith
  have hb5 := norm_logDeriv_riemannZeta_le_of_two_le_re hw
  have hlog_nn : 0 ≤ Real.log (‖w‖ + 4) := Real.log_nonneg (by linarith [norm_nonneg w])
  have t1 := norm_add_le
    ((1 : ℂ) / w + 1 / (w - 1) - (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (w / 2))
    (logDeriv riemannZeta w)
  have t2 := norm_add_le
    ((1 : ℂ) / w + 1 / (w - 1) - (1 / 2 : ℂ) * (Real.log Real.pi : ℂ))
    ((1 / 2 : ℂ) * Complex.digamma (w / 2))
  have t3 := norm_sub_le ((1 : ℂ) / w + 1 / (w - 1)) ((1 / 2 : ℂ) * (Real.log Real.pi : ℂ))
  have t4 := norm_add_le ((1 : ℂ) / w) ((1 : ℂ) / (w - 1))
  linarith

/-- Reusable logarithmic-derivative decomposition for any factored entire function
`f z = (∏ ρ ∈ Z, (z - ρ) ^ m ρ) * h z` away from `Z` and `{z | h z = 0}`. -/
lemma logDeriv_factor_finset_decomp {f h : ℂ → ℂ} {Z : Finset ℂ} {m : ℂ → ℕ} {w : ℂ}
    (hh_diff : Differentiable ℂ h)
    (hh_eq : ∀ z : ℂ, f z = (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * h z)
    (hhw : h w ≠ 0) (hne_Z : ∀ ρ ∈ Z, w ≠ ρ) :
    logDeriv f w = (∑ ρ ∈ Z, (m ρ : ℂ) / (w - ρ)) + logDeriv h w := by
  let Z_pos := Z.filter (fun ρ => m ρ ≠ 0)
  have hprod_eq : ∀ z : ℂ,
      (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) = ∏ ρ ∈ Z_pos, (z - ρ) ^ (m ρ) := by
    intro z
    rw [← Finset.prod_filter_mul_prod_filter_not Z (fun ρ => m ρ ≠ 0)]
    have h1 : ∏ ρ ∈ Z.filter (fun ρ => ¬m ρ ≠ 0), (z - ρ) ^ (m ρ) = 1 :=
      Finset.prod_eq_one fun ρ hρ => by
        have hz0 : m ρ = 0 := Classical.not_not.mp (Finset.mem_filter.mp hρ).2
        simp [hz0]
    rw [h1, mul_one]
  have hf_fn : f = (fun z => ∏ ρ ∈ Z_pos, (z - ρ) ^ (m ρ)) * h := by
    ext z; simp [hh_eq z, hprod_eq z]
  have hp_ne : (∏ ρ ∈ Z_pos, (w - ρ) ^ (m ρ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ =>
      pow_ne_zero _ (sub_ne_zero.mpr (hne_Z ρ (Finset.mem_filter.mp hρ).1))
  have hp_diff : DifferentiableAt ℂ (fun z => ∏ ρ ∈ Z_pos, (z - ρ) ^ (m ρ)) w := by
    have key : ∀ T₀ : Finset ℂ, Differentiable ℂ (fun z => ∏ ρ ∈ T₀, (z - ρ) ^ (m ρ)) := by
      intro T₀; induction T₀ using Finset.induction_on with
      | empty => simp
      | @insert q r hqr ihr =>
        simp_rw [Finset.prod_insert hqr]
        exact (((differentiable_id (𝕜 := ℂ)).sub (differentiable_const q)).pow _).mul ihr
    exact (key Z_pos) w
  have hld_eq : logDeriv f w = logDeriv ((fun z => ∏ ρ ∈ Z_pos, (z - ρ) ^ (m ρ)) * h) w :=
    congrFun (congrArg logDeriv hf_fn) w
  rw [hld_eq, logDeriv_mul (f := fun z => ∏ ρ ∈ Z_pos, (z - ρ) ^ (m ρ))
    (g := h) w hp_ne hhw hp_diff (hh_diff w)]
  congr 1
  have hp := logDeriv_prod (x := w) (s := Z_pos)
    (f := fun ρ z => (z - ρ) ^ (m ρ))
    (fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hne_Z ρ (Finset.mem_filter.mp hρ).1)))
    (fun ρ _ => ((differentiableAt_id (x := w)).sub_const ρ).pow _)
  have hfn : (∏ ρ ∈ Z_pos, fun z => (z - ρ) ^ (m ρ)) =
      (fun z => ∏ ρ ∈ Z_pos, (z - ρ) ^ (m ρ)) := by ext z; simp
  rw [← hfn, hp]
  have hsum_pos : (∑ ρ ∈ Z_pos, logDeriv (fun z => (z - ρ) ^ (m ρ)) w) =
      ∑ ρ ∈ Z_pos, (m ρ : ℂ) / (w - ρ) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hpow := logDeriv_fun_pow ((differentiableAt_id (x := w)).sub_const ρ) (m ρ)
    dsimp [id] at hpow
    have hlin : logDeriv (fun z : ℂ => z - ρ) w = 1 / (w - ρ) := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'']
    rw [hpow, hlin]; ring
  rw [hsum_pos]; dsimp only [Z_pos]
  rw [← Finset.sum_filter_add_sum_filter_not Z (fun ρ => m ρ ≠ 0)]
  have h0 : ∑ ρ ∈ Z.filter (fun ρ => ¬m ρ ≠ 0), ((m ρ : ℂ) / (w - ρ)) = 0 :=
    Finset.sum_eq_zero fun ρ hρ => by
      have hz0 : m ρ = 0 := Classical.not_not.mp (Finset.mem_filter.mp hρ).2
      simp [hz0]
  rw [h0, add_zero]

/-- Symmetric finite zero set `Z_U = zetaZeroSetIoc 0 U ∪ conj(zetaZeroSetIoc 0 U)` of `riemannXi` in `|Im(ρ)| ≤ U`. -/
def xiZeroSetSymm (U : ℝ) : Finset ℂ :=
  zetaZeroSetIoc 0 U ∪ (zetaZeroSetIoc 0 U).image conj

private lemma xi_boundary_integrand_le
    {σ t U₀ U : ℝ}
    (hσ_gt : 1 / 2 < σ) (_hσ_le : σ ≤ 4) (ht_ge : 20 ≤ t)
    (hU₀_ge : 2 * t + 20 ≤ U₀) (hU_lo : U₀ ≤ U) (hU_hi : U ≤ U₀ + 1)
    (hnz_U : ∀ u ∈ Set.Icc (-1 : ℝ) 5, riemannZeta ((u : ℂ) + (U : ℂ) * Complex.I) ≠ 0)
    (hhor_U : ∀ u ∈ Set.Icc (-1 : ℝ) 5,
      ‖logDeriv riemannZeta ((u : ℂ) + (U : ℂ) * Complex.I)‖ ≤ 90000 * (Real.log U₀) ^ (2 : ℕ))
    {w : ℂ}
    (hw : (w.re = U ∧ |w.im| ≤ U) ∨ (w.re = -U ∧ |w.im| ≤ U) ∨
      (|w.re| ≤ U ∧ w.im = U) ∨ (|w.re| ≤ U ∧ w.im = -U)) :
    ‖logDeriv riemannXi w *
      ((1 : ℂ) / (w - ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        1 / (w - (((1 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)))‖ ≤
      (200000 * (Real.log U₀) ^ (2 : ℕ)) * (32 / (U₀ ^ (2 : ℕ))) := by
  have hU₀_ge60 : 60 ≤ U₀ := by linarith
  have hU_pos : 0 < U := by linarith
  have hlogU₀_ge1 : 1 ≤ Real.log U₀ := by
    have he1 : Real.exp 1 ≤ U₀ := by linarith [Real.exp_one_lt_three]
    have hl := Real.log_le_log (Real.exp_pos 1) he1
    rwa [Real.log_exp] at hl
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  let s' : ℂ := ((1 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hw_norm_le : ‖w‖ ≤ 2 * U := by
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ U + U := by rw [h1, abs_of_pos hU_pos]; linarith
        _ = 2 * U := by ring
    · calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ U + U := by rw [h1, abs_neg, abs_of_pos hU_pos]; linarith
        _ = 2 * U := by ring
    · calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ U + U := by rw [h2, abs_of_pos hU_pos]; linarith
        _ = 2 * U := by ring
    · calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ U + U := by rw [h2, abs_neg, abs_of_pos hU_pos]; linarith
        _ = 2 * U := by ring
  have hU₀_sq : 4 ≤ U₀ ^ (2 : ℕ) := by nlinarith [hU₀_ge60]
  have hlog_w4 : Real.log (‖w‖ + 4) ≤ 3 * Real.log U₀ := by
    have h4U : ‖w‖ + 4 ≤ U₀ ^ (3 : ℕ) := by
      calc ‖w‖ + 4 ≤ 4 * U₀ := by linarith [hw_norm_le, hU_hi, hU₀_ge60]
        _ ≤ U₀ ^ (2 : ℕ) * U₀ := mul_le_mul_of_nonneg_right hU₀_sq (by linarith)
        _ = U₀ ^ (3 : ℕ) := by ring
    have hl := Real.log_le_log (by positivity) h4U
    rwa [Real.log_pow, Nat.cast_ofNat] at hl
  have hlog_1mw4 : Real.log (‖(1 : ℂ) - w‖ + 4) ≤ 3 * Real.log U₀ := by
    have h1mw : ‖(1 : ℂ) - w‖ + 4 ≤ U₀ ^ (3 : ℕ) := by
      have htr : ‖(1 : ℂ) - w‖ ≤ 1 + ‖w‖ := by simpa using norm_sub_le (1 : ℂ) w
      calc ‖(1 : ℂ) - w‖ + 4 ≤ 4 * U₀ := by linarith [htr, hw_norm_le, hU_hi, hU₀_ge60]
        _ ≤ U₀ ^ (2 : ℕ) * U₀ := mul_le_mul_of_nonneg_right hU₀_sq (by linarith)
        _ = U₀ ^ (3 : ℕ) := by ring
    have hl := Real.log_le_log (by positivity) h1mw
    rwa [Real.log_pow, Nat.cast_ofNat] at hl
  have hw_dist_s : U₀ / 2 ≤ ‖w - s‖ := by
    rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · refine le_trans ?_ (Complex.abs_re_le_norm (w - s))
      simp only [Complex.sub_re, h1, s, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [abs_of_pos (by linarith)]; linarith
    · refine le_trans ?_ (Complex.abs_re_le_norm (w - s))
      simp only [Complex.sub_re, h1, s, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [abs_of_neg (by linarith)]; linarith
    · refine le_trans ?_ (Complex.abs_im_le_norm (w - s))
      simp only [Complex.sub_im, h2, s, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      rw [abs_of_pos (by linarith)]; linarith
    · refine le_trans ?_ (Complex.abs_im_le_norm (w - s))
      simp only [Complex.sub_im, h2, s, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      rw [abs_of_neg (by linarith)]; linarith
  have hw_dist_s' : U₀ / 2 ≤ ‖w - s'‖ := by
    rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · refine le_trans ?_ (Complex.abs_re_le_norm (w - s'))
      simp only [Complex.sub_re, h1, s', Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [abs_of_pos (by linarith)]; linarith
    · refine le_trans ?_ (Complex.abs_re_le_norm (w - s'))
      simp only [Complex.sub_re, h1, s', Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [abs_of_neg (by linarith)]; linarith
    · refine le_trans ?_ (Complex.abs_im_le_norm (w - s'))
      simp only [Complex.sub_im, h2, s', Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      rw [abs_of_pos (by linarith)]; linarith
    · refine le_trans ?_ (Complex.abs_im_le_norm (w - s'))
      simp only [Complex.sub_im, h2, s', Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      rw [abs_of_neg (by linarith)]; linarith
  have hK_le : ‖(1 : ℂ) / (w - s) - 1 / (w - s')‖ ≤ 32 / (U₀ ^ (2 : ℕ)) := by
    have hws_ne : w - s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hw_dist_s)
    have hws'_ne : w - s' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hw_dist_s')
    have halg : (1 : ℂ) / (w - s) - 1 / (w - s') = (s - s') / ((w - s) * (w - s')) := by
      field_simp [hws_ne, hws'_ne]; ring
    rw [halg, norm_div, norm_mul]
    have hss'_norm : ‖s - s'‖ ≤ 8 := by
      have hdiff : s - s' = ((2 * σ - 1 : ℝ) : ℂ) := by dsimp [s, s']; push_cast; ring
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have hprod_ge : (U₀ ^ (2 : ℕ)) / 4 ≤ ‖w - s‖ * ‖w - s'‖ := by
      have hm := mul_le_mul hw_dist_s hw_dist_s' (by linarith) (norm_nonneg _)
      linarith [show (U₀ / 2) * (U₀ / 2) = (U₀ ^ (2 : ℕ)) / 4 by ring]
    calc
      ‖s - s'‖ / (‖w - s‖ * ‖w - s'‖)
        ≤ 8 / ((U₀ ^ (2 : ℕ)) / 4) := div_le_div₀ (by norm_num) hss'_norm (by positivity) hprod_ge
      _ = 32 / (U₀ ^ (2 : ℕ)) := by ring
  have hxi_le : ‖logDeriv riemannXi w‖ ≤ 200000 * (Real.log U₀) ^ (2 : ℕ) := by
    by_cases hw_re2 : 2 ≤ w.re
    · have hb := norm_logDeriv_riemannXi_le_of_two_le_re hw_re2
      nlinarith [hb, hlog_w4, hlogU₀_ge1]
    · by_cases hw_rem1 : w.re ≤ -1
      · have h1mw_re : 2 ≤ ((1 : ℂ) - w).re := by simp; linarith
        have hb := norm_logDeriv_riemannXi_le_of_two_le_re h1mw_re
        have hsym : ‖logDeriv riemannXi w‖ = ‖logDeriv riemannXi ((1 : ℂ) - w)‖ := by
          conv_lhs => rw [show w = 1 - ((1 : ℂ) - w) by ring, logDeriv_riemannXi_one_sub, norm_neg]
        rw [hsym]
        nlinarith [hb, hlog_1mw4, hlogU₀_ge1]
      · have him_abs : w.im = U ∨ w.im = -U := by
          rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · linarith
          · linarith
          · exact Or.inl h2
          · exact Or.inr h2
        have strip_pos : ∀ z : ℂ, (1 / 2 : ℝ) ≤ z.re → z.re ≤ 2 → z.im = U →
            ‖logDeriv riemannXi z‖ ≤ 200000 * (Real.log U₀) ^ (2 : ℕ) := by
          intro z hz_lo hz_hi hzim
          have hzc : z = (z.re : ℂ) + (U : ℂ) * Complex.I := by
            rw [← hzim]; exact (Complex.re_add_im z).symm
          have hz1 : z ≠ 1 := fun h1 => by rw [h1] at hzim; simp at hzim; linarith
          have hznz : riemannZeta z ≠ 0 := by
            rw [hzc]; exact hnz_U z.re ⟨by linarith, by linarith⟩
          rw [logDeriv_riemannXi_eq (by linarith) hz1 hznz]
          have b1 : ‖(1 : ℂ) / z‖ ≤ 1 := by
            rw [norm_div, norm_one]
            have : (1 : ℝ) ≤ ‖z‖ := le_trans (by rw [hzim, abs_of_pos hU_pos]; linarith) (Complex.abs_im_le_norm z)
            exact (one_div_le_one_div_of_le zero_lt_one this).trans (by norm_num)
          have b2 : ‖(1 : ℂ) / (z - 1)‖ ≤ 1 := by
            rw [norm_div, norm_one]
            have hz1_im : |(z - 1).im| = U := by
              rw [Complex.sub_im, Complex.one_im, sub_zero, hzim, abs_of_pos hU_pos]
            have : (1 : ℝ) ≤ ‖z - 1‖ := le_trans (by rw [hz1_im]; linarith) (Complex.abs_im_le_norm (z - 1))
            exact (one_div_le_one_div_of_le zero_lt_one this).trans (by norm_num)
          have b3 : ‖(1 / 2 : ℂ) * (Real.log Real.pi : ℂ)‖ ≤ 2 := by
            rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
            linarith [Real.log_le_sub_one_of_pos Real.pi_pos, Real.pi_le_four]
          have hzim2 : |(z / 2).im| = U / 2 := by
            rw [Complex.div_ofNat_im, hzim, abs_of_pos (by linarith : 0 < U / 2)]
          have b4 : ‖(1 / 2 : ℂ) * Complex.digamma (z / 2)‖ ≤ 2 * Real.log U₀ + 10 := by
            rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
            have hd := norm_digamma_le (z := z / 2) (by simp; linarith) (by simp; linarith)
              (by rw [hzim2]; linarith)
            have hl : Real.log (|(z / 2).im| + 2) ≤ 2 * Real.log U₀ := by
              have hle : |(z / 2).im| + 2 ≤ U₀ ^ (2 : ℕ) := by
                rw [hzim2]
                calc U / 2 + 2 ≤ 4 * U₀ := by linarith [hU_hi, hU₀_ge60]
                  _ ≤ U₀ ^ (2 : ℕ) := by nlinarith [hU₀_ge60]
              have h := Real.log_le_log (by positivity) hle
              rwa [Real.log_pow, Nat.cast_ofNat] at h
            linarith
          have b5 : ‖logDeriv riemannZeta z‖ ≤ 90000 * (Real.log U₀) ^ (2 : ℕ) := by
            rw [hzc]; exact hhor_U z.re ⟨by linarith, by linarith⟩
          have t1 := norm_add_le
            ((1 : ℂ) / z + 1 / (z - 1) - (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (z / 2))
            (logDeriv riemannZeta z)
          have t2 := norm_add_le
            ((1 : ℂ) / z + 1 / (z - 1) - (1 / 2 : ℂ) * (Real.log Real.pi : ℂ))
            ((1 / 2 : ℂ) * Complex.digamma (z / 2))
          have t3 := norm_sub_le ((1 : ℂ) / z + 1 / (z - 1)) ((1 / 2 : ℂ) * (Real.log Real.pi : ℂ))
          have t4 := norm_add_le ((1 : ℂ) / z) ((1 : ℂ) / (z - 1))
          have hl2 : Real.log U₀ ≤ (Real.log U₀) ^ (2 : ℕ) := by nlinarith [hlogU₀_ge1]
          have h1l2 : 1 ≤ (Real.log U₀) ^ (2 : ℕ) := by nlinarith [hlogU₀_ge1]
          linarith
        by_cases hw_half : (1 / 2 : ℝ) ≤ w.re
        · rcases him_abs with hpos | hneg
          · exact strip_pos w hw_half (by linarith) hpos
          · have hc_eq : ‖logDeriv riemannXi w‖ = ‖logDeriv riemannXi (conj w)‖ := by
              rw [logDeriv_riemannXi_conj, Complex.norm_conj]
            rw [hc_eq]
            exact strip_pos (conj w) (by simpa using hw_half) (by simp; linarith) (by simp [hneg])
        · have h1mw_re : (1 / 2 : ℝ) ≤ ((1 : ℂ) - w).re ∧ ((1 : ℂ) - w).re ≤ 2 := by
            simp; exact ⟨by linarith, by linarith⟩
          have hsym : ‖logDeriv riemannXi w‖ = ‖logDeriv riemannXi ((1 : ℂ) - w)‖ := by
            conv_lhs => rw [show w = 1 - ((1 : ℂ) - w) by ring, logDeriv_riemannXi_one_sub, norm_neg]
          rw [hsym]
          rcases him_abs with hpos | hneg
          · have hc_eq : ‖logDeriv riemannXi ((1 : ℂ) - w)‖ = ‖logDeriv riemannXi (conj ((1 : ℂ) - w))‖ := by
              rw [logDeriv_riemannXi_conj, Complex.norm_conj]
            rw [hc_eq]
            exact strip_pos (conj ((1 : ℂ) - w)) (by simp; linarith) (by simp; linarith) (by simp [hpos])
          · exact strip_pos ((1 : ℂ) - w) h1mw_re.1 h1mw_re.2 (by simp [hneg])
  rw [norm_mul]
  exact mul_le_mul hxi_le hK_le (norm_nonneg _) (by positivity)

/-- Quantitative finite-square Hadamard approximation for `Re (logDeriv riemannXi s)` on `[-U, U] × [-U, U]`:
Under `RiemannZetaZerosOnLine`, for `1/2 < σ ≤ 4`, `20 ≤ t`, and a good ordinate `U ∈ [U₀, U₀ + 1]`
with `2 * t + 20 ≤ U₀`,
`|(logDeriv riemannXi (σ + i t)).re - ∑ ρ ∈ xiZeroSetSymm U, mult(ρ) * (σ - 1/2) / ((σ - 1/2)^2 + (t - ρ.im)^2)|
  ≤ 50000000 * (Real.log U₀)^2 / U₀`. -/
theorem re_logDeriv_riemannXi_approx (h_rh : RiemannZetaZerosOnLine)
    {σ t U₀ U : ℝ}
    (hσ_gt : 1 / 2 < σ) (hσ_le : σ ≤ 4) (ht_ge : 20 ≤ t)
    (hU₀_ge : 2 * t + 20 ≤ U₀) (hU_lo : U₀ ≤ U) (hU_hi : U ≤ U₀ + 1)
    (hnz_U : ∀ u ∈ Set.Icc (-1 : ℝ) 5, riemannZeta ((u : ℂ) + (U : ℂ) * Complex.I) ≠ 0)
    (hhor_U : ∀ u ∈ Set.Icc (-1 : ℝ) 5,
      ‖logDeriv riemannZeta ((u : ℂ) + (U : ℂ) * Complex.I)‖ ≤ 90000 * (Real.log U₀) ^ (2 : ℕ)) :
    |(logDeriv riemannXi ((σ : ℂ) + (t : ℂ) * Complex.I)).re -
      ∑ ρ ∈ xiZeroSetSymm U,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))| ≤
      50000000 * (Real.log U₀) ^ (2 : ℕ) / U₀ := by
  have hU₀_ge60 : 60 ≤ U₀ := by linarith
  have hU_ge60 : 60 ≤ U := by linarith
  have hU_pos : 0 < U := by linarith
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  let s' : ℂ := ((1 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hs_conj : (1 : ℂ) - conj s = s' := by dsimp [s, s']; simp; ring
  let Z := xiZeroSetSymm U
  have hZ_in : ∀ ρ ∈ Z, -U < ρ.re ∧ ρ.re < U ∧ -U < ρ.im ∧ ρ.im < U ∧ ρ.re = 1 / 2 := by
    intro ρ hρ
    dsimp [Z, xiZeroSetSymm] at hρ
    rcases Finset.mem_union.mp hρ with hpos | hneg
    · obtain ⟨hnt, _, himU⟩ := (mem_zetaZeroSetIoc le_rfl).mp hpos
      have hre : ρ.re = 1 / 2 := h_rh ρ hnt.1 hnt.2.1 hnt.2.2
      have him_ne : ρ.im ≠ U := fun heq => by
        have hc : ρ = (ρ.re : ℂ) + (U : ℂ) * Complex.I := by
          rw [← heq]; exact (Complex.re_add_im ρ).symm
        rw [hc] at hnt
        exact hnz_U ρ.re ⟨by linarith, by linarith⟩ hnt.1
      exact ⟨by linarith, by linarith, by linarith, lt_of_le_of_ne himU him_ne, hre⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hneg
      obtain ⟨hnt, _, himU⟩ := (mem_zetaZeroSetIoc le_rfl).mp hq
      have hre : q.re = 1 / 2 := h_rh q hnt.1 hnt.2.1 hnt.2.2
      have him_ne : q.im ≠ U := fun heq => by
        have hc : q = (q.re : ℂ) + (U : ℂ) * Complex.I := by
          rw [← heq]; exact (Complex.re_add_im q).symm
        rw [hc] at hnt
        exact hnz_U q.re ⟨by linarith, by linarith⟩ hnt.1
      have him_lt : q.im < U := lt_of_le_of_ne himU him_ne
      simp only [Complex.conj_re, Complex.conj_im]
      exact ⟨by linarith, by linarith, by linarith, by linarith, hre⟩
  have hZ_all : ∀ w : ℂ, -U ≤ w.re → w.re ≤ U → -U ≤ w.im → w.im ≤ U →
      riemannXi w = 0 → w ∈ Z := by
    intro w _ _ hw_lo hw_hi hxi0
    have hnt := riemannXi_eq_zero_iff_nontrivial.mp hxi0
    have hw_im_ne0 : w.im ≠ 0 := by
      have habs := nontrivialZero_abs_im_gt_three_halves hnt
      intro h0; rw [h0] at habs; norm_num at habs
    dsimp [Z, xiZeroSetSymm]
    rcases lt_trichotomy w.im 0 with hneg | h0 | hpos
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨conj w, ?_, Complex.conj_conj w⟩)
      have hxi_c : riemannXi (conj w) = 0 := by rw [riemannXi_conj, hxi0, map_zero]
      have hnt_c := riemannXi_eq_zero_iff_nontrivial.mp hxi_c
      exact (mem_zetaZeroSetIoc le_rfl).mpr ⟨hnt_c, by simp; linarith, by simp; linarith⟩
    · exact absurd h0 hw_im_ne0
    · exact Finset.mem_union_left _ ((mem_zetaZeroSetIoc le_rfl).mpr ⟨hnt, hpos, hw_hi⟩)
  have hxi_0_nz : riemannXi 0 ≠ 0 := by
    intro h0
    have hnt := riemannXi_eq_zero_iff_nontrivial.mp h0
    have habs := nontrivialZero_abs_im_gt_three_halves hnt
    simp at habs; linarith
  obtain ⟨h, hh_diff, hh_eq, hh_ne_Z, hh_out⟩ :=
    entire_factor_finset_zeros differentiable_riemannXi hxi_0_nz Z
  have hh_ne_rect : ∀ w ∈ Set.Icc (-U) U ×ℂ Set.Icc (-U) U, h w ≠ 0 := by
    intro w hw
    obtain ⟨hre, him⟩ := Complex.mem_reProdIm.mp hw
    by_cases hwZ : w ∈ Z
    · exact hh_ne_Z w hwZ
    · exact (hh_out w hwZ).1.not.mpr fun h0 => hwZ (hZ_all w hre.1 hre.2 him.1 him.2 h0)
  let U_open : Set ℂ := {w : ℂ | h w ≠ 0}
  have hU_open : IsOpen U_open := isOpen_ne.preimage hh_diff.continuous
  have hrect_sub : Set.Icc (-U) U ×ℂ Set.Icc (-U) U ⊆ U_open := hh_ne_rect
  have hld_h_on : DifferentiableOn ℂ (logDeriv h) U_open := by
    have heq : Set.EqOn (fun w => deriv h w / h w) (logDeriv h) U_open := fun _ _ => rfl
    exact (DifferentiableOn.fun_div hh_diff.deriv.differentiableOn hh_diff.differentiableOn
      fun _ hw => hw).congr heq
  have hld_xi_decomp : ∀ w : ℂ, h w ≠ 0 → (∀ ρ ∈ Z, w ≠ ρ) →
      logDeriv riemannXi w =
        (∑ ρ ∈ Z, (analyticOrderNatAt riemannXi ρ : ℂ) / (w - ρ)) + logDeriv h w :=
    fun _ hhw hne_Z => logDeriv_factor_finset_decomp hh_diff hh_eq hhw hne_Z
  have hs_in : -U < s.re ∧ s.re < U ∧ -U < s.im ∧ s.im < U := by
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hs'_in : -U < s'.re ∧ s'.re < U ∧ -U < s'.im ∧ s'.im < U := by
    simp only [s', Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hs_mem_rect : s ∈ Set.Icc (-U) U ×ℂ Set.Icc (-U) U :=
    Complex.mem_reProdIm.mpr ⟨⟨le_of_lt hs_in.1, le_of_lt hs_in.2.1⟩, ⟨le_of_lt hs_in.2.2.1, le_of_lt hs_in.2.2.2⟩⟩
  have hs'_mem_rect : s' ∈ Set.Icc (-U) U ×ℂ Set.Icc (-U) U :=
    Complex.mem_reProdIm.mpr ⟨⟨le_of_lt hs'_in.1, le_of_lt hs'_in.2.1⟩, ⟨le_of_lt hs'_in.2.2.1, le_of_lt hs'_in.2.2.2⟩⟩
  have hs_not_Z : ∀ ρ ∈ Z, s ≠ ρ := fun ρ hρ heq => by
    have h1 := (hZ_in ρ hρ).2.2.2.2
    have h2 : s.re = ρ.re := congrArg Complex.re heq
    simp [s] at h2; linarith
  have hs'_not_Z : ∀ ρ ∈ Z, s' ≠ ρ := fun ρ hρ heq => by
    have h1 := (hZ_in ρ hρ).2.2.2.2
    have h2 : s'.re = ρ.re := congrArg Complex.re heq
    simp [s'] at h2; linarith
  let K : ℂ → ℂ := fun w => (1 : ℂ) / (w - s) - 1 / (w - s')
  have hrect_val : rectBoundaryIntegral (fun w => logDeriv riemannXi w * K w) (-U) U (-U) U =
      2 * (Real.pi : ℂ) * Complex.I * (logDeriv h s - logDeriv h s') := by
    have hab : -U ≤ U := by linarith
    have hc_h : Continuous (fun x : ℝ => (x : ℂ) + ((-U : ℝ) : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.add continuous_const
    have hc_t : Continuous (fun x : ℝ => (x : ℂ) + (U : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.add continuous_const
    have hc_l : Continuous (fun y : ℝ => ((-U : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hc_r : Continuous (fun y : ℝ => (U : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hm_b : ∀ x ∈ Set.Icc (-U) U, (x : ℂ) + ((-U : ℝ) : ℂ) * Complex.I ∈ Set.Icc (-U) U ×ℂ Set.Icc (-U) U := by
      intro x hx; exact Complex.mem_reProdIm.mpr ⟨by simpa using hx, ⟨by simp, by simp [hab]⟩⟩
    have hm_t : ∀ x ∈ Set.Icc (-U) U, (x : ℂ) + (U : ℂ) * Complex.I ∈ Set.Icc (-U) U ×ℂ Set.Icc (-U) U := by
      intro x hx; exact Complex.mem_reProdIm.mpr ⟨by simpa using hx, ⟨by simp [hab], by simp⟩⟩
    have hm_l : ∀ y ∈ Set.Icc (-U) U, ((-U : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ Set.Icc (-U) U ×ℂ Set.Icc (-U) U := by
      intro y hy; exact Complex.mem_reProdIm.mpr ⟨⟨by simp, by simp [hab]⟩, by simpa using hy⟩
    have hm_r : ∀ y ∈ Set.Icc (-U) U, (U : ℂ) + (y : ℂ) * Complex.I ∈ Set.Icc (-U) U ×ℂ Set.Icc (-U) U := by
      intro y hy; exact Complex.mem_reProdIm.mpr ⟨⟨by simp [hab], by simp⟩, by simpa using hy⟩
    have hne_b : ∀ q : ℂ, -U < q.im → ∀ x : ℝ, (x : ℂ) + ((-U : ℝ) : ℂ) * Complex.I ≠ q := fun q hq x heq => by
      have : (((x : ℂ) + ((-U : ℝ) : ℂ) * Complex.I)).im = q.im := congrArg Complex.im heq
      simp at this; linarith
    have hne_t : ∀ q : ℂ, q.im < U → ∀ x : ℝ, (x : ℂ) + (U : ℂ) * Complex.I ≠ q := fun q hq x heq => by
      have : (((x : ℂ) + (U : ℂ) * Complex.I)).im = q.im := congrArg Complex.im heq
      simp at this; linarith
    have hne_l : ∀ q : ℂ, -U < q.re → ∀ y : ℝ, ((-U : ℝ) : ℂ) + (y : ℂ) * Complex.I ≠ q := fun q hq y heq => by
      have : ((((-U : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = q.re := congrArg Complex.re heq
      simp at this; linarith
    have hne_r : ∀ q : ℂ, q.re < U → ∀ y : ℝ, (U : ℂ) + (y : ℂ) * Complex.I ≠ q := fun q hq y heq => by
      have : (((U : ℂ) + (y : ℂ) * Complex.I)).re = q.re := congrArg Complex.re heq
      simp at this; linarith
    have hK_cont : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ u, γ u ≠ s) → (∀ u, γ u ≠ s') →
        Continuous (fun u : ℝ => K (γ u)) := fun hγ h1 h2 =>
      (continuous_one_div_sub_sh hγ h1).sub (continuous_one_div_sub_sh hγ h2)
    have hsum_zero : ∀ S : Finset ℂ, (∀ ρ ∈ S, -U < ρ.re ∧ ρ.re < U ∧ -U < ρ.im ∧ ρ.im < U ∧ ρ ≠ s ∧ ρ ≠ s') →
        rectBoundaryIntegral (fun w => (∑ ρ ∈ S, (analyticOrderNatAt riemannXi ρ : ℂ) / (w - ρ)) * K w) (-U) U (-U) U = 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        simpa using rectBoundaryIntegral_eq_zero_of_differentiableOn
          (a := -U) (b := U) (c := -U) (d := U) hab hab (differentiableOn_const 0)
      | @insert q r hqr ihr =>
        intro hSr
        have hq := hSr q (Finset.mem_insert_self q r)
        have hr : ∀ ρ ∈ r, -U < ρ.re ∧ ρ.re < U ∧ -U < ρ.im ∧ ρ.im < U ∧ ρ ≠ s ∧ ρ ≠ s' :=
          fun ρ hρ => hSr ρ (Finset.mem_insert_of_mem hρ)
        have hfn_ins : (fun w : ℂ => (∑ ρ ∈ insert q r, (analyticOrderNatAt riemannXi ρ : ℂ) / (w - ρ)) * K w) =
            (fun w : ℂ => ((analyticOrderNatAt riemannXi q : ℂ) * (((1 : ℂ) / (w - q)) * ((1 : ℂ) / (w - s))) +
              (-(analyticOrderNatAt riemannXi q : ℂ)) * (((1 : ℂ) / (w - q)) * ((1 : ℂ) / (w - s')))) +
              (∑ ρ ∈ r, (analyticOrderNatAt riemannXi ρ : ℂ) / (w - ρ)) * K w) := by
          ext w; rw [Finset.sum_insert hqr]; dsimp [K]; ring
        have hsingle_cont : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ u, γ u ≠ q) → (∀ u, γ u ≠ s) → (∀ u, γ u ≠ s') →
            Continuous (fun u : ℝ =>
              (analyticOrderNatAt riemannXi q : ℂ) * (((1 : ℂ) / (γ u - q)) * ((1 : ℂ) / (γ u - s))) +
                (-(analyticOrderNatAt riemannXi q : ℂ)) * (((1 : ℂ) / (γ u - q)) * ((1 : ℂ) / (γ u - s')))) := by
          intro γ hγ hq_ne hs_ne hs'_ne
          have c_q := continuous_one_div_sub_sh hγ hq_ne
          have c_s := continuous_one_div_sub_sh hγ hs_ne
          have c_s' := continuous_one_div_sub_sh hγ hs'_ne
          exact (continuous_const.mul (c_q.mul c_s)).add (continuous_const.mul (c_q.mul c_s'))
        have hsum_cont : ∀ (T₀ : Finset ℂ) {γ : ℝ → ℂ}, Continuous γ → (∀ ρ ∈ T₀, ∀ u, γ u ≠ ρ) →
            Continuous (fun u : ℝ => ∑ ρ ∈ T₀, (analyticOrderNatAt riemannXi ρ : ℂ) / (γ u - ρ)) := by
          intro T₀ γ hγ hne_all
          refine continuous_sum_finset_sh T₀ fun ρ hρ => ?_
          have heq : (fun u : ℝ => (analyticOrderNatAt riemannXi ρ : ℂ) / (γ u - ρ)) =
              (fun u : ℝ => (analyticOrderNatAt riemannXi ρ : ℂ) * ((1 : ℂ) / (γ u - ρ))) := by
            ext u; ring
          rw [heq]
          exact continuous_const.mul (continuous_one_div_sub_sh hγ (hne_all ρ hρ))
        have hpair_cont : ∀ (c_q : ℂ) (p : ℂ) {γ : ℝ → ℂ}, Continuous γ → (∀ u, γ u ≠ q) → (∀ u, γ u ≠ p) →
            Continuous (fun u : ℝ => c_q * (((1 : ℂ) / (γ u - q)) * ((1 : ℂ) / (γ u - p)))) := by
          intro c_q p γ hγ h1 h2
          exact continuous_const.mul ((continuous_one_div_sub_sh hγ h1).mul (continuous_one_div_sub_sh hγ h2))
        rw [hfn_ins, rectBoundaryIntegral_add
          (f := fun w => (analyticOrderNatAt riemannXi q : ℂ) * (((1 : ℂ) / (w - q)) * ((1 : ℂ) / (w - s))) +
            (-(analyticOrderNatAt riemannXi q : ℂ)) * (((1 : ℂ) / (w - q)) * ((1 : ℂ) / (w - s'))))
          (g := fun w => (∑ ρ ∈ r, (analyticOrderNatAt riemannXi ρ : ℂ) / (w - ρ)) * K w)
          (a := -U) (b := U) (c := -U) (d := U) hab hab
          (hsingle_cont hc_h (hne_b q hq.2.2.1) (hne_b s hs_in.2.2.1) (hne_b s' hs'_in.2.2.1)).continuousOn
          (hsingle_cont hc_t (hne_t q hq.2.2.2.1) (hne_t s hs_in.2.2.2) (hne_t s' hs'_in.2.2.2)).continuousOn
          (hsingle_cont hc_l (hne_l q hq.1) (hne_l s hs_in.1) (hne_l s' hs'_in.1)).continuousOn
          (hsingle_cont hc_r (hne_r q hq.2.1) (hne_r s hs_in.2.1) (hne_r s' hs'_in.2.1)).continuousOn
          ((hsum_cont r hc_h fun ρ hρ => hne_b ρ (hr ρ hρ).2.2.1).mul (hK_cont hc_h (hne_b s hs_in.2.2.1) (hne_b s' hs'_in.2.2.1))).continuousOn
          ((hsum_cont r hc_t fun ρ hρ => hne_t ρ (hr ρ hρ).2.2.2.1).mul (hK_cont hc_t (hne_t s hs_in.2.2.2) (hne_t s' hs'_in.2.2.2))).continuousOn
          ((hsum_cont r hc_l fun ρ hρ => hne_l ρ (hr ρ hρ).1).mul (hK_cont hc_l (hne_l s hs_in.1) (hne_l s' hs'_in.1))).continuousOn
          ((hsum_cont r hc_r fun ρ hρ => hne_r ρ (hr ρ hρ).2.1).mul (hK_cont hc_r (hne_r s hs_in.2.1) (hne_r s' hs'_in.2.1))).continuousOn,
          ihr hr, add_zero,
          rectBoundaryIntegral_add
            (f := fun w => (analyticOrderNatAt riemannXi q : ℂ) * (((1 : ℂ) / (w - q)) * ((1 : ℂ) / (w - s))))
            (g := fun w => (-(analyticOrderNatAt riemannXi q : ℂ)) * (((1 : ℂ) / (w - q)) * ((1 : ℂ) / (w - s'))))
            (a := -U) (b := U) (c := -U) (d := U) hab hab
            (hpair_cont _ s hc_h (hne_b q hq.2.2.1) (hne_b s hs_in.2.2.1)).continuousOn
            (hpair_cont _ s hc_t (hne_t q hq.2.2.2.1) (hne_t s hs_in.2.2.2)).continuousOn
            (hpair_cont _ s hc_l (hne_l q hq.1) (hne_l s hs_in.1)).continuousOn
            (hpair_cont _ s hc_r (hne_r q hq.2.1) (hne_r s hs_in.2.1)).continuousOn
            (hpair_cont _ s' hc_h (hne_b q hq.2.2.1) (hne_b s' hs'_in.2.2.1)).continuousOn
            (hpair_cont _ s' hc_t (hne_t q hq.2.2.2.1) (hne_t s' hs'_in.2.2.2)).continuousOn
            (hpair_cont _ s' hc_l (hne_l q hq.1) (hne_l s' hs'_in.1)).continuousOn
            (hpair_cont _ s' hc_r (hne_r q hq.2.1) (hne_r s' hs'_in.2.1)).continuousOn,
          rectBoundaryIntegral_const_mul, rectBoundaryIntegral_const_mul,
          rectBoundaryIntegral_inv_mul_inv_sub hq.2.2.2.2.1 ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1⟩ hs_in,
          rectBoundaryIntegral_inv_mul_inv_sub hq.2.2.2.2.2 ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1⟩ hs'_in]
        ring
    have hsumZ_cont : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ ρ ∈ Z, ∀ u, γ u ≠ ρ) →
        Continuous (fun u : ℝ => ∑ ρ ∈ Z, (analyticOrderNatAt riemannXi ρ : ℂ) / (γ u - ρ)) := by
      intro γ hγ hne_all
      refine continuous_sum_finset_sh Z fun ρ hρ => ?_
      have heq : (fun u : ℝ => (analyticOrderNatAt riemannXi ρ : ℂ) / (γ u - ρ)) =
          (fun u : ℝ => (analyticOrderNatAt riemannXi ρ : ℂ) * ((1 : ℂ) / (γ u - ρ))) := by
        ext u; ring
      rw [heq]
      exact continuous_const.mul (continuous_one_div_sub_sh hγ (hne_all ρ hρ))
    have hldh_div_cont : ∀ (p : ℂ) {γ : ℝ → ℂ}, Continuous γ →
        (∀ u ∈ Set.Icc (-U) U, γ u ∈ Set.Icc (-U) U ×ℂ Set.Icc (-U) U) → (∀ u, γ u ≠ p) →
        ContinuousOn (fun u : ℝ => logDeriv h (γ u) / (γ u - p)) (Set.Icc (-U) U) := by
      intro p γ hγ hm hp_ne
      have hc1 : ContinuousOn (fun u : ℝ => logDeriv h (γ u)) (Set.Icc (-U) U) :=
        (hld_h_on.continuousOn.mono hrect_sub).comp hγ.continuousOn hm
      have hc2 : ContinuousOn (fun u : ℝ => (1 : ℂ) / (γ u - p)) (Set.Icc (-U) U) :=
        (continuous_one_div_sub_sh hγ hp_ne).continuousOn
      have heq : (fun u : ℝ => logDeriv h (γ u) / (γ u - p)) =
          (fun u : ℝ => logDeriv h (γ u) * ((1 : ℂ) / (γ u - p))) := by
        ext u; ring
      rw [heq]
      exact hc1.mul hc2
    have hcongr := rectBoundaryIntegral_congr
      (f := fun w => logDeriv riemannXi w * K w)
      (g := fun w => (∑ ρ ∈ Z, (analyticOrderNatAt riemannXi ρ : ℂ) / (w - ρ)) * K w +
        (logDeriv h w / (w - s) + (-(logDeriv h w / (w - s')))))
      (a := -U) (b := U) (c := -U) (d := U) hab hab
      (fun x hx => by
        rw [hld_xi_decomp _ (hh_ne_rect _ (hm_b x hx)) (fun ρ hρ => hne_b ρ (hZ_in ρ hρ).2.2.1 x)]
        dsimp [K]; ring)
      (fun x hx => by
        rw [hld_xi_decomp _ (hh_ne_rect _ (hm_t x hx)) (fun ρ hρ => hne_t ρ (hZ_in ρ hρ).2.2.2.1 x)]
        dsimp [K]; ring)
      (fun y hy => by
        rw [hld_xi_decomp _ (hh_ne_rect _ (hm_l y hy)) (fun ρ hρ => hne_l ρ (hZ_in ρ hρ).1 y)]
        dsimp [K]; ring)
      (fun y hy => by
        rw [hld_xi_decomp _ (hh_ne_rect _ (hm_r y hy)) (fun ρ hρ => hne_r ρ (hZ_in ρ hρ).2.1 y)]
        dsimp [K]; ring)
    have hneg_div : rectBoundaryIntegral (fun w => -(logDeriv h w / (w - s'))) (-U) U (-U) U =
        -rectBoundaryIntegral (fun w => logDeriv h w / (w - s')) (-U) U (-U) U := by
      simpa using rectBoundaryIntegral_const_mul (-1 : ℂ) (fun w => logDeriv h w / (w - s')) (-U) U (-U) U
    rw [hcongr, rectBoundaryIntegral_add
      (f := fun w => (∑ ρ ∈ Z, (analyticOrderNatAt riemannXi ρ : ℂ) / (w - ρ)) * K w)
      (g := fun w => logDeriv h w / (w - s) + (-(logDeriv h w / (w - s'))))
      (a := -U) (b := U) (c := -U) (d := U) hab hab
      ((hsumZ_cont hc_h fun ρ hρ => hne_b ρ (hZ_in ρ hρ).2.2.1).mul (hK_cont hc_h (hne_b s hs_in.2.2.1) (hne_b s' hs'_in.2.2.1))).continuousOn
      ((hsumZ_cont hc_t fun ρ hρ => hne_t ρ (hZ_in ρ hρ).2.2.2.1).mul (hK_cont hc_t (hne_t s hs_in.2.2.2) (hne_t s' hs'_in.2.2.2))).continuousOn
      ((hsumZ_cont hc_l fun ρ hρ => hne_l ρ (hZ_in ρ hρ).1).mul (hK_cont hc_l (hne_l s hs_in.1) (hne_l s' hs'_in.1))).continuousOn
      ((hsumZ_cont hc_r fun ρ hρ => hne_r ρ (hZ_in ρ hρ).2.1).mul (hK_cont hc_r (hne_r s hs_in.2.1) (hne_r s' hs'_in.2.1))).continuousOn
      ((hldh_div_cont s hc_h hm_b (hne_b s hs_in.2.2.1)).add (hldh_div_cont s' hc_h hm_b (hne_b s' hs'_in.2.2.1)).neg)
      ((hldh_div_cont s hc_t hm_t (hne_t s hs_in.2.2.2)).add (hldh_div_cont s' hc_t hm_t (hne_t s' hs'_in.2.2.2)).neg)
      ((hldh_div_cont s hc_l hm_l (hne_l s hs_in.1)).add (hldh_div_cont s' hc_l hm_l (hne_l s' hs'_in.1)).neg)
      ((hldh_div_cont s hc_r hm_r (hne_r s hs_in.2.1)).add (hldh_div_cont s' hc_r hm_r (hne_r s' hs'_in.2.1)).neg),
      hsum_zero Z (fun ρ hρ => ⟨(hZ_in ρ hρ).1, (hZ_in ρ hρ).2.1, (hZ_in ρ hρ).2.2.1, (hZ_in ρ hρ).2.2.2.1,
        (hs_not_Z ρ hρ).symm, (hs'_not_Z ρ hρ).symm⟩),
      zero_add,
      rectBoundaryIntegral_add
        (f := fun w => logDeriv h w / (w - s))
        (g := fun w => -(logDeriv h w / (w - s')))
        (a := -U) (b := U) (c := -U) (d := U) hab hab
        (hldh_div_cont s hc_h hm_b (hne_b s hs_in.2.2.1))
        (hldh_div_cont s hc_t hm_t (hne_t s hs_in.2.2.2))
        (hldh_div_cont s hc_l hm_l (hne_l s hs_in.1))
        (hldh_div_cont s hc_r hm_r (hne_r s hs_in.2.1))
        (hldh_div_cont s' hc_h hm_b (hne_b s' hs'_in.2.2.1)).neg
        (hldh_div_cont s' hc_t hm_t (hne_t s' hs'_in.2.2.2)).neg
        (hldh_div_cont s' hc_l hm_l (hne_l s' hs'_in.1)).neg
        (hldh_div_cont s' hc_r hm_r (hne_r s' hs'_in.2.1)).neg,
      hneg_div,
      rectBoundaryIntegral_div_sub_on hU_open hld_h_on hrect_sub hs_in.1 hs_in.2.1 hs_in.2.2.1 hs_in.2.2.2,
      rectBoundaryIntegral_div_sub_on hU_open hld_h_on hrect_sub hs'_in.1 hs'_in.2.1 hs'_in.2.2.1 hs'_in.2.2.2]
    ring
  have hdiff_re : (logDeriv h s - logDeriv h s').re =
      2 * ((logDeriv riemannXi s).re -
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) := by
    have h1 := hld_xi_decomp s (hh_ne_rect s hs_mem_rect) hs_not_Z
    have h2 := hld_xi_decomp s' (hh_ne_rect s' hs'_mem_rect) hs'_not_Z
    have hlhs : logDeriv h s - logDeriv h s' =
        (logDeriv riemannXi s - logDeriv riemannXi s') -
          ∑ ρ ∈ Z, (analyticOrderNatAt riemannXi ρ : ℂ) * ((1 : ℂ) / (s - ρ) - 1 / (s' - ρ)) := by
      have hsum_eq : (∑ ρ ∈ Z, (analyticOrderNatAt riemannXi ρ : ℂ) * ((1 : ℂ) / (s - ρ) - 1 / (s' - ρ))) =
          (∑ ρ ∈ Z, (analyticOrderNatAt riemannXi ρ : ℂ) / (s - ρ)) -
            (∑ ρ ∈ Z, (analyticOrderNatAt riemannXi ρ : ℂ) / (s' - ρ)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2, hsum_eq]; ring
    have hxi_sym : (logDeriv riemannXi s - logDeriv riemannXi s').re = 2 * (logDeriv riemannXi s).re := by
      rw [← hs_conj, logDeriv_riemannXi_one_sub, logDeriv_riemannXi_conj]
      simp [sub_neg_eq_add]; ring
    have hterm_re : ∀ ρ ∈ Z,
        ((analyticOrderNatAt riemannXi ρ : ℂ) * ((1 : ℂ) / (s - ρ) - 1 / (s' - ρ))).re =
          2 * ((analyticOrderNatAt riemannXi ρ : ℝ) *
            ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) := by
      intro ρ hρ
      have hρ_re : ρ.re = 1 / 2 := (hZ_in ρ hρ).2.2.2.2
      let den : ℝ := (σ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)
      have hden_pos : 0 < den := by
        dsimp [den]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (sq_nonneg _)
      have hsρ_eq : s - ρ = ((σ - 1 / 2 : ℝ) : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [s, hρ_re]
      have hs'ρ_eq : s' - ρ = ((-(σ - 1 / 2) : ℝ) : ℂ) + ((t - ρ.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [s', hρ_re]; ring
        · simp [s']
      have hsρ_ne : s - ρ ≠ 0 := fun h0 => hs_not_Z ρ hρ (sub_eq_zero.mp h0)
      have hs'ρ_ne : s' - ρ ≠ 0 := fun h0 => hs'_not_Z ρ hρ (sub_eq_zero.mp h0)
      have hden_c : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos)
      have hfrac : (1 : ℂ) / (s - ρ) - 1 / (s' - ρ) =
          (((2 * (σ - 1 / 2)) / den : ℝ) : ℂ) := by
        rw [Complex.ofReal_div]
        have hp : (s - ρ) * (s' - ρ) = -(den : ℂ) := by
          rw [hsρ_eq, hs'ρ_eq]; dsimp [den]; push_cast
          linear_combination (((t : ℂ) - (ρ.im : ℂ)) ^ (2 : ℕ)) * Complex.I_sq
        have hsub : (s' - ρ) - (s - ρ) = ((-2 * (σ - 1 / 2) : ℝ) : ℂ) := by
          rw [hsρ_eq, hs'ρ_eq]; push_cast; ring
        rw [div_sub_div _ _ hsρ_ne hs'ρ_ne, hp, one_mul, mul_one, hsub, div_eq_div_iff (neg_ne_zero.mpr hden_c) hden_c]
        push_cast; ring
      rw [hfrac]
      have hm : (analyticOrderNatAt riemannXi ρ : ℂ) = ((analyticOrderNatAt riemannXi ρ : ℝ) : ℂ) := by simp
      rw [hm, ← Complex.ofReal_mul, Complex.ofReal_re]
      dsimp [den]; ring
    rw [hlhs, Complex.sub_re, hxi_sym, Complex.re_sum, Finset.sum_congr rfl hterm_re, ← Finset.mul_sum]
    ring
  let M_bd : ℝ := (200000 * (Real.log U₀) ^ (2 : ℕ)) * (32 / (U₀ ^ (2 : ℕ)))
  have hbd_boundary : ∀ w : ℂ,
      (w.re = U ∧ |w.im| ≤ U) ∨ (w.re = -U ∧ |w.im| ≤ U) ∨
      (|w.re| ≤ U ∧ w.im = U) ∨ (|w.re| ≤ U ∧ w.im = -U) →
      ‖logDeriv riemannXi w * K w‖ ≤ M_bd :=
    fun _ hw => xi_boundary_integrand_le hσ_gt hσ_le ht_ge hU₀_ge hU_lo hU_hi hnz_U hhor_U hw
  have hrect_norm : ‖rectBoundaryIntegral (fun w => logDeriv riemannXi w * K w) (-U) U (-U) U‖ ≤
      (12 * U₀) * M_bd := by
    unfold rectBoundaryIntegral
    have hab : -U ≤ U := by linarith
    have hb_bot : ‖∫ x : ℝ in (-U)..U, logDeriv riemannXi ((x : ℂ) + ((-U : ℝ) : ℂ) * Complex.I) *
        K ((x : ℂ) + ((-U : ℝ) : ℂ) * Complex.I)‖ ≤ M_bd * (2 * U) := by
      have hp : ∀ x ∈ Set.uIoc (-U) U,
          ‖logDeriv riemannXi ((x : ℂ) + ((-U : ℝ) : ℂ) * Complex.I) * K ((x : ℂ) + ((-U : ℝ) : ℂ) * Complex.I)‖ ≤ M_bd := by
        intro x hx; rw [Set.uIoc_of_le hab] at hx
        exact hbd_boundary _ (Or.inr (Or.inr (Or.inr ⟨by simp [abs_le]; exact ⟨le_of_lt hx.1, hx.2⟩, by simp⟩)))
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hp
      rwa [show U - (-U) = 2 * U by ring, abs_of_pos (by linarith)] at hb
    have hb_top : ‖∫ x : ℝ in (-U)..U, logDeriv riemannXi ((x : ℂ) + (U : ℂ) * Complex.I) *
        K ((x : ℂ) + (U : ℂ) * Complex.I)‖ ≤ M_bd * (2 * U) := by
      have hp : ∀ x ∈ Set.uIoc (-U) U,
          ‖logDeriv riemannXi ((x : ℂ) + (U : ℂ) * Complex.I) * K ((x : ℂ) + (U : ℂ) * Complex.I)‖ ≤ M_bd := by
        intro x hx; rw [Set.uIoc_of_le hab] at hx
        exact hbd_boundary _ (Or.inr (Or.inr (Or.inl ⟨by simp [abs_le]; exact ⟨le_of_lt hx.1, hx.2⟩, by simp⟩)))
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hp
      rwa [show U - (-U) = 2 * U by ring, abs_of_pos (by linarith)] at hb
    have hb_right : ‖Complex.I * ∫ y : ℝ in (-U)..U, logDeriv riemannXi ((U : ℂ) + (y : ℂ) * Complex.I) *
        K ((U : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M_bd * (2 * U) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hp : ∀ y ∈ Set.uIoc (-U) U,
          ‖logDeriv riemannXi ((U : ℂ) + (y : ℂ) * Complex.I) * K ((U : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M_bd := by
        intro y hy; rw [Set.uIoc_of_le hab] at hy
        exact hbd_boundary _ (Or.inl ⟨by simp, by simp [abs_le]; exact ⟨le_of_lt hy.1, hy.2⟩⟩)
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hp
      rwa [show U - (-U) = 2 * U by ring, abs_of_pos (by linarith)] at hb
    have hb_left : ‖Complex.I * ∫ y : ℝ in (-U)..U, logDeriv riemannXi (((-U : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        K (((-U : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M_bd * (2 * U) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hp : ∀ y ∈ Set.uIoc (-U) U,
          ‖logDeriv riemannXi (((-U : ℝ) : ℂ) + (y : ℂ) * Complex.I) * K (((-U : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M_bd := by
        intro y hy; rw [Set.uIoc_of_le hab] at hy
        exact hbd_boundary _ (Or.inr (Or.inl ⟨by simp, by simp [abs_le]; exact ⟨le_of_lt hy.1, hy.2⟩⟩))
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hp
      rwa [show U - (-U) = 2 * U by ring, abs_of_pos (by linarith)] at hb
    have hU_le : 8 * U ≤ 12 * U₀ := by linarith
    have hM_nn : 0 ≤ M_bd := by dsimp [M_bd]; positivity
    have t1 := norm_sub_le
      ((∫ x : ℝ in (-U)..U, logDeriv riemannXi ((x : ℂ) + ((-U : ℝ) : ℂ) * Complex.I) * K ((x : ℂ) + ((-U : ℝ) : ℂ) * Complex.I)) -
        (∫ x : ℝ in (-U)..U, logDeriv riemannXi ((x : ℂ) + (U : ℂ) * Complex.I) * K ((x : ℂ) + (U : ℂ) * Complex.I)) +
        Complex.I * ∫ y : ℝ in (-U)..U, logDeriv riemannXi ((U : ℂ) + (y : ℂ) * Complex.I) * K ((U : ℂ) + (y : ℂ) * Complex.I))
      (Complex.I * ∫ y : ℝ in (-U)..U, logDeriv riemannXi (((-U : ℝ) : ℂ) + (y : ℂ) * Complex.I) * K (((-U : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    have t2 := norm_add_le
      ((∫ x : ℝ in (-U)..U, logDeriv riemannXi ((x : ℂ) + ((-U : ℝ) : ℂ) * Complex.I) * K ((x : ℂ) + ((-U : ℝ) : ℂ) * Complex.I)) -
        (∫ x : ℝ in (-U)..U, logDeriv riemannXi ((x : ℂ) + (U : ℂ) * Complex.I) * K ((x : ℂ) + (U : ℂ) * Complex.I)))
      (Complex.I * ∫ y : ℝ in (-U)..U, logDeriv riemannXi ((U : ℂ) + (y : ℂ) * Complex.I) * K ((U : ℂ) + (y : ℂ) * Complex.I))
    have t3 := norm_sub_le
      (∫ x : ℝ in (-U)..U, logDeriv riemannXi ((x : ℂ) + ((-U : ℝ) : ℂ) * Complex.I) * K ((x : ℂ) + ((-U : ℝ) : ℂ) * Complex.I))
      (∫ x : ℝ in (-U)..U, logDeriv riemannXi ((x : ℂ) + (U : ℂ) * Complex.I) * K ((x : ℂ) + (U : ℂ) * Complex.I))
    nlinarith [t1, t2, t3, hb_bot, hb_top, hb_right, hb_left, hU_le, hM_nn]
  -- Conclude via `hrect_val` and `hdiff_re`!
  rw [hrect_val] at hrect_norm
  have h2pi_norm : ‖2 * (Real.pi : ℂ) * Complex.I * (logDeriv h s - logDeriv h s')‖ =
      (2 * Real.pi) * ‖logDeriv h s - logDeriv h s'‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  rw [h2pi_norm] at hrect_norm
  have habs_le : |(logDeriv riemannXi s).re -
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannXi ρ : ℝ) *
        ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))| ≤
      (1 / 2) * ‖logDeriv h s - logDeriv h s'‖ := by
    have h1 := Complex.abs_re_le_norm (logDeriv h s - logDeriv h s')
    rw [hdiff_re, abs_mul, abs_of_pos zero_lt_two] at h1
    linarith
  have hpi_ge2 : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hnorm_le : ‖logDeriv h s - logDeriv h s'‖ ≤ (3 * U₀) * M_bd := by
    have : 4 * ‖logDeriv h s - logDeriv h s'‖ ≤ (2 * Real.pi) * ‖logDeriv h s - logDeriv h s'‖ :=
      mul_le_mul_of_nonneg_right hpi_ge2 (norm_nonneg _)
    linarith
  calc
    |(logDeriv riemannXi s).re -
        ∑ ρ ∈ Z, (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))|
      ≤ (1 / 2) * ((3 * U₀) * M_bd) :=
        le_trans habs_le (mul_le_mul_of_nonneg_left hnorm_le (by norm_num))
    _ = 9600000 * (Real.log U₀) ^ (2 : ℕ) / U₀ := by
        dsimp [M_bd]; field_simp [show U₀ ≠ 0 by linarith]; ring
    _ ≤ 50000000 * (Real.log U₀) ^ (2 : ℕ) / U₀ := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        nlinarith [sq_nonneg (Real.log U₀)]

/-! ## Part 3: Soundararajan's Integrated Hadamard Inequality (Eq. 3.5) -/

/-- Finite-box Hadamard secondary zero sum `F_tilde` around `ρ₀ = 1/2 + i γ` on `xiZeroSetSymm U`. -/
def hadamardSumAt (U γ x : ℝ) : ℝ :=
  let ρ₀ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
  let σ_x : ℝ := 1 / 2 + (Real.log x)⁻¹
  ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
    (analyticOrderNatAt riemannXi ρ : ℝ) *
      ((σ_x - 1 / 2) / ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))

lemma hadamardSumAt_nonneg {U γ x : ℝ} (hx : 1 < x) :
    0 ≤ hadamardSumAt U γ x := by
  unfold hadamardSumAt
  dsimp only
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  refine Finset.sum_nonneg fun ρ _ => ?_
  have hnum : 0 ≤ (1 / 2 + (Real.log x)⁻¹) - 1 / 2 := by
    ring_nf; exact le_of_lt (inv_pos.mpr hlogx_pos)
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hnum (add_nonneg (sq_nonneg _) (sq_nonneg _)))

private lemma soundararajan_eq35_pt_bound (h_rh : RiemannZetaZerosOnLine)
    {T U γ σ : ℝ}
    (hT : Real.exp 2000 ≤ T)
    (hγ_lo : T < γ) (hγ_hi : γ ≤ 2 * T)
    (hnt_γ : IsNontrivialZetaZero ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)))
    (hU_lo : T ^ (12 : ℕ) ≤ U) (hU_hi : U ≤ T ^ (12 : ℕ) + 1)
    (hnz_U : ∀ u ∈ Set.Icc (-1 : ℝ) 5, riemannZeta ((u : ℂ) + (U : ℂ) * Complex.I) ≠ 0)
    (hhor_U : ∀ u ∈ Set.Icc (-1 : ℝ) 5,
      ‖logDeriv riemannZeta ((u : ℂ) + (U : ℂ) * Complex.I)‖ ≤
        90000 * (Real.log (T ^ (12 : ℕ))) ^ (2 : ℕ))
    (hσ_gt : 1 / 2 < σ) (hσ_le : σ ≤ 4) :
    -(logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * Complex.I)).re ≤
      ((1 / 2 : ℝ) * Real.log T + 12) - 1 / (σ - 1 / 2) -
        ∑ ρ ∈ (xiZeroSetSymm U).erase ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)),
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ))) := by
  have he2000 : (2000 : ℝ) < Real.exp 2000 := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hT_ge2000 : 2000 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  set ρ₀ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
  let U₀ : ℝ := T ^ (12 : ℕ)
  have hU₀_ge : 2 * γ + 20 ≤ U₀ := by
    dsimp [U₀]
    have hT2 : 5 * T ≤ T ^ (12 : ℕ) := by
      have : T * 5 ≤ T * (T ^ (11 : ℕ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hT_pos)
        have : (2000 : ℝ) ^ (11 : ℕ) ≤ T ^ (11 : ℕ) := pow_le_pow_left₀ (by norm_num) hT_ge2000 11
        linarith [show (5 : ℝ) ≤ (2000 : ℝ) ^ (11 : ℕ) by norm_num]
      linarith [show T * T ^ (11 : ℕ) = T ^ (12 : ℕ) by ring]
    linarith
  have herr_le1 : 50000000 * (Real.log U₀) ^ (2 : ℕ) / U₀ ≤ 1 := by
    dsimp [U₀]
    rw [Real.log_pow, Nat.cast_ofNat, div_le_one (by positivity)]
    have hlog_le_T : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT_pos]
    have hT3 : 7200000000 ≤ T ^ (10 : ℕ) := by
      have : (2000 : ℝ) ^ (10 : ℕ) ≤ T ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) hT_ge2000 10
      linarith [show (7200000000 : ℝ) ≤ (2000 : ℝ) ^ (10 : ℕ) by norm_num]
    have hsq : (12 * Real.log T) ^ (2 : ℕ) ≤ 144 * (T ^ (2 : ℕ)) := by
      have : (Real.log T) ^ (2 : ℕ) ≤ T ^ (2 : ℕ) :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le_T 2
      linarith
    calc
      50000000 * (12 * Real.log T) ^ (2 : ℕ)
        ≤ 50000000 * (144 * T ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = 7200000000 * T ^ (2 : ℕ) := by ring
      _ ≤ T ^ (10 : ℕ) * T ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hT3 (by positivity)
      _ = T ^ (12 : ℕ) := by ring
  have hρ₀_mem : ρ₀ ∈ xiZeroSetSymm U := by
    unfold xiZeroSetSymm
    refine Finset.mem_union_left _ ((mem_zetaZeroSetIoc le_rfl).mpr ⟨hnt_γ, ?_, ?_⟩)
    · simp [ρ₀]; linarith
    · simp [ρ₀]; linarith [hU₀_ge]
  have hm₀_ge1 : (1 : ℝ) ≤ (analyticOrderNatAt riemannXi ρ₀ : ℝ) := by
    have hord := analyticOrderNatAt_riemannXi_eq_zetaZeroMult (ρ := ρ₀) (by simp [ρ₀]) hnt_γ.2.2
    rw [hord]
    exact_mod_cast Nat.succ_le_of_lt ((zetaZeroMult_pos_iff hnt_γ.2.2).mpr hnt_γ.1)
  let s : ℂ := (σ : ℂ) + (γ : ℂ) * Complex.I
  have hs1 : s ≠ 1 := fun h1 => by have := congrArg Complex.im h1; simp [s] at this; linarith
  have hzeta_nz : riemannZeta s ≠ 0 := by
    intro h0
    have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩; have := congrArg Complex.im hn; simp [s] at this; linarith
    have hre := h_rh s h0 htriv hs1
    simp [s] at hre; linarith
  have hxi_eq := congrArg Complex.re
    (logDeriv_riemannXi_eq (s := s) (by simp [s]; linarith) hs1 hzeta_nz)
  simp only [Complex.add_re, Complex.sub_re] at hxi_eq
  have hap := re_logDeriv_riemannXi_approx h_rh hσ_gt hσ_le
    (by linarith : 20 ≤ γ) hU₀_ge hU_lo hU_hi hnz_U hhor_U
  have hxi_lo : (∑ ρ ∈ xiZeroSetSymm U,
      (analyticOrderNatAt riemannXi ρ : ℝ) *
        ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))) - 1 ≤
      (logDeriv riemannXi s).re := by
    have h1 := (abs_le.mp hap).1
    linarith [herr_le1]
  have hsplit_ρ₀ : (∑ ρ ∈ xiZeroSetSymm U,
      (analyticOrderNatAt riemannXi ρ : ℝ) *
        ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))) =
      (analyticOrderNatAt riemannXi ρ₀ : ℝ) * (1 / (σ - 1 / 2)) +
        ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ))) := by
    rw [← Finset.add_sum_erase _ _ hρ₀_mem]
    congr 1
    have hρ₀_im : ρ₀.im = γ := by simp [ρ₀]
    rw [hρ₀_im, sub_self]
    have hpos : σ - 1 / 2 ≠ 0 := ne_of_gt (sub_pos.mpr hσ_gt)
    congr 1
    rw [zero_pow two_ne_zero, add_zero, sq, div_mul_eq_div_div, div_self hpos]
  have hm₀_term : 1 / (σ - 1 / 2) ≤ (analyticOrderNatAt riemannXi ρ₀ : ℝ) * (1 / (σ - 1 / 2)) :=
    le_mul_of_one_le_left (one_div_nonneg.mpr (le_of_lt (sub_pos.mpr hσ_gt))) hm₀_ge1
  have hs_im : s.im = γ := by simp [s]
  have hs2_im : |(s / 2).im| = γ / 2 := by
    rw [Complex.div_ofNat_im, hs_im, abs_of_pos (by linarith : 0 < γ / 2)]
  have hdig_re : ((1 / 2 : ℂ) * Complex.digamma (s / 2)).re ≤ (1 / 2 : ℝ) * Real.log T + 8 := by
    have hd := norm_digamma_sub_log_le (z := s / 2)
      (by simp [s]; linarith) (by simp [s]; linarith) (by rw [hs2_im]; linarith)
    have hre_le : (Complex.digamma (s / 2) - (Real.log |(s / 2).im| : ℂ)).re ≤ 15 :=
      le_trans (Complex.re_le_norm _) hd
    simp only [Complex.sub_re, Complex.ofReal_re] at hre_le
    rw [hs2_im] at hre_le
    have hlog_γ2 : Real.log (γ / 2) ≤ Real.log T :=
      Real.log_le_log (by linarith) (by linarith)
    have hmul_re : ((1 / 2 : ℂ) * Complex.digamma (s / 2)).re =
        (1 / 2 : ℝ) * (Complex.digamma (s / 2)).re := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    rw [hmul_re]
    linarith
  have h1s : ((1 : ℂ) / s).re ≤ 1 := by
    refine le_trans (Complex.re_le_norm _) ?_
    rw [norm_div, norm_one]
    have : (1 : ℝ) ≤ ‖s‖ := le_trans (by rw [hs_im, abs_of_pos (by linarith)]; linarith)
      (Complex.abs_im_le_norm s)
    exact (one_div_le_one_div_of_le zero_lt_one this).trans (by norm_num)
  have h1s1 : ((1 : ℂ) / (s - 1)).re ≤ 1 := by
    refine le_trans (Complex.re_le_norm _) ?_
    rw [norm_div, norm_one]
    have hs1_im : |(s - 1).im| = γ := by
      rw [Complex.sub_im, Complex.one_im, sub_zero, hs_im, abs_of_pos (by linarith)]
    have : (1 : ℝ) ≤ ‖s - 1‖ := le_trans (by rw [hs1_im]; linarith) (Complex.abs_im_le_norm (s - 1))
    exact (one_div_le_one_div_of_le zero_lt_one this).trans (by norm_num)
  have hpi_nn : 0 ≤ ((1 / 2 : ℂ) * (Real.log Real.pi : ℂ)).re := by
    have : ((1 / 2 : ℂ) * (Real.log Real.pi : ℂ)).re = (1 / 2 : ℝ) * Real.log Real.pi := by
      simp
    rw [this]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Real.two_le_pi]))
  linarith [hxi_eq, hxi_lo, hsplit_ρ₀, hm₀_term, hdig_re, h1s, h1s1, hpi_nn]

private lemma soundararajan_eq35_int_eps
    {T U γ x ε : ℝ}
    (hγ_pos : 0 < γ)
    (hzeta_nz_gt : ∀ σ : ℝ, 1 / 2 < σ → riemannZeta ((σ : ℂ) + (γ : ℂ) * Complex.I) ≠ 0)
    (hpt_bound : ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 1 / 2 + (Real.log x)⁻¹ →
      -(logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * Complex.I)).re ≤
        ((1 / 2 : ℝ) * Real.log T + 12) - 1 / (σ - 1 / 2) -
          ∑ ρ ∈ (xiZeroSetSymm U).erase ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)),
            (analyticOrderNatAt riemannXi ρ : ℝ) *
              ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ))))
    (hε_pos : 0 < ε) (hε_lt : ε < (Real.log x)⁻¹) :
    let ρ₀ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
    let σ_x : ℝ := 1 / 2 + (Real.log x)⁻¹
    Real.log (‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (γ : ℂ) * Complex.I)‖ / ε) -
      Real.log ‖riemannZeta ((σ_x : ℂ) + (γ : ℂ) * Complex.I)‖ ≤
    ((1 / 2 : ℝ) * Real.log T + 12) * ((Real.log x)⁻¹ - ε) + Real.log (Real.log x) -
      ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((1 / 2 : ℝ) * (Real.log ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) -
            Real.log (ε ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))) := by
  intro ρ₀ σ_x
  let a_ε : ℝ := 1 / 2 + ε
  have ha_def : a_ε = 1 / 2 + ε := rfl
  have hσx_def : σ_x = 1 / 2 + (Real.log x)⁻¹ := rfl
  have ha_lt_x : a_ε < σ_x := by rw [ha_def, hσx_def]; linarith
  have ha_le_x : a_ε ≤ σ_x := le_of_lt ha_lt_x
  have hcont_lhs : ContinuousOn
      (fun σ : ℝ => -(logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * Complex.I)).re)
      (Set.Icc a_ε σ_x) := by
    refine ContinuousOn.neg fun σ hσ => ?_
    let seg : ℝ → ℂ := fun u => (u : ℂ) + (γ : ℂ) * Complex.I
    have hs1 : seg σ ≠ 1 := by intro h; have := congrArg Complex.im h; simp [seg] at this; linarith
    have hσ1 : 1 / 2 + ε ≤ σ := hσ.1
    have hnz : riemannZeta (seg σ) ≠ 0 := hzeta_nz_gt σ (by linarith)
    have han := analyticOn_riemannZeta (seg σ) hs1
    have hc_seg : Continuous seg := Complex.continuous_ofReal.add continuous_const
    have h1 := han.deriv.continuousAt.comp hc_seg.continuousAt (x := σ)
    have h2 := (han.continuousAt.comp hc_seg.continuousAt (x := σ)).inv₀ hnz
    have hc_at : ContinuousAt (fun u : ℝ => logDeriv riemannZeta (seg u)) σ := by
      simpa only [logDeriv_apply, div_eq_mul_inv, Pi.mul_def, Pi.inv_def, Function.comp_def] using h1.mul h2
    exact (Complex.continuous_re.continuousAt.comp hc_at).continuousWithinAt
  have hftc_lhs : (∫ σ : ℝ in a_ε..σ_x, -(logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * Complex.I)).re) =
      Real.log ‖riemannZeta ((a_ε : ℂ) + (γ : ℂ) * Complex.I)‖ -
        Real.log ‖riemannZeta ((σ_x : ℂ) + (γ : ℂ) * Complex.I)‖ := by
    have hd : ∀ σ ∈ Set.uIcc a_ε σ_x,
        HasDerivAt (fun u : ℝ => -Real.log ‖riemannZeta ((u : ℂ) + (γ : ℂ) * Complex.I)‖)
          (-(logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * Complex.I)).re) σ := by
      intro σ hσ
      rw [Set.uIcc_of_le ha_le_x] at hσ
      have hσ1 : 1 / 2 + ε ≤ σ := hσ.1
      have hgt : 1 / 2 < σ := by linarith
      have hs1 : (σ : ℂ) + (γ : ℂ) * Complex.I ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      exact (hasDerivAt_log_norm_horiz (differentiableAt_riemannZeta hs1) (hzeta_nz_gt σ hgt)).neg
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont_lhs.intervalIntegrable_of_Icc ha_le_x)
    linarith
  let rhs_fn : ℝ → ℝ := fun σ =>
    ((1 / 2 : ℝ) * Real.log T + 12) - 1 / (σ - 1 / 2) -
      ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))
  have hrhs_def : rhs_fn = fun σ =>
      ((1 / 2 : ℝ) * Real.log T + 12) - 1 / (σ - 1 / 2) -
        ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ))) := rfl
  have hrhs_cont : ContinuousOn rhs_fn (Set.Icc a_ε σ_x) := by
    rw [hrhs_def]
    have hc_p1 : ContinuousOn (fun σ : ℝ => 1 / (σ - 1 / 2)) (Set.Icc a_ε σ_x) := by
      intro σ hσ
      have hσ1 : 1 / 2 + ε ≤ σ := hσ.1
      have hne : σ - 1 / 2 ≠ 0 := ne_of_gt (by linarith)
      have hc_sub : ContinuousAt (fun u : ℝ => u - 1 / 2) σ :=
        (continuous_id.sub continuous_const).continuousAt
      exact (continuousAt_const.div hc_sub hne).continuousWithinAt
    have hc_p2 : ContinuousOn
        (fun σ : ℝ => ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ))))
        (Set.Icc a_ε σ_x) := by
      refine continuousOn_sum_finset_real_sh _ fun ρ _ => ?_
      intro σ hσ
      have hσ1 : 1 / 2 + ε ≤ σ := hσ.1
      have hne : (σ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ) ≠ 0 :=
        ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (sq_nonneg _))
      have hc_num : ContinuousAt (fun u : ℝ => u - 1 / 2) σ :=
        (continuous_id.sub continuous_const).continuousAt
      have hc_den : ContinuousAt (fun u : ℝ => (u - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) σ :=
        (((continuous_id.sub continuous_const).pow 2).add continuous_const).continuousAt
      exact (continuousAt_const.mul (hc_num.div hc_den hne)).continuousWithinAt
    exact (continuousOn_const.sub hc_p1).sub hc_p2
  have hint_mono := intervalIntegral.integral_mono_on ha_le_x
    (hcont_lhs.intervalIntegrable_of_Icc (μ := volume) ha_le_x)
    (hrhs_cont.intervalIntegrable_of_Icc (μ := volume) ha_le_x)
    (fun σ hσ => hpt_bound σ (by have hσ1 : 1 / 2 + ε ≤ σ := hσ.1; linarith) hσ.2)
  let prim_fn : ℝ → ℝ := fun σ =>
    ((1 / 2 : ℝ) * Real.log T + 12) * σ - Real.log (σ - 1 / 2) -
      ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((1 / 2 : ℝ) * Real.log ((σ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))
  have hprim_def : ∀ σ : ℝ, prim_fn σ =
      ((1 / 2 : ℝ) * Real.log T + 12) * σ - Real.log (σ - 1 / 2) -
        ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((1 / 2 : ℝ) * Real.log ((σ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ))) := fun _ => rfl
  have hd_prim : ∀ σ ∈ Set.uIcc a_ε σ_x, HasDerivAt prim_fn (rhs_fn σ) σ := by
    intro σ hσ
    rw [Set.uIcc_of_le ha_le_x] at hσ
    have hσ1 : 1 / 2 + ε ≤ σ := hσ.1
    have hgt : 0 < σ - 1 / 2 := by linarith
    have hd1 : HasDerivAt (fun u : ℝ => ((1 / 2 : ℝ) * Real.log T + 12) * u)
        ((1 / 2 : ℝ) * Real.log T + 12) σ := by
      simpa using (hasDerivAt_id σ).const_mul ((1 / 2 : ℝ) * Real.log T + 12)
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (u - 1 / 2)) (1 / (σ - 1 / 2)) σ := by
      simpa [one_div] using ((hasDerivAt_id σ).sub_const (1 / 2 : ℝ)).log (ne_of_gt hgt)
    have hd3 : HasDerivAt
        (fun u : ℝ => ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((1 / 2 : ℝ) * Real.log ((u - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ))))
        (∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))) σ := by
      refine HasDerivAt.fun_sum fun ρ _ => ?_
      have hpos_d : 0 < (σ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ) :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos hgt) (sq_nonneg _)
      have hd_q : HasDerivAt (fun u : ℝ => (u - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ))
          (2 * (σ - 1 / 2)) σ := by
        simpa [Nat.cast_ofNat, pow_one] using
          (((hasDerivAt_id σ).sub_const (1 / 2 : ℝ)).pow 2).add_const ((γ - ρ.im) ^ (2 : ℕ))
      refine ((hd_q.log (ne_of_gt hpos_d)).const_mul (1 / 2 : ℝ)).const_mul
        (analyticOrderNatAt riemannXi ρ : ℝ) |>.congr_deriv ?_
      ring
    exact (hd1.sub hd2).sub hd3
  have hftc_rhs := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prim
    (hrhs_cont.intervalIntegrable_of_Icc ha_le_x)
  rw [hftc_lhs, hftc_rhs] at hint_mono
  have hσx_sub : σ_x - 1 / 2 = (Real.log x)⁻¹ := by rw [hσx_def]; ring
  have ha_sub : a_ε - 1 / 2 = ε := by rw [ha_def]; ring
  have hlen_sub : σ_x - a_ε = (Real.log x)⁻¹ - ε := by rw [hσx_def, ha_def]; ring
  have hlog_div_ε : Real.log (‖riemannZeta ((a_ε : ℂ) + (γ : ℂ) * Complex.I)‖ / ε) =
      Real.log ‖riemannZeta ((a_ε : ℂ) + (γ : ℂ) * Complex.I)‖ - Real.log ε :=
    Real.log_div (norm_ne_zero_iff.mpr (hzeta_nz_gt a_ε (by rw [ha_def]; linarith))) (ne_of_gt hε_pos)
  have hlog_inv_logx : -Real.log (σ_x - 1 / 2) = Real.log (Real.log x) := by
    rw [hσx_sub, Real.log_inv, neg_neg]
  have hsum_diff : (∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((1 / 2 : ℝ) * Real.log ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))) -
      (∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((1 / 2 : ℝ) * Real.log ((a_ε - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))) =
      ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((1 / 2 : ℝ) * (Real.log ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) -
            Real.log (ε ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [ha_sub]; ring
  have hprim_diff : prim_fn σ_x - prim_fn a_ε =
      ((1 / 2 : ℝ) * Real.log T + 12) * ((Real.log x)⁻¹ - ε) + Real.log (Real.log x) + Real.log ε -
        ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((1 / 2 : ℝ) * (Real.log ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) -
              Real.log (ε ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))) := by
    rw [hprim_def σ_x, hprim_def a_ε]
    rw [ha_sub] at hsum_diff ⊢
    linarith [hlen_sub, hlog_inv_logx, hsum_diff]
  have hmul_I : ((1 / 2 + ε : ℝ) : ℂ) + (γ : ℂ) * Complex.I = (a_ε : ℂ) + (γ : ℂ) * Complex.I := rfl
  rw [hmul_I, hlog_div_ε]
  linarith [hint_mono, hprim_diff]

/-- **Soundararajan's Integrated Hadamard Inequality (Eq. 3.5)**
(Kirila 2020, p. 479, eq. (3.5); Soundararajan 2009, p. 985):
Proved unconditionally from Mathlib `v4.36.0` under `RiemannZetaZerosOnLine`. -/
theorem soundararajan_eq35 (h_rh : RiemannZetaZerosOnLine)
    {T U γ x : ℝ}
    (hT : Real.exp 2000 ≤ T)
    (hγ_lo : T < γ) (hγ_hi : γ ≤ 2 * T)
    (hnt_γ : IsNontrivialZetaZero ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)))
    (hx2 : 2 ≤ x) (_hxT2 : x ≤ T ^ (2 : ℕ))
    (hU_lo : T ^ (12 : ℕ) ≤ U) (hU_hi : U ≤ T ^ (12 : ℕ) + 1)
    (hnz_U : ∀ u ∈ Set.Icc (-1 : ℝ) 5, riemannZeta ((u : ℂ) + (U : ℂ) * Complex.I) ≠ 0)
    (hhor_U : ∀ u ∈ Set.Icc (-1 : ℝ) 5,
      ‖logDeriv riemannZeta ((u : ℂ) + (U : ℂ) * Complex.I)‖ ≤
        90000 * (Real.log (T ^ (12 : ℕ))) ^ (2 : ℕ))
    (hderiv_nz : deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) ≠ 0) :
    Real.log ‖deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ))‖ ≤
      Real.log ‖riemannZeta (((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + Complex.I * (γ : ℂ))‖ +
      Real.log (Real.log x) - (1 / 2 : ℝ) * (Real.log x)⁻¹ * hadamardSumAt U γ x +
      (1 / 2 : ℝ) * (Real.log T / Real.log x) + 50 := by
  have he2000 : (2000 : ℝ) < Real.exp 2000 := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hT_ge2000 : 2000 ≤ T := by linarith
  have hx_gt1 : 1 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := div_one_add_le_log_one_add (u := 1) zero_le_one
    norm_num at h; exact h
  have hinv_logx_le2 : (Real.log x)⁻¹ ≤ 2 := by
    have hl : (1 / 2 : ℝ) ≤ Real.log x := le_trans hlog2_ge (Real.log_le_log zero_lt_two hx2)
    have hd := one_div_le_one_div_of_le (by norm_num) hl
    norm_num at hd; exact hd
  set ρ₀ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
  set σ_x : ℝ := 1 / 2 + (Real.log x)⁻¹
  have hσx_gt : 1 / 2 < σ_x := by dsimp only [σ_x]; linarith [inv_pos.mpr hlogx_pos]
  have hσx_le : σ_x ≤ 4 := by dsimp only [σ_x]; linarith
  have hzeta_nz_gt : ∀ σ : ℝ, 1 / 2 < σ → riemannZeta ((σ : ℂ) + (γ : ℂ) * Complex.I) ≠ 0 := by
    intro σ hσ h0
    have hs1 : (σ : ℂ) + (γ : ℂ) * Complex.I ≠ 1 := by
      intro h1; have := congrArg Complex.im h1; simp at this; linarith
    have htriv : ¬∃ n : ℕ, (σ : ℂ) + (γ : ℂ) * Complex.I = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩; have := congrArg Complex.im hn; simp at this; linarith
    have hre := h_rh _ h0 htriv hs1
    simp at hre; linarith
  have hpt_bound : ∀ σ : ℝ, 1 / 2 < σ → σ ≤ σ_x →
      -(logDeriv riemannZeta ((σ : ℂ) + (γ : ℂ) * Complex.I)).re ≤
        ((1 / 2 : ℝ) * Real.log T + 12) - 1 / (σ - 1 / 2) -
          ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
            (analyticOrderNatAt riemannXi ρ : ℝ) *
              ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ))) :=
    fun _ hgt hle => soundararajan_eq35_pt_bound h_rh hT hγ_lo hγ_hi hnt_γ hU_lo hU_hi hnz_U hhor_U
      hgt (le_trans hle hσx_le)
  have hΔ_ne : ∀ ρ ∈ (xiZeroSetSymm U).erase ρ₀, γ - ρ.im ≠ 0 := by
    intro ρ hρ heq_im
    obtain ⟨hne_ρ₀, hmemU⟩ := Finset.mem_erase.mp hρ
    have hρ_re : ρ.re = 1 / 2 := by
      unfold xiZeroSetSymm at hmemU
      rcases Finset.mem_union.mp hmemU with h1 | h2
      · obtain ⟨hnt, _, _⟩ := (mem_zetaZeroSetIoc le_rfl).mp h1
        exact h_rh ρ hnt.1 hnt.2.1 hnt.2.2
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨hnt, _, _⟩ := (mem_zetaZeroSetIoc le_rfl).mp hq
        simpa using h_rh q hnt.1 hnt.2.1 hnt.2.2
    apply hne_ρ₀
    apply Complex.ext
    · simp [ρ₀, hρ_re]
    · simp [ρ₀]; linarith
  have hint_eps : ∀ ε : ℝ, 0 < ε → ε < (Real.log x)⁻¹ →
      Real.log (‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (γ : ℂ) * Complex.I)‖ / ε) -
        Real.log ‖riemannZeta ((σ_x : ℂ) + (γ : ℂ) * Complex.I)‖ ≤
      ((1 / 2 : ℝ) * Real.log T + 12) * ((Real.log x)⁻¹ - ε) + Real.log (Real.log x) -
        ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((1 / 2 : ℝ) * (Real.log ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) -
              Real.log (ε ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))) :=
    fun _ h1 h2 => soundararajan_eq35_int_eps (by linarith : 0 < γ) hzeta_nz_gt hpt_bound h1 h2
  have htend_lhs : Filter.Tendsto
      (fun ε : ℝ =>
        Real.log (‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (γ : ℂ) * Complex.I)‖ / ε) -
          Real.log ‖riemannZeta ((σ_x : ℂ) + (γ : ℂ) * Complex.I)‖)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.log ‖deriv riemannZeta ρ₀‖ -
        Real.log ‖riemannZeta ((σ_x : ℂ) + (γ : ℂ) * Complex.I)‖)) := by
    refine Filter.Tendsto.sub ?_ tendsto_const_nhds
    let ray : ℝ → ℂ := fun ε => ((1 / 2 + ε : ℝ) : ℂ) + (γ : ℂ) * Complex.I
    have hray0 : ray 0 = ρ₀ := by dsimp [ray, ρ₀]; push_cast; ring
    have hd_ray : HasDerivAt ray 1 0 := by
      have hr : HasDerivAt (fun ε : ℝ => 1 / 2 + ε) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)
      exact hr.ofReal_comp.add_const ((γ : ℂ) * Complex.I)
    have hρ₀_ne1 : ρ₀ ≠ 1 := fun h1 => by have := congrArg Complex.im h1; simp [ρ₀] at this; linarith
    have hd_comp : HasDerivAt (riemannZeta ∘ ray) (deriv riemannZeta ρ₀) 0 :=
      ((differentiableAt_riemannZeta hρ₀_ne1).hasDerivAt.comp_of_eq 0 hd_ray hray0.symm).congr_deriv (mul_one _)
    have hsl := hasDerivAt_iff_tendsto_slope.mp hd_comp
    have hnorm_sl : Filter.Tendsto (fun ε : ℝ => ‖slope (riemannZeta ∘ ray) 0 ε‖)
        (nhdsWithin 0 ({0}ᶜ)) (nhds ‖deriv riemannZeta ρ₀‖) :=
      continuous_norm.continuousAt.tendsto.comp hsl
    have hsub_ioi : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun u hu => ne_of_gt hu
    have hnorm_ioi : Filter.Tendsto (fun ε : ℝ => ‖riemannZeta (ray ε)‖ / ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖deriv riemannZeta ρ₀‖) := by
      have hmono := hnorm_sl.mono_left (nhdsWithin_mono 0 hsub_ioi)
      refine hmono.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [slope_def_module, Function.comp_apply, hray0, hnt_γ.1, sub_zero, norm_smul,
        norm_inv, Real.norm_eq_abs, abs_of_pos hε, inv_mul_eq_div]
    exact (Real.continuousAt_log (norm_ne_zero_iff.mpr hderiv_nz)).tendsto.comp hnorm_ioi
  have htend_rhs : Filter.Tendsto
      (fun ε : ℝ =>
        ((1 / 2 : ℝ) * Real.log T + 12) * ((Real.log x)⁻¹ - ε) + Real.log (Real.log x) -
          ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
            (analyticOrderNatAt riemannXi ρ : ℝ) *
              ((1 / 2 : ℝ) * (Real.log ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) -
                Real.log (ε ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((1 / 2 : ℝ) * Real.log T + 12) * (Real.log x)⁻¹ + Real.log (Real.log x) -
        ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((1 / 2 : ℝ) * (Real.log ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) -
              Real.log (0 ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))))) := by
    have hc_on : ContinuousOn
        (fun ε : ℝ =>
          ((1 / 2 : ℝ) * Real.log T + 12) * ((Real.log x)⁻¹ - ε) + Real.log (Real.log x) -
            ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
              (analyticOrderNatAt riemannXi ρ : ℝ) *
                ((1 / 2 : ℝ) * (Real.log ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) -
                  Real.log (ε ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ))))) (Set.univ : Set ℝ) := by
      refine (ContinuousOn.add
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        continuousOn_const).sub ?_
      refine continuousOn_sum_finset_real_sh _ fun ρ hρ => ?_
      have hlog_c : ContinuousOn (fun ε : ℝ => Real.log (ε ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ))) Set.univ := by
        intro ε _
        have hpos : ε ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ) ≠ 0 :=
          ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (hΔ_ne ρ hρ)))
        have hc_q : ContinuousAt (fun u : ℝ => u ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) ε :=
          ((continuous_id.pow 2).add continuous_const).continuousAt
        exact (hc_q.log hpos).continuousWithinAt
      exact continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.sub hlog_c))
    have hc_fn : ContinuousAt
        (fun ε : ℝ =>
          ((1 / 2 : ℝ) * Real.log T + 12) * ((Real.log x)⁻¹ - ε) + Real.log (Real.log x) -
            ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
              (analyticOrderNatAt riemannXi ρ : ℝ) *
                ((1 / 2 : ℝ) * (Real.log ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) -
                  Real.log (ε ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ))))) 0 :=
      hc_on.continuousAt Filter.univ_mem
    have ht0 : Filter.Tendsto
        (fun ε : ℝ =>
          ((1 / 2 : ℝ) * Real.log T + 12) * ((Real.log x)⁻¹ - ε) + Real.log (Real.log x) -
            ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
              (analyticOrderNatAt riemannXi ρ : ℝ) *
                ((1 / 2 : ℝ) * (Real.log ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) -
                  Real.log (ε ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((1 / 2 : ℝ) * Real.log T + 12) * ((Real.log x)⁻¹ - 0) + Real.log (Real.log x) -
          ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
            (analyticOrderNatAt riemannXi ρ : ℝ) *
              ((1 / 2 : ℝ) * (Real.log ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) -
                Real.log (0 ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))))) :=
      hc_fn.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using ht0
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      Real.log (‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + (γ : ℂ) * Complex.I)‖ / ε) -
        Real.log ‖riemannZeta ((σ_x : ℂ) + (γ : ℂ) * Complex.I)‖ ≤
      ((1 / 2 : ℝ) * Real.log T + 12) * ((Real.log x)⁻¹ - ε) + Real.log (Real.log x) -
        ∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((1 / 2 : ℝ) * (Real.log ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) -
              Real.log (ε ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))) := by
    have hmem_ioi : Set.Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := self_mem_nhdsWithin
    have hmem_iio : Set.Iio (Real.log x)⁻¹ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (inv_pos.mpr hlogx_pos))
    filter_upwards [hmem_ioi, hmem_iio] with ε h1 h2
    exact hint_eps ε h1 h2
  have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hlim_le := le_of_tendsto_of_tendsto htend_lhs htend_rhs hev
  have hdamp_sum : -(∑ ρ ∈ (xiZeroSetSymm U).erase ρ₀,
      (analyticOrderNatAt riemannXi ρ : ℝ) *
        ((1 / 2 : ℝ) * (Real.log ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) -
          Real.log (0 ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ))))) ≤
      -(1 / 2 : ℝ) * (Real.log x)⁻¹ * hadamardSumAt U γ x := by
    unfold hadamardSumAt
    have hσx_sub : σ_x - 1 / 2 = (Real.log x)⁻¹ := by dsimp [σ_x]; ring
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have hΔ := hΔ_ne ρ hρ
    have hd := hadamard_pair_log_damping hσx_gt hΔ
    have hlog_eq : Real.log ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) -
        Real.log (0 ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) =
        Real.log (((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) / (γ - ρ.im) ^ (2 : ℕ)) := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      exact (Real.log_div (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hσx_gt)) (sq_nonneg _)))
        (ne_of_gt (sq_pos_of_ne_zero hΔ))).symm
    rw [hlog_eq]
    have hm := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannXi ρ))
    have hlhs : -((analyticOrderNatAt riemannXi ρ : ℝ) *
        ((1 / 2 : ℝ) * Real.log (((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) / (γ - ρ.im) ^ (2 : ℕ)))) =
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          (-(1 / 2 : ℝ) * Real.log (((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)) / (γ - ρ.im) ^ (2 : ℕ))) := by ring
    have hrhs : -(1 / 2 : ℝ) * (Real.log x)⁻¹ *
        ((analyticOrderNatAt riemannXi ρ : ℝ) *
          (((1 / 2 + (Real.log x)⁻¹) - 1 / 2) /
            (((1 / 2 + (Real.log x)⁻¹) - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))) =
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          (-(1 / 2 : ℝ) * (σ_x - 1 / 2) *
            ((σ_x - 1 / 2) / ((σ_x - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))) := by
      conv_rhs => rw [hσx_sub]
      ring
    rw [hlhs, hrhs]; exact hm
  have hI_comm : ((σ_x : ℂ) + Complex.I * (γ : ℂ)) = ((σ_x : ℂ) + (γ : ℂ) * Complex.I) := by ring
  rw [hI_comm]
  have hconst_err : ((1 / 2 : ℝ) * Real.log T + 12) * (Real.log x)⁻¹ ≤
      (1 / 2 : ℝ) * (Real.log T / Real.log x) + 50 := by
    rw [show Real.log T / Real.log x = Real.log T * (Real.log x)⁻¹ from div_eq_mul_inv _ _]
    nlinarith [hinv_logx_le2]
  linarith [hlim_le, hdamp_sum, hconst_err]

/-! ## Part 4: Quantitative Finite-Height Fejér–Perron Kernel & Right Vertical Edge (`Re(z) = 5`) -/

/-- Single-ratio finite-height Fejér–Perron kernel inequality:
For `0 < q`, `1 ≤ c`, `10 ≤ U₀`, and `2 * c ≤ U₀`,
`‖(1 / (2πi)) * (i * ∫_{-U₀}^{U₀} exp((c + i y) log q) / (c + i y)^2 dy) - (if 1 ≤ q then log q else 0)‖ ≤ q^c / U₀`.
Proved cleanly via Cauchy–Goursat on `[c, U₀] × [-U₀, U₀]` (`q ≤ 1`) and double-pole Cauchy at `0`
on `[-U₀, c] × [-U₀, U₀]` (`1 < q`). -/
theorem fejer_perron_single_le {q c U₀ : ℝ}
    (hq : 0 < q) (hc : 1 ≤ c) (hU₀ : 10 ≤ U₀) (hcU : 2 * c ≤ U₀) :
    ‖((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        (Complex.I * ∫ y : ℝ in (-U₀)..U₀,
          Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (Real.log q : ℂ)) /
            ((c : ℂ) + (y : ℂ) * Complex.I) ^ (2 : ℕ)) -
      ((if 1 ≤ q then Real.log q else 0 : ℝ) : ℂ)‖ ≤
      (q ^ c) / U₀ := by
  have hU₀_pos : 0 < U₀ := by linarith
  have hqc_eq : Real.exp (c * Real.log q) = q ^ c := by
    rw [Real.rpow_def_of_pos hq, mul_comm]
  let F : ℂ → ℂ := fun z => Complex.exp (z * (Real.log q : ℂ)) / z ^ (2 : ℕ)
  have hF_norm : ∀ z : ℂ, z ≠ 0 → ‖F z‖ = Real.exp (z.re * Real.log q) / (‖z‖ ^ (2 : ℕ)) := by
    intro z _
    dsimp only [F]
    rw [norm_div, Complex.norm_exp, norm_pow]
    congr 1; congr 1
    simp [Complex.mul_re]
  by_cases hq1 : q ≤ 1
  · have hlogq_nonpos : Real.log q ≤ 0 := Real.log_nonpos (le_of_lt hq) hq1
    have htarget0 : ((if 1 ≤ q then Real.log q else 0 : ℝ) : ℂ) = 0 := by
      by_cases h1q : 1 ≤ q
      · have hqe1 : q = 1 := le_antisymm hq1 h1q
        simp [hqe1]
      · simp [h1q]
    rw [htarget0, sub_zero]
    have hab : c ≤ U₀ := by linarith
    have hcd : -U₀ ≤ U₀ := by linarith
    have hdiff_on : DifferentiableOn ℂ F (Set.Icc c U₀ ×ℂ Set.Icc (-U₀) U₀) := by
      intro z hz
      have hz_re : c ≤ z.re := (Complex.mem_reProdIm.mp hz).1.1
      have hz_ne : z ≠ 0 := fun h0 => by rw [h0] at hz_re; simp at hz_re; linarith
      have hd_num : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w * (Real.log q : ℂ))) z :=
        Complex.differentiable_exp.differentiableAt.comp z (differentiableAt_id.mul_const _)
      exact (hd_num.div (differentiableAt_id.pow 2) (pow_ne_zero 2 hz_ne)).differentiableWithinAt
    have hrect0 := rectBoundaryIntegral_eq_zero_of_differentiableOn
      (a := c) (b := U₀) (c := -U₀) (d := U₀) hab hcd hdiff_on
    unfold rectBoundaryIntegral at hrect0
    have hleft_eq : Complex.I * (∫ y : ℝ in (-U₀)..U₀, F ((c : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ x : ℝ in c..U₀, F ((x : ℂ) + ((-U₀ : ℝ) : ℂ) * Complex.I)) -
          (∫ x : ℝ in c..U₀, F ((x : ℂ) + (U₀ : ℂ) * Complex.I)) +
          Complex.I * (∫ y : ℝ in (-U₀)..U₀, F ((U₀ : ℂ) + (y : ℂ) * Complex.I)) := by
      linear_combination -hrect0
    have hbd_pt : ∀ z : ℂ, c ≤ z.re → U₀ ≤ ‖z‖ → ‖F z‖ ≤ (q ^ c) / (U₀ ^ (2 : ℕ)) := by
      intro z hz_re hz_norm
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hU₀_pos hz_norm)
      rw [hF_norm z hz_ne]
      have hexp_le : Real.exp (z.re * Real.log q) ≤ q ^ c := by
        rw [← hqc_eq]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hz_re hlogq_nonpos)
      exact div_le_div₀ (Real.rpow_nonneg (le_of_lt hq) c) hexp_le (by positivity)
        (pow_le_pow_left₀ (le_of_lt hU₀_pos) hz_norm 2)
    have hb_bot : ‖∫ x : ℝ in c..U₀, F ((x : ℂ) + ((-U₀ : ℝ) : ℂ) * Complex.I)‖ ≤
        ((q ^ c) / (U₀ ^ (2 : ℕ))) * U₀ := by
      have hp : ∀ x ∈ Set.uIoc c U₀, ‖F ((x : ℂ) + ((-U₀ : ℝ) : ℂ) * Complex.I)‖ ≤ (q ^ c) / (U₀ ^ (2 : ℕ)) := by
        intro x hx; rw [Set.uIoc_of_le hab] at hx
        refine hbd_pt _ (by simp; linarith [hx.1]) ?_
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        simp [abs_of_pos hU₀_pos]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hp
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hb
      exact le_trans hb (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Real.rpow_nonneg (le_of_lt hq) c) (by positivity)))
    have hb_top : ‖∫ x : ℝ in c..U₀, F ((x : ℂ) + (U₀ : ℂ) * Complex.I)‖ ≤
        ((q ^ c) / (U₀ ^ (2 : ℕ))) * U₀ := by
      have hp : ∀ x ∈ Set.uIoc c U₀, ‖F ((x : ℂ) + (U₀ : ℂ) * Complex.I)‖ ≤ (q ^ c) / (U₀ ^ (2 : ℕ)) := by
        intro x hx; rw [Set.uIoc_of_le hab] at hx
        refine hbd_pt _ (by simp; linarith [hx.1]) ?_
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        simp [abs_of_pos hU₀_pos]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hp
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hb
      exact le_trans hb (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Real.rpow_nonneg (le_of_lt hq) c) (by positivity)))
    have hb_right : ‖Complex.I * ∫ y : ℝ in (-U₀)..U₀, F ((U₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        ((q ^ c) / (U₀ ^ (2 : ℕ))) * (2 * U₀) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hp : ∀ y ∈ Set.uIoc (-U₀) U₀, ‖F ((U₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (q ^ c) / (U₀ ^ (2 : ℕ)) := by
        intro y _
        refine hbd_pt _ (by simp [hab]) ?_
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        simp [abs_of_pos hU₀_pos]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hp
      rwa [show U₀ - (-U₀) = 2 * U₀ by ring, abs_of_pos (by linarith)] at hb
    have htot : ‖Complex.I * ∫ y : ℝ in (-U₀)..U₀, F ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        4 * ((q ^ c) / U₀) := by
      rw [hleft_eq]
      have t1 := norm_add_le
        ((∫ x : ℝ in c..U₀, F ((x : ℂ) + ((-U₀ : ℝ) : ℂ) * Complex.I)) -
          (∫ x : ℝ in c..U₀, F ((x : ℂ) + (U₀ : ℂ) * Complex.I)))
        (Complex.I * (∫ y : ℝ in (-U₀)..U₀, F ((U₀ : ℂ) + (y : ℂ) * Complex.I)))
      have t2 := norm_sub_le
        (∫ x : ℝ in c..U₀, F ((x : ℂ) + ((-U₀ : ℝ) : ℂ) * Complex.I))
        (∫ x : ℝ in c..U₀, F ((x : ℂ) + (U₀ : ℂ) * Complex.I))
      have halg : ((q ^ c) / (U₀ ^ (2 : ℕ))) * U₀ + ((q ^ c) / (U₀ ^ (2 : ℕ))) * U₀ +
          ((q ^ c) / (U₀ ^ (2 : ℕ))) * (2 * U₀) = 4 * ((q ^ c) / U₀) := by
        field_simp [ne_of_gt hU₀_pos]; ring
      linarith
    have h2pi_norm : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    change ‖((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      (Complex.I * ∫ y : ℝ in (-U₀)..U₀, F ((c : ℂ) + (y : ℂ) * Complex.I))‖ ≤ (q ^ c) / U₀
    rw [norm_mul, h2pi_norm]
    have hpi4 : (1 : ℝ) / (2 * Real.pi) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Real.two_le_pi])
    calc
      (1 / (2 * Real.pi)) * ‖Complex.I * ∫ y : ℝ in (-U₀)..U₀, F ((c : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (1 / 4) * (4 * ((q ^ c) / U₀)) :=
          mul_le_mul hpi4 htot (norm_nonneg _) (by norm_num)
      _ = (q ^ c) / U₀ := by ring
  · have hq_gt1 : 1 < q := lt_of_not_ge hq1
    have h1q : 1 ≤ q := le_of_lt hq_gt1
    have hlogq_pos : 0 < Real.log q := Real.log_pos hq_gt1
    simp only [h1q, ↓reduceIte]
    let g : ℂ → ℂ := fun z => Complex.exp (z * (Real.log q : ℂ))
    have hg_diff : DifferentiableOn ℂ g Set.univ := fun z _ =>
      (Complex.differentiable_exp.differentiableAt.comp z (differentiableAt_id.mul_const _)).differentiableWithinAt
    have hg_deriv0 : deriv g 0 = (Real.log q : ℂ) := by
      have h1 : HasDerivAt (fun z : ℂ => z * (Real.log q : ℂ)) (Real.log q : ℂ) 0 :=
        ((hasDerivAt_id (0 : ℂ)).mul_const (Real.log q : ℂ)).congr_deriv (by ring)
      have hd : HasDerivAt g (Real.log q : ℂ) 0 :=
        ((Complex.hasDerivAt_exp 0).comp_of_eq (0 : ℂ) h1 (by simp)).congr_deriv (by simp)
      exact hd.deriv
    have hab : -U₀ ≤ c := by linarith
    have hcd : -U₀ ≤ U₀ := by linarith
    have hrect_sq := rectBoundaryIntegral_div_sub_sq_on isOpen_univ hg_diff (Set.subset_univ _)
      (a := -U₀) (b := c) (c := -U₀) (d := U₀) (s := 0)
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    simp only [sub_zero, hg_deriv0] at hrect_sq
    change rectBoundaryIntegral F (-U₀) c (-U₀) U₀ =
      2 * (Real.pi : ℂ) * Complex.I * (Real.log q : ℂ) at hrect_sq
    unfold rectBoundaryIntegral at hrect_sq
    have hright_diff : Complex.I * (∫ y : ℝ in (-U₀)..U₀, F ((c : ℂ) + (y : ℂ) * Complex.I)) -
        2 * (Real.pi : ℂ) * Complex.I * (Real.log q : ℂ) =
        -(∫ x : ℝ in (-U₀)..c, F ((x : ℂ) + ((-U₀ : ℝ) : ℂ) * Complex.I)) +
          (∫ x : ℝ in (-U₀)..c, F ((x : ℂ) + (U₀ : ℂ) * Complex.I)) +
          Complex.I * (∫ y : ℝ in (-U₀)..U₀, F (((-U₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
      linear_combination hrect_sq
    have hbd_pt : ∀ z : ℂ, z.re ≤ c → U₀ ≤ ‖z‖ → ‖F z‖ ≤ (q ^ c) / (U₀ ^ (2 : ℕ)) := by
      intro z hz_re hz_norm
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hU₀_pos hz_norm)
      rw [hF_norm z hz_ne]
      have hexp_le : Real.exp (z.re * Real.log q) ≤ q ^ c := by
        rw [← hqc_eq]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz_re (le_of_lt hlogq_pos))
      exact div_le_div₀ (Real.rpow_nonneg (le_of_lt hq) c) hexp_le (by positivity)
        (pow_le_pow_left₀ (le_of_lt hU₀_pos) hz_norm 2)
    have hb_bot : ‖∫ x : ℝ in (-U₀)..c, F ((x : ℂ) + ((-U₀ : ℝ) : ℂ) * Complex.I)‖ ≤
        ((q ^ c) / (U₀ ^ (2 : ℕ))) * (c + U₀) := by
      have hp : ∀ x ∈ Set.uIoc (-U₀) c, ‖F ((x : ℂ) + ((-U₀ : ℝ) : ℂ) * Complex.I)‖ ≤ (q ^ c) / (U₀ ^ (2 : ℕ)) := by
        intro x hx; rw [Set.uIoc_of_le hab] at hx
        refine hbd_pt _ (by simp [hx.2]) ?_
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        simp [abs_of_pos hU₀_pos]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hp
      rwa [show c - (-U₀) = c + U₀ by ring, abs_of_pos (by linarith)] at hb
    have hb_top : ‖∫ x : ℝ in (-U₀)..c, F ((x : ℂ) + (U₀ : ℂ) * Complex.I)‖ ≤
        ((q ^ c) / (U₀ ^ (2 : ℕ))) * (c + U₀) := by
      have hp : ∀ x ∈ Set.uIoc (-U₀) c, ‖F ((x : ℂ) + (U₀ : ℂ) * Complex.I)‖ ≤ (q ^ c) / (U₀ ^ (2 : ℕ)) := by
        intro x hx; rw [Set.uIoc_of_le hab] at hx
        refine hbd_pt _ (by simp [hx.2]) ?_
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        simp [abs_of_pos hU₀_pos]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hp
      rwa [show c - (-U₀) = c + U₀ by ring, abs_of_pos (by linarith)] at hb
    have hb_left : ‖Complex.I * ∫ y : ℝ in (-U₀)..U₀, F (((-U₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        ((q ^ c) / (U₀ ^ (2 : ℕ))) * (2 * U₀) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hp : ∀ y ∈ Set.uIoc (-U₀) U₀, ‖F (((-U₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (q ^ c) / (U₀ ^ (2 : ℕ)) := by
        intro y _
        refine hbd_pt _ (by simp [hab]) ?_
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        simp [abs_of_pos hU₀_pos]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hp
      rwa [show U₀ - (-U₀) = 2 * U₀ by ring, abs_of_pos (by linarith)] at hb
    have htot : ‖Complex.I * (∫ y : ℝ in (-U₀)..U₀, F ((c : ℂ) + (y : ℂ) * Complex.I)) -
        2 * (Real.pi : ℂ) * Complex.I * (Real.log q : ℂ)‖ ≤ 5 * ((q ^ c) / U₀) := by
      rw [hright_diff]
      have t1 := norm_add_le
        (-(∫ x : ℝ in (-U₀)..c, F ((x : ℂ) + ((-U₀ : ℝ) : ℂ) * Complex.I)) +
          (∫ x : ℝ in (-U₀)..c, F ((x : ℂ) + (U₀ : ℂ) * Complex.I)))
        (Complex.I * (∫ y : ℝ in (-U₀)..U₀, F (((-U₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      have t2 := norm_add_le
        (-(∫ x : ℝ in (-U₀)..c, F ((x : ℂ) + ((-U₀ : ℝ) : ℂ) * Complex.I)))
        (∫ x : ℝ in (-U₀)..c, F ((x : ℂ) + (U₀ : ℂ) * Complex.I))
      rw [norm_neg] at t2
      have hlen_le : (c + U₀) + (c + U₀) + 2 * U₀ ≤ 5 * U₀ := by linarith
      have hM_nn : 0 ≤ (q ^ c) / (U₀ ^ (2 : ℕ)) := div_nonneg (Real.rpow_nonneg (le_of_lt hq) c) (by positivity)
      have h5 : ((q ^ c) / (U₀ ^ (2 : ℕ))) * (5 * U₀) = 5 * ((q ^ c) / U₀) := by
        field_simp [ne_of_gt hU₀_pos]
      nlinarith
    have h2pi_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hfactor : ((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        (Complex.I * ∫ y : ℝ in (-U₀)..U₀, F ((c : ℂ) + (y : ℂ) * Complex.I)) - (Real.log q : ℂ) =
        ((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
          (Complex.I * (∫ y : ℝ in (-U₀)..U₀, F ((c : ℂ) + (y : ℂ) * Complex.I)) -
            2 * (Real.pi : ℂ) * Complex.I * (Real.log q : ℂ)) := by
      field_simp [h2pi_ne]
    change ‖((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      (Complex.I * ∫ y : ℝ in (-U₀)..U₀, F ((c : ℂ) + (y : ℂ) * Complex.I)) - (Real.log q : ℂ)‖ ≤
      (q ^ c) / U₀
    rw [hfactor, norm_mul]
    have h2pi_norm : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    rw [h2pi_norm]
    have hpi6 : (1 : ℝ) / (2 * Real.pi) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
    calc
      (1 / (2 * Real.pi)) * ‖Complex.I * (∫ y : ℝ in (-U₀)..U₀, F ((c : ℂ) + (y : ℂ) * Complex.I)) -
          2 * (Real.pi : ℂ) * Complex.I * (Real.log q : ℂ)‖
        ≤ (1 / 6) * (5 * ((q ^ c) / U₀)) := mul_le_mul hpi6 htot (norm_nonneg _) (by norm_num)
      _ ≤ (q ^ c) / U₀ := by linarith [div_nonneg (Real.rpow_nonneg (le_of_lt hq) c) (le_of_lt hU₀_pos)]

/-- Shifted-endpoint Fejér–Perron inequality along `v ∈ [-U, U]` on `z(v) = 5 + i v` around `s = σ + i t`. -/
lemma fejer_perron_asym_le {q σ t T U : ℝ}
    (hq : 0 < q) (hσ_gt : 1 / 2 < σ) (hσ_le : σ ≤ 4)
    (hT : 2000 ≤ T) (ht_abs : |t| ≤ 3 * T)
    (hU_lo : T ^ (12 : ℕ) ≤ U) (hU_hi : U ≤ T ^ (12 : ℕ) + 1) :
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    ‖((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        (Complex.I * ∫ v : ℝ in (-U)..U,
          Complex.exp ((((5 : ℂ) + (v : ℂ) * Complex.I) - s) * (Real.log q : ℂ)) /
            (((5 : ℂ) + (v : ℂ) * Complex.I) - s) ^ (2 : ℕ)) -
      ((if 1 ≤ q then Real.log q else 0 : ℝ) : ℂ)‖ ≤
      3 * (q ^ (5 - σ)) / (T ^ (12 : ℕ)) := by
  intro s
  let U₀ : ℝ := T ^ (12 : ℕ)
  let c : ℝ := 5 - σ
  have hc_ge1 : 1 ≤ c := by dsimp only [c]; linarith
  have hc_le5 : c ≤ 5 := by dsimp only [c]; linarith
  have hT_pos : 0 < T := by linarith
  have h16T_le : 16 * T ≤ U₀ := by
    dsimp only [U₀]
    have : T * 16 ≤ T * (T ^ (11 : ℕ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hT_pos)
      have : (2000 : ℝ) ^ (11 : ℕ) ≤ T ^ (11 : ℕ) := pow_le_pow_left₀ (by norm_num) hT 11
      linarith [show (16 : ℝ) ≤ (2000 : ℝ) ^ (11 : ℕ) by norm_num]
    linarith [show T * T ^ (11 : ℕ) = T ^ (12 : ℕ) by ring]
  have hU₀_ge10 : 10 ≤ U₀ := by linarith
  have hcU : 2 * c ≤ U₀ := by linarith
  let g : ℝ → ℂ := fun y =>
    Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (Real.log q : ℂ)) /
      ((c : ℂ) + (y : ℂ) * Complex.I) ^ (2 : ℕ)
  have hg_cont : Continuous g := by
    have hc_z : Continuous (fun y : ℝ => (c : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hne : ∀ y : ℝ, (c : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun y h0 => by
      have : (((c : ℂ) + (y : ℂ) * Complex.I)).re = 0 := by rw [h0]; simp
      simp at this; linarith
    have hc_inv := continuous_one_div_sub_sq_sh hc_z (q := 0) (by simpa using hne)
    have hc_exp : Continuous (fun y : ℝ => Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (Real.log q : ℂ))) :=
      Complex.continuous_exp.comp (hc_z.mul continuous_const)
    have heq : g = fun y : ℝ => Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (Real.log q : ℂ)) *
        ((1 : ℂ) / (((c : ℂ) + (y : ℂ) * Complex.I) - 0) ^ (2 : ℕ)) := by
      ext y; dsimp only [g]; rw [sub_zero, div_eq_mul_one_div]
    rw [heq]; exact hc_exp.mul hc_inv
  have hshift_fn : ∀ v : ℝ,
      Complex.exp ((((5 : ℂ) + (v : ℂ) * Complex.I) - s) * (Real.log q : ℂ)) /
        (((5 : ℂ) + (v : ℂ) * Complex.I) - s) ^ (2 : ℕ) = g (v - t) := by
    intro v
    have hz : ((5 : ℂ) + (v : ℂ) * Complex.I) - s = (c : ℂ) + ((v - t : ℝ) : ℂ) * Complex.I := by
      dsimp only [s, c]; push_cast; ring
    dsimp only [g]; rw [hz]
  have hshift_int : (∫ v : ℝ in (-U)..U,
      Complex.exp ((((5 : ℂ) + (v : ℂ) * Complex.I) - s) * (Real.log q : ℂ)) /
        (((5 : ℂ) + (v : ℂ) * Complex.I) - s) ^ (2 : ℕ)) =
      ∫ y : ℝ in (-U - t)..(U - t), g y := by
    simp_rw [hshift_fn]
    exact intervalIntegral.integral_comp_sub_right g t
  rw [hshift_int]
  have hsplit : (∫ y : ℝ in (-U - t)..(U - t), g y) =
      (∫ y : ℝ in (-U - t)..(-U₀), g y) +
        (∫ y : ℝ in (-U₀)..U₀, g y) +
        (∫ y : ℝ in U₀..(U - t), g y) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-U - t) (-U₀))
      (hg_cont.intervalIntegrable (μ := volume) (-U₀) (U - t))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-U₀) U₀)
      (hg_cont.intervalIntegrable (μ := volume) U₀ (U - t))
    rw [← h1, ← h2, add_assoc]
  have hg_norm_tail : ∀ y : ℝ, U₀ / 2 ≤ |y| → ‖g y‖ ≤ 4 * (q ^ c) / (U₀ ^ (2 : ℕ)) := by
    intro y hy
    dsimp only [g]
    rw [norm_div, Complex.norm_exp, norm_pow]
    have hre : (((c : ℂ) + (y : ℂ) * Complex.I) * (Real.log q : ℂ)).re = c * Real.log q := by
      simp [Complex.mul_re]
    rw [hre, Real.rpow_def_of_pos hq, mul_comm (Real.log q) c]
    have hden_ge : U₀ / 2 ≤ ‖(c : ℂ) + (y : ℂ) * Complex.I‖ :=
      le_trans (by simpa using hy) (Complex.abs_im_le_norm _)
    have hsq_ge : (U₀ ^ (2 : ℕ)) / 4 ≤ ‖(c : ℂ) + (y : ℂ) * Complex.I‖ ^ (2 : ℕ) := by
      have hm := pow_le_pow_left₀ (by linarith) hden_ge 2
      linarith [show (U₀ / 2) ^ (2 : ℕ) = (U₀ ^ (2 : ℕ)) / 4 by ring]
    calc
      Real.exp (c * Real.log q) / (‖(c : ℂ) + (y : ℂ) * Complex.I‖ ^ (2 : ℕ))
        ≤ Real.exp (c * Real.log q) / ((U₀ ^ (2 : ℕ)) / 4) :=
          div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (by positivity) hsq_ge
      _ = 4 * Real.exp (c * Real.log q) / (U₀ ^ (2 : ℕ)) := by ring
  have ht_bds := abs_le.mp ht_abs
  have htail_lo : ‖∫ y : ℝ in (-U - t)..(-U₀), g y‖ ≤ (q ^ c) / U₀ := by
    have hp : ∀ y ∈ Set.uIoc (-U - t) (-U₀), ‖g y‖ ≤ 4 * (q ^ c) / (U₀ ^ (2 : ℕ)) := by
      intro y hy
      have hmem := Set.uIoc_subset_uIcc hy
      have hmax : y ≤ max (-U - t) (-U₀) := hmem.2
      have hm_le : max (-U - t) (-U₀) ≤ -(U₀ / 2) :=
        max_le (by linarith) (by linarith)
      have hy_neg : y ≤ -(U₀ / 2) := le_trans hmax hm_le
      exact hg_norm_tail y (by rw [abs_of_neg (by linarith)]; linarith)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hp
    have hlen : |-U₀ - (-U - t)| ≤ 4 * T := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    calc
      ‖∫ y : ℝ in (-U - t)..(-U₀), g y‖
        ≤ (4 * (q ^ c) / (U₀ ^ (2 : ℕ))) * (4 * T) :=
          le_trans hb (mul_le_mul_of_nonneg_left hlen (div_nonneg (by positivity) (by positivity)))
      _ = ((q ^ c) / U₀) * ((16 * T) / U₀) := by field_simp [show U₀ ≠ 0 by linarith]; ring
      _ ≤ ((q ^ c) / U₀) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr h16T_le)
          (div_nonneg (Real.rpow_nonneg (le_of_lt hq) c) (by linarith))
      _ = (q ^ c) / U₀ := mul_one _
  have htail_hi : ‖∫ y : ℝ in U₀..(U - t), g y‖ ≤ (q ^ c) / U₀ := by
    have hp : ∀ y ∈ Set.uIoc U₀ (U - t), ‖g y‖ ≤ 4 * (q ^ c) / (U₀ ^ (2 : ℕ)) := by
      intro y hy
      have hmem := Set.uIoc_subset_uIcc hy
      have hmin : min U₀ (U - t) ≤ y := hmem.1
      have hm_ge : U₀ / 2 ≤ min U₀ (U - t) :=
        le_min (by linarith) (by linarith)
      have hy_pos : U₀ / 2 ≤ y := le_trans hm_ge hmin
      exact hg_norm_tail y (by rw [abs_of_pos (by linarith)]; linarith)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hp
    have hlen : |(U - t) - U₀| ≤ 4 * T := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    calc
      ‖∫ y : ℝ in U₀..(U - t), g y‖
        ≤ (4 * (q ^ c) / (U₀ ^ (2 : ℕ))) * (4 * T) :=
          le_trans hb (mul_le_mul_of_nonneg_left hlen (div_nonneg (by positivity) (by positivity)))
      _ = ((q ^ c) / U₀) * ((16 * T) / U₀) := by field_simp [show U₀ ≠ 0 by linarith]; ring
      _ ≤ ((q ^ c) / U₀) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr h16T_le)
          (div_nonneg (Real.rpow_nonneg (le_of_lt hq) c) (by linarith))
      _ = (q ^ c) / U₀ := mul_one _
  have hmid := fejer_perron_single_le hq hc_ge1 hU₀_ge10 hcU
  change ‖((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      (Complex.I * ∫ y : ℝ in (-U₀)..U₀, g y) -
    ((if 1 ≤ q then Real.log q else 0 : ℝ) : ℂ)‖ ≤ (q ^ c) / U₀ at hmid
  let C_2pi : ℂ := ((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) * Complex.I
  have hC_le1 : ‖C_2pi‖ ≤ 1 := by
    dsimp only [C_2pi]
    rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, mul_one]
    exact div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity)
  have hdecomp : ((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      (Complex.I * ∫ y : ℝ in (-U - t)..(U - t), g y) -
      ((if 1 ≤ q then Real.log q else 0 : ℝ) : ℂ) =
      (((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        (Complex.I * ∫ y : ℝ in (-U₀)..U₀, g y) -
        ((if 1 ≤ q then Real.log q else 0 : ℝ) : ℂ)) +
      C_2pi * ((∫ y : ℝ in (-U - t)..(-U₀), g y) + (∫ y : ℝ in U₀..(U - t), g y)) := by
    rw [hsplit]; dsimp only [C_2pi]; ring
  rw [hdecomp]
  have ht1 := norm_add_le
    (((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) * (Complex.I * ∫ y : ℝ in (-U₀)..U₀, g y) -
      ((if 1 ≤ q then Real.log q else 0 : ℝ) : ℂ))
    (C_2pi * ((∫ y : ℝ in (-U - t)..(-U₀), g y) + (∫ y : ℝ in U₀..(U - t), g y)))
  have ht2 : ‖C_2pi * ((∫ y : ℝ in (-U - t)..(-U₀), g y) + (∫ y : ℝ in U₀..(U - t), g y))‖ ≤
      2 * ((q ^ c) / U₀) := by
    rw [norm_mul]
    have hsum := le_trans (norm_add_le _ _) (add_le_add htail_lo htail_hi)
    calc
      ‖C_2pi‖ * ‖(∫ y : ℝ in (-U - t)..(-U₀), g y) + (∫ y : ℝ in U₀..(U - t), g y)‖
        ≤ 1 * ((q ^ c) / U₀ + (q ^ c) / U₀) := mul_le_mul hC_le1 hsum (norm_nonneg _) zero_le_one
      _ = 2 * ((q ^ c) / U₀) := by ring
  have hc_def : c = 5 - σ := rfl
  have hU₀_def : U₀ = T ^ (12 : ℕ) := rfl
  rw [hc_def, hU₀_def] at ht2 hmid
  have h3 : q ^ (5 - σ) / T ^ (12 : ℕ) + 2 * (q ^ (5 - σ) / T ^ (12 : ℕ)) =
      3 * (q ^ (5 - σ)) / (T ^ (12 : ℕ)) := by ring
  linarith

/-- Right-edge Fejér–Perron Dirichlet polynomial extraction on `z(v) = 5 + i v` (`v ∈ [-U, U]`):
Replaces `-logDeriv riemannZeta (5 + i v)` by `∑' n, Λ(n) n^{-(5 + i v)}` via uniform partial sums
and applies `fejer_perron_asym_le` termwise, yielding `∑_{2 ≤ n ≤ ⌊x⌋₊} (Λ(n) / n^s) log(x / n)`
with total error `≤ 1` for all `2 ≤ x ≤ T^2` and `U ∈ [T^{12}, T^{12} + 1]`. -/
theorem right_edge_fejer_dirichlet_le {x σ t T U : ℝ}
    (hT : 2000 ≤ T) (hx2 : 2 ≤ x) (hxT2 : x ≤ T ^ (2 : ℕ))
    (hσ_gt : 1 / 2 < σ) (hσ_le : σ ≤ 4) (ht_abs : |t| ≤ 3 * T)
    (hU_lo : T ^ (12 : ℕ) ≤ U) (hU_hi : U ≤ T ^ (12 : ℕ) + 1) :
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    ‖((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        (Complex.I * ∫ v : ℝ in (-U)..U,
          (-logDeriv riemannZeta ((5 : ℂ) + (v : ℂ) * Complex.I)) *
            (Complex.exp ((((5 : ℂ) + (v : ℂ) * Complex.I) - s) * (Real.log x : ℂ)) /
              (((5 : ℂ) + (v : ℂ) * Complex.I) - s) ^ (2 : ℕ))) -
      ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s)) *
          ((Real.log (x / (n : ℝ)) : ℝ) : ℂ)‖ ≤ 1 := by
  intro s
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  have hU_pos : 0 < U := lt_of_lt_of_le (by positivity) hU_lo
  have h15_sum : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ (5 : ℝ))) := by
    have hL := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (5 : ℂ)) (by simp)
    refine hL.norm.congr fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [LSeries.term]
    · simp only [LSeries.term, hn0, ↓reduceIte]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
      simp
  have h15_tsum_le : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ (5 : ℝ))) ≤ 12 := by
    have hL_eq := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (5 : ℂ)) (by simp)
    have hcast : ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ (5 : ℝ)) : ℝ) : ℂ) =
        LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (5 : ℂ) := by
      unfold LSeries; rw [Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0; simp [LSeries.term]
      · simp only [LSeries.term, hn0, ↓reduceIte, Complex.ofReal_div]
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]; simp
    have hnn : 0 ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ (5 : ℝ)) :=
      tsum_nonneg fun _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    have hn := congrArg norm hcast
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at hn
    have hld : LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (5 : ℂ) =
        -logDeriv riemannZeta (5 : ℂ) := by rw [logDeriv_apply, hL_eq]; ring
    rw [hn, hld, norm_neg]
    exact norm_logDeriv_riemannZeta_le_of_two_le_re (by norm_num)
  let K_w : ℝ → ℂ := fun v =>
    Complex.exp ((((5 : ℂ) + (v : ℂ) * Complex.I) - s) * (Real.log x : ℂ)) /
      (((5 : ℂ) + (v : ℂ) * Complex.I) - s) ^ (2 : ℕ)
  let term : ℕ → ℝ → ℂ := fun n v =>
    LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((5 : ℂ) + (v : ℂ) * Complex.I) n * K_w v
  have hKw_le : ∀ v : ℝ, ‖K_w v‖ ≤ x ^ (5 - σ) := by
    intro v
    dsimp only [K_w]
    rw [norm_div, Complex.norm_exp, norm_pow]
    have hre : ((((5 : ℂ) + (v : ℂ) * Complex.I) - s) * (Real.log x : ℂ)).re = (5 - σ) * Real.log x := by
      simp [s, Complex.mul_re]
    rw [hre, Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) (5 - σ)]
    have hden1 : (1 : ℝ) ≤ ‖((5 : ℂ) + (v : ℂ) * Complex.I) - s‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      have hre5 : (((5 : ℂ) + (v : ℂ) * Complex.I) - s).re = 5 - σ := by
        simp [s]
      rw [hre5, abs_of_pos (by linarith)]; linarith
    exact div_le_self (le_of_lt (Real.exp_pos _)) (one_le_pow₀ hden1)
  have hterm_maj : ∀ (n : ℕ) (v : ℝ),
      ‖term n v‖ ≤ ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ (5 : ℝ))) * (x ^ (5 - σ)) := by
    intro n v
    dsimp only [term]
    rw [norm_mul]
    have hl_eq : ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((5 : ℂ) + (v : ℂ) * Complex.I) n‖ =
        (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ (5 : ℝ)) := by
      by_cases hn0 : n = 0
      · subst hn0; simp [LSeries.term]
      · simp only [LSeries.term, hn0, ↓reduceIte]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
        simp
    rw [hl_eq]
    exact mul_le_mul_of_nonneg_left (hKw_le v) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
  have hpt_tsum : ∀ v : ℝ,
      (-logDeriv riemannZeta ((5 : ℂ) + (v : ℂ) * Complex.I)) * K_w v = ∑' n : ℕ, term n v := by
    intro v
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (s := (5 : ℂ) + (v : ℂ) * Complex.I) (by simp)
    have hld : -logDeriv riemannZeta ((5 : ℂ) + (v : ℂ) * Complex.I) =
        LSeries (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((5 : ℂ) + (v : ℂ) * Complex.I) := by
      rw [logDeriv_apply, hL]; ring
    rw [hld]; unfold LSeries; rw [← tsum_mul_right]
  have hterm_rewrite : ∀ n : ℕ, 1 ≤ n → ∀ v : ℝ,
      term n v = (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s)) *
        (Complex.exp ((((5 : ℂ) + (v : ℂ) * Complex.I) - s) * (Real.log (x / (n : ℝ)) : ℂ)) /
          (((5 : ℂ) + (v : ℂ) * Complex.I) - s) ^ (2 : ℕ)) := by
    intro n hn1 v
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    dsimp only [term, K_w]
    simp only [LSeries.term, hn0, ↓reduceIte]
    set z : ℂ := (5 : ℂ) + (v : ℂ) * Complex.I
    have hlog_div : (Real.log (x / (n : ℝ)) : ℂ) = (Real.log x : ℂ) - (Real.log (n : ℝ) : ℂ) := by
      rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt hn_pos), Complex.ofReal_sub]
    have hn_cpow : ∀ w : ℂ, (n : ℂ) ^ w = Complex.exp (w * (Real.log (n : ℝ) : ℂ)) := by
      intro w
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0), ← Complex.ofReal_natCast,
        ← Complex.ofReal_log (le_of_lt hn_pos), mul_comm]
    rw [hn_cpow z, hn_cpow s, hlog_div]
    have hexp_eq : Complex.exp ((z - s) * (Real.log x : ℂ)) / Complex.exp (z * (Real.log (n : ℝ) : ℂ)) =
        Complex.exp ((z - s) * ((Real.log x : ℂ) - (Real.log (n : ℝ) : ℂ))) /
          Complex.exp (s * (Real.log (n : ℝ) : ℂ)) := by
      rw [div_eq_div_iff (Complex.exp_ne_zero _) (Complex.exp_ne_zero _),
        ← Complex.exp_add, ← Complex.exp_add]
      exact congrArg Complex.exp (by ring)
    have h1 : (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (Complex.exp ((z - s) * (Real.log x : ℂ)) / Complex.exp (z * (Real.log (n : ℝ) : ℂ)))) /
        ((z - s) ^ (2 : ℕ)) =
        (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (Complex.exp ((z - s) * ((Real.log x : ℂ) - (Real.log (n : ℝ) : ℂ))) /
            Complex.exp (s * (Real.log (n : ℝ) : ℂ)))) / ((z - s) ^ (2 : ℕ)) := by
      rw [hexp_eq]
    calc
      (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / Complex.exp (z * (Real.log (n : ℝ) : ℂ))) *
          (Complex.exp ((z - s) * (Real.log x : ℂ)) / ((z - s) ^ (2 : ℕ)))
        = (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (Complex.exp ((z - s) * (Real.log x : ℂ)) / Complex.exp (z * (Real.log (n : ℝ) : ℂ)))) /
            ((z - s) ^ (2 : ℕ)) := by ring
      _ = (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (Complex.exp ((z - s) * ((Real.log x : ℂ) - (Real.log (n : ℝ) : ℂ))) /
              Complex.exp (s * (Real.log (n : ℝ) : ℂ)))) / ((z - s) ^ (2 : ℕ)) := h1
      _ = (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / Complex.exp (s * (Real.log (n : ℝ) : ℂ))) *
            (Complex.exp ((z - s) * ((Real.log x : ℂ) - (Real.log (n : ℝ) : ℂ))) / ((z - s) ^ (2 : ℕ))) := by ring
  -- Pass `N → ∞` on `∫_{-U}^U ∑_{n < N} term n v dv` via uniform majorant!
  let maj : ℕ → ℝ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ (5 : ℝ))) * (x ^ (5 - σ))
  have hmaj_sum : Summable maj := h15_sum.mul_right (x ^ (5 - σ))
  have hc_term : ∀ n : ℕ, Continuous (term n) := by
    intro n
    by_cases hn1 : 1 ≤ n
    · rw [funext (hterm_rewrite n hn1)]
      have hc_z : Continuous (fun v : ℝ => ((5 : ℂ) + (v : ℂ) * Complex.I) - s) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
      have hne : ∀ v : ℝ, ((5 : ℂ) + (v : ℂ) * Complex.I) - s ≠ 0 := fun v h0 => by
        have : ((((5 : ℂ) + (v : ℂ) * Complex.I) - s)).re = 0 := by rw [h0]; simp
        simp [s] at this; linarith
      have hc_inv := continuous_one_div_sub_sq_sh hc_z (q := 0) (by simpa using hne)
      have hc_e : Continuous (fun v : ℝ =>
          Complex.exp ((((5 : ℂ) + (v : ℂ) * Complex.I) - s) * (Real.log (x / (n : ℝ)) : ℂ))) :=
        Complex.continuous_exp.comp (hc_z.mul continuous_const)
      have heq : (fun v : ℝ =>
          Complex.exp ((((5 : ℂ) + (v : ℂ) * Complex.I) - s) * (Real.log (x / (n : ℝ)) : ℂ)) /
            (((5 : ℂ) + (v : ℂ) * Complex.I) - s) ^ (2 : ℕ)) =
          (fun v : ℝ => Complex.exp ((((5 : ℂ) + (v : ℂ) * Complex.I) - s) * (Real.log (x / (n : ℝ)) : ℂ)) *
            ((1 : ℂ) / ((((5 : ℂ) + (v : ℂ) * Complex.I) - s) - 0) ^ (2 : ℕ))) := by
        ext v; rw [sub_zero, div_eq_mul_one_div]
      refine continuous_const.mul ?_
      rw [heq]; exact hc_e.mul hc_inv
    · have hn0 : n = 0 := by omega
      subst hn0
      have h0 : term 0 = fun _ => 0 := by ext v; simp [term, LSeries.term]
      rw [h0]; exact continuous_const
  have hc_full : ContinuousOn (fun v : ℝ => (-logDeriv riemannZeta ((5 : ℂ) + (v : ℂ) * Complex.I)) * K_w v)
      (Set.Icc (-U) U) := by
    let seg : ℝ → ℂ := fun v => (5 : ℂ) + (v : ℂ) * Complex.I
    intro v _
    have hs1 : seg v ≠ 1 := by intro h; have := congrArg Complex.re h; norm_num [seg] at this
    have hnz : riemannZeta (seg v) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (s := seg v) (by simp [seg])
    have han := analyticOn_riemannZeta (seg v) hs1
    have hc_seg : Continuous seg := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h1 := han.deriv.continuousAt.comp hc_seg.continuousAt (x := v)
    have h2 := (han.continuousAt.comp hc_seg.continuousAt (x := v)).inv₀ hnz
    have hc_ld : ContinuousAt (fun u : ℝ => -logDeriv riemannZeta (seg u)) v := by
      simpa only [logDeriv_apply, div_eq_mul_inv, Pi.mul_def, Pi.inv_def, Pi.neg_def, Function.comp_def]
        using (h1.mul h2).neg
    have hc_Kw : Continuous K_w := by
      have hc_z : Continuous (fun u : ℝ => seg u - s) := hc_seg.sub continuous_const
      have hne : ∀ u : ℝ, seg u - s ≠ 0 := fun u h0 => by
        have : (seg u - s).re = 0 := by rw [h0]; simp
        simp [seg, s] at this; linarith
      have hc_inv := continuous_one_div_sub_sq_sh hc_z (q := 0) (by simpa using hne)
      have heq : K_w = fun u : ℝ => Complex.exp ((seg u - s) * (Real.log x : ℂ)) *
          ((1 : ℂ) / ((seg u - s) - 0) ^ (2 : ℕ)) := by
        ext u; dsimp only [K_w, seg]; rw [sub_zero, div_eq_mul_one_div]
      rw [heq]; exact (Complex.continuous_exp.comp (hc_z.mul continuous_const)).mul hc_inv
    exact (hc_ld.mul hc_Kw.continuousAt).continuousWithinAt
  have htend_int : Filter.Tendsto
      (fun N : ℕ => ((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        (Complex.I * ∫ v : ℝ in (-U)..U, ∑ n ∈ Finset.range N, term n v))
      Filter.atTop
      (nhds (((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        (Complex.I * ∫ v : ℝ in (-U)..U, (-logDeriv riemannZeta ((5 : ℂ) + (v : ℂ) * Complex.I)) * K_w v))) := by
    refine Filter.Tendsto.const_mul _ (Filter.Tendsto.const_mul _ ?_)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht0 : Filter.Tendsto
        (fun N : ℕ => ((∑' n : ℕ, maj n) - ∑ n ∈ Finset.range N, maj n) * (2 * U))
        Filter.atTop (nhds 0) := by
      have hc : Filter.Tendsto (fun _ : ℕ => ∑' n : ℕ, maj n) Filter.atTop (nhds (∑' n : ℕ, maj n)) :=
        tendsto_const_nhds
      simpa using (hc.sub hmaj_sum.hasSum.tendsto_sum_nat).mul_const (2 * U)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) ht0
    have hc_p : Continuous (fun v : ℝ => ∑ n ∈ Finset.range N, term n v) :=
      continuous_sum_finset_sh (Finset.range N) fun n _ => hc_term n
    rw [← intervalIntegral.integral_sub (hc_p.intervalIntegrable (-U) U)
      (hc_full.intervalIntegrable_of_Icc (μ := volume) (by linarith))]
    have hp : ∀ v ∈ Set.uIoc (-U) U,
        ‖(∑ n ∈ Finset.range N, term n v) - (-logDeriv riemannZeta ((5 : ℂ) + (v : ℂ) * Complex.I)) * K_w v‖ ≤
          (∑' n : ℕ, maj n) - ∑ n ∈ Finset.range N, maj n := by
      intro v _
      rw [hpt_tsum v, norm_sub_rev]
      have hs_v : Summable (fun n : ℕ => ‖term n v‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_maj n v) hmaj_sum
      have hs_vc : Summable (fun n : ℕ => term n v) := hs_v.of_norm
      have hd1 := (hs_vc.sum_add_tsum_nat_add N).symm
      have hd2 := (hmaj_sum.sum_add_tsum_nat_add N).symm
      have hrw1 : (∑' n : ℕ, term n v) - ∑ n ∈ Finset.range N, term n v =
          ∑' k : ℕ, term (k + N) v := by linear_combination hd1
      have hrw2 : (∑' n : ℕ, maj n) - ∑ n ∈ Finset.range N, maj n =
          ∑' k : ℕ, maj (k + N) := by linarith [hd2]
      rw [hrw1, hrw2]
      have hs_shift : Summable (fun k : ℕ => ‖term (k + N) v‖) := (summable_nat_add_iff N).mpr hs_v
      exact le_trans (norm_tsum_le_tsum_norm hs_shift)
        (hs_shift.tsum_le_tsum (fun k => hterm_maj (k + N) v) ((summable_nat_add_iff N).mpr hmaj_sum))
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hp
    rwa [show U - (-U) = 2 * U by ring, abs_of_pos (by linarith)] at hb
  -- For all `N ≥ ⌊x⌋₊ + 1`, bound partial-sum integral minus target Dirichlet polynomial by `1`!
  let D_sum : ℂ := ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
    (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s)) * ((Real.log (x / (n : ℝ)) : ℝ) : ℂ)
  have hN_bound : ∀ N : ℕ, ⌊x⌋₊ + 1 ≤ N →
      ‖((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
          (Complex.I * ∫ v : ℝ in (-U)..U, ∑ n ∈ Finset.range N, term n v) - D_sum‖ ≤ 1 := by
    intro N hN
    rw [integral_sum_finset_sh (Finset.range N) (fun n _ => hc_term n), Finset.mul_sum, Finset.mul_sum]
    have hD_range : D_sum = ∑ n ∈ Finset.range N,
        (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s)) *
          ((if 1 ≤ n ∧ (n : ℝ) ≤ x then Real.log (x / (n : ℝ)) else 0 : ℝ) : ℂ) := by
      dsimp only [D_sum]
      have hsub : Finset.Icc 2 ⌊x⌋₊ ⊆ Finset.range N := fun n hn =>
        Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hn).2 hN)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => ?_
        obtain ⟨hn2, hn_fl⟩ := Finset.mem_Icc.mp hn
        have hn1 : 1 ≤ n := by omega
        have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff (le_of_lt hx_pos)).mp hn_fl
        simp [hn1, hnx]
      · intro n hn_r hn_not
        by_cases hn2 : 2 ≤ n
        · have hgt : ¬(n : ℝ) ≤ x := fun hle =>
            hn_not (Finset.mem_Icc.mpr ⟨hn2, (Nat.le_floor_iff (le_of_lt hx_pos)).mpr hle⟩)
          simp [hgt]
        · interval_cases n <;> simp
    rw [hD_range, ← Finset.sum_sub_distrib]
    have hsingle_err : ∀ n ∈ Finset.range N,
        ‖((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) * (Complex.I * ∫ v : ℝ in (-U)..U, term n v) -
          (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s)) *
            ((if 1 ≤ n ∧ (n : ℝ) ≤ x then Real.log (x / (n : ℝ)) else 0 : ℝ) : ℂ)‖ ≤
          (3 * (x ^ (5 - σ)) / (T ^ (12 : ℕ))) *
            ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ (5 : ℝ))) := by
      intro n _
      by_cases hn1 : 1 ≤ n
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hq_pos : 0 < x / (n : ℝ) := div_pos hx_pos hn_pos
        have hint_rw : (∫ v : ℝ in (-U)..U, term n v) =
            (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s)) *
              ∫ v : ℝ in (-U)..U,
                Complex.exp ((((5 : ℂ) + (v : ℂ) * Complex.I) - s) * (Real.log (x / (n : ℝ)) : ℂ)) /
                  (((5 : ℂ) + (v : ℂ) * Complex.I) - s) ^ (2 : ℕ) := by
          simp_rw [hterm_rewrite n hn1, intervalIntegral.integral_const_mul]
        have hif_eq : (if 1 ≤ n ∧ (n : ℝ) ≤ x then Real.log (x / (n : ℝ)) else 0) =
            (if 1 ≤ x / (n : ℝ) then Real.log (x / (n : ℝ)) else 0) := by
          have hiff : (1 ≤ n ∧ (n : ℝ) ≤ x) ↔ 1 ≤ x / (n : ℝ) :=
            ⟨fun ⟨_, h⟩ => (one_le_div hn_pos).mpr h, fun h => ⟨hn1, (one_le_div hn_pos).mp h⟩⟩
          by_cases hc : 1 ≤ x / (n : ℝ)
          · simp [hc, hiff.mpr hc]
          · have hnc : ¬(1 ≤ n ∧ (n : ℝ) ≤ x) := fun h => hc (hiff.mp h)
            simp [hc, hnc]
        rw [hint_rw, hif_eq]
        have hpull : ((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
            (Complex.I * ((((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s)) *
              ∫ v : ℝ in (-U)..U,
                Complex.exp ((((5 : ℂ) + (v : ℂ) * Complex.I) - s) * (Real.log (x / (n : ℝ)) : ℂ)) /
                  (((5 : ℂ) + (v : ℂ) * Complex.I) - s) ^ (2 : ℕ))) -
            (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s)) *
              ((if 1 ≤ x / (n : ℝ) then Real.log (x / (n : ℝ)) else 0 : ℝ) : ℂ) =
            (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s)) *
              (((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
                (Complex.I * ∫ v : ℝ in (-U)..U,
                  Complex.exp ((((5 : ℂ) + (v : ℂ) * Complex.I) - s) * (Real.log (x / (n : ℝ)) : ℂ)) /
                    (((5 : ℂ) + (v : ℂ) * Complex.I) - s) ^ (2 : ℕ)) -
                ((if 1 ≤ x / (n : ℝ) then Real.log (x / (n : ℝ)) else 0 : ℝ) : ℂ)) := by ring
        rw [hpull, norm_mul]
        have hfp := fejer_perron_asym_le hq_pos hσ_gt hσ_le hT ht_abs hU_lo hU_hi
        have hcoef_norm : ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s))‖ =
            (ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ) := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Complex.norm_natCast_cpow_of_pos (by omega)]
          simp [s]
        rw [hcoef_norm]
        have hrpow_combine : ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
            (3 * ((x / (n : ℝ)) ^ (5 - σ)) / (T ^ (12 : ℕ))) =
            (3 * (x ^ (5 - σ)) / (T ^ (12 : ℕ))) *
              ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ (5 : ℝ))) := by
          rw [Real.div_rpow (le_of_lt hx_pos) (le_of_lt hn_pos)]
          have h5 : (n : ℝ) ^ σ * (n : ℝ) ^ (5 - σ) = (n : ℝ) ^ (5 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; exact congrArg ((n : ℝ) ^ ·) (by ring)
          rw [← h5]; ring
        exact le_trans (mul_le_mul_of_nonneg_left hfp (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)))
          (le_of_eq hrpow_combine)
      · have hn0 : n = 0 := by omega
        subst hn0
        have h0 : term 0 = fun _ => 0 := by ext v; simp [term, LSeries.term]
        simp [h0]
    have hsum_le_tsum : ∑ n ∈ Finset.range N,
        ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ (5 : ℝ))) ≤ 12 :=
      le_trans (h15_sum.sum_le_tsum (Finset.range N) fun _ _ =>
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) h15_tsum_le
    have hx_pow_le : x ^ (5 - σ) ≤ T ^ (10 : ℕ) := by
      have h1 : x ^ (5 - σ) ≤ x ^ (5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      conv_rhs at h1 => rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h2 : x ^ (5 : ℕ) ≤ (T ^ (2 : ℕ)) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt hx_pos) hxT2 5
      linarith [show (T ^ (2 : ℕ)) ^ (5 : ℕ) = T ^ (10 : ℕ) by ring]
    calc
      ‖∑ n ∈ Finset.range N,
          (((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) * (Complex.I * ∫ v : ℝ in (-U)..U, term n v) -
            (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s)) *
              ((if 1 ≤ n ∧ (n : ℝ) ≤ x then Real.log (x / (n : ℝ)) else 0 : ℝ) : ℂ))‖
        ≤ ∑ n ∈ Finset.range N,
            (3 * (x ^ (5 - σ)) / (T ^ (12 : ℕ))) *
              ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ (5 : ℝ))) :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum hsingle_err)
      _ ≤ (3 * (x ^ (5 - σ)) / (T ^ (12 : ℕ))) * 12 := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum_le_tsum (by positivity)
      _ ≤ (3 * (T ^ (10 : ℕ)) / (T ^ (12 : ℕ))) * 12 := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (by norm_num)
          linarith
      _ ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one (by positivity)]
          have h36 : (36 : ℝ) ≤ T ^ (2 : ℕ) := by nlinarith
          calc
            3 * T ^ (10 : ℕ) * 12 = (T ^ (10 : ℕ)) * 36 := by ring
            _ ≤ (T ^ (10 : ℕ)) * (T ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left h36 (by positivity)
            _ = T ^ (12 : ℕ) := by ring
  have htend_diff : Filter.Tendsto
      (fun N : ℕ => ‖((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        (Complex.I * ∫ v : ℝ in (-U)..U, ∑ n ∈ Finset.range N, term n v) - D_sum‖)
      Filter.atTop
      (nhds ‖((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        (Complex.I * ∫ v : ℝ in (-U)..U, (-logDeriv riemannZeta ((5 : ℂ) + (v : ℂ) * Complex.I)) * K_w v) - D_sum‖) :=
    (htend_int.sub tendsto_const_nhds).norm
  exact le_of_tendsto htend_diff (Filter.eventually_atTop.mpr ⟨⌊x⌋₊ + 1, hN_bound⟩)

/-- Real-part identity for the extracted Dirichlet polynomial at `s = σ + i t`. -/
lemma re_dirichlet_log_sum_eq (x σ t : ℝ) :
    (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
      (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
        ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I))) *
        ((Real.log (x / (n : ℝ)) : ℝ) : ℂ)).re =
      ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
          Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ)) := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcpow : ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹ =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (le_of_lt hn_pos)]
    have hexp : (Real.log (n : ℝ) : ℂ) * -((σ : ℂ) + (t : ℂ) * Complex.I) =
        (((-σ * Real.log (n : ℝ)) : ℝ) : ℂ) + (((-(t * Real.log (n : ℝ))) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_add, ← Complex.ofReal_exp]
    congr 1; congr 1
    rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  rw [div_eq_mul_inv, hcpow]
  have hmul : (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I))) *
      ((Real.log (x / (n : ℝ)) : ℝ) : ℂ) =
      ((((ArithmeticFunction.vonMangoldt n : ℝ) * ((n : ℝ) ^ (-σ)) * Real.log (x / (n : ℝ)) : ℝ) : ℂ)) *
        Complex.exp (((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.rpow_neg (le_of_lt hn_pos)]
  ring

/-! ## Part 5a: Trivial Zero Simplicity (`order ≤ 1`) & Half-Integer Reflection Bounds -/

/-- Every trivial zero `-2(n + 1)` (`n : ℕ`) of `riemannZeta` is simple (`deriv riemannZeta ≠ 0`). -/
theorem deriv_riemannZeta_trivial_zero_ne_zero (n : ℕ) :
    deriv riemannZeta (-2 * ((n : ℂ) + 1)) ≠ 0 := by
  let s_n : ℂ := ((2 * n + 3 : ℕ) : ℂ)
  have h1m : 1 - s_n = -2 * ((n : ℂ) + 1) := by dsimp only [s_n]; push_cast; ring
  have hs_n_re : 2 ≤ s_n.re := by dsimp only [s_n]; simp; linarith [Nat.cast_nonneg (α := ℝ) n]
  let A : ℂ → ℂ := fun z => 2 * ((2 * (Real.pi : ℂ)) ^ (-z)) * Complex.Gamma z * riemannZeta z
  let B : ℂ → ℂ := fun z => Complex.cos ((Real.pi : ℂ) * z / 2)
  have hopen : IsOpen {z : ℂ | (2 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hs_mem : s_n ∈ {z : ℂ | (2 : ℝ) < z.re} := by
    change (2 : ℝ) < s_n.re; dsimp only [s_n]; simp; linarith [Nat.cast_nonneg (α := ℝ) n]
  have heq_ev : (fun z : ℂ => riemannZeta (1 - z)) =ᶠ[nhds s_n] (fun z : ℂ => A z * B z) := by
    filter_upwards [hopen.mem_nhds hs_mem] with z (hz : 2 < z.re)
    have hnot_neg : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m hm => by
      have : z.re = -(m : ℝ) := by rw [hm]; simp
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hne1 : z ≠ 1 := fun h1 => by rw [h1] at hz; norm_num at hz
    rw [riemannZeta_one_sub hnot_neg hne1]
    exact mul_right_comm _ _ _
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hd_A : DifferentiableAt ℂ A s_n := by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s_n := by
      have harg : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [harg]
      exact differentiableAt_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt h2pi_pos)))
    have h2 : DifferentiableAt ℂ Complex.Gamma s_n :=
      Complex.differentiableAt_Gamma s_n fun m hm => by
        have : s_n.re = -(m : ℝ) := by rw [hm]; simp
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have h3 : DifferentiableAt ℂ riemannZeta s_n :=
      differentiableAt_riemannZeta fun h1 => by rw [h1] at hs_n_re; norm_num at hs_n_re
    exact ((differentiableAt_const (2 : ℂ)).mul h1 |>.mul h2).mul h3
  have hd_B : HasDerivAt B (-(Real.pi : ℂ) / 2 * Complex.sin ((Real.pi : ℂ) * s_n / 2)) s_n := by
    have hlin : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z / 2) ((Real.pi : ℂ) / 2) s_n :=
      (((hasDerivAt_id s_n).const_mul (Real.pi : ℂ)).div_const 2).congr_deriv (by rw [mul_one])
    have halg_b : ∀ a b : ℂ, -a * (b / 2) = -b / 2 * a := fun _ _ => by ring
    exact hlin.ccos.congr_deriv (halg_b _ _)
  have hB0 : B s_n = 0 := by
    dsimp only [B, s_n]
    have harg : (Real.pi : ℂ) * ((2 * n + 3 : ℕ) : ℂ) / 2 =
        ((((2 * n + 3 : ℕ) : ℝ) * Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_cos, Complex.ofReal_eq_zero]
    have hsplit : ((2 * n + 3 : ℕ) : ℝ) * Real.pi / 2 =
        (Real.pi / 2 + Real.pi) + (n : ℝ) * Real.pi := by push_cast; ring
    rw [hsplit, Real.cos_add_nat_mul_pi, Real.cos_add_pi, Real.cos_pi_div_two]
    simp
  have hsin_nz : Complex.sin ((Real.pi : ℂ) * s_n / 2) ≠ 0 := by
    intro h0
    have hpyth := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * s_n / 2)
    change (Complex.sin ((Real.pi : ℂ) * s_n / 2)) ^ 2 + (B s_n) ^ 2 = 1 at hpyth
    rw [h0, hB0] at hpyth; norm_num at hpyth
  have hA_nz : A s_n ≠ 0 := by
    dsimp only [A]
    have hc1 : (2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-s_n)) ≠ 0 := by
      refine mul_ne_zero two_ne_zero ?_
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _
    have hc2 : Complex.Gamma s_n ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hc3 : riemannZeta s_n ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by linarith)
    exact mul_ne_zero (mul_ne_zero hc1 hc2) hc3
  have hd_prod : HasDerivAt (fun z : ℂ => A z * B z)
      (A s_n * (-(Real.pi : ℂ) / 2 * Complex.sin ((Real.pi : ℂ) * s_n / 2))) s_n := by
    refine (hd_A.hasDerivAt.mul hd_B).congr_deriv ?_
    rw [hB0, mul_zero, zero_add]
  have hd_lhs : HasDerivAt (fun z : ℂ => riemannZeta (1 - z))
      (-deriv riemannZeta (-2 * ((n : ℂ) + 1))) s_n := by
    have h1 : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1 : ℂ) s_n := by
      simpa using (hasDerivAt_id s_n).const_sub (1 : ℂ)
    have hne1 : -2 * ((n : ℂ) + 1) ≠ 1 := by
      intro heq; have := congrArg Complex.re heq; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hc := (differentiableAt_riemannZeta hne1).hasDerivAt.comp_of_eq s_n h1 h1m.symm
    exact hc.congr_deriv (mul_neg_one _)
  have hd_both : HasDerivAt (fun z : ℂ => A z * B z)
      (-deriv riemannZeta (-2 * ((n : ℂ) + 1))) s_n := hd_lhs.congr_of_eventuallyEq heq_ev.symm
  have hval := hd_both.unique hd_prod
  intro h0
  rw [h0, neg_zero] at hval
  exact mul_ne_zero hA_nz
    (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) two_ne_zero) hsin_nz)
    hval.symm

/-- Every trivial zero `-2(n + 1)` has `analyticOrderNatAt riemannZeta₁ (-2(n + 1)) ≤ 1`. -/
theorem trivial_zero_order_le_one (n : ℕ) :
    analyticOrderNatAt riemannZeta₁ (-2 * ((n : ℂ) + 1)) ≤ 1 := by
  let z₀ : ℂ := -2 * ((n : ℂ) + 1)
  have hz₀_ne1 : z₀ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [z₀] at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz₀_zeta0 : riemannZeta z₀ = 0 := riemannZeta_neg_two_mul_nat_add_one n
  have hz1_deriv_nz : deriv riemannZeta₁ z₀ ≠ 0 := by
    have hopen : IsOpen {z : ℂ | z ≠ (1 : ℂ)} := isOpen_ne
    have heq : riemannZeta₁ =ᶠ[nhds z₀] (fun z : ℂ => (z - 1) * riemannZeta z) := by
      filter_upwards [hopen.mem_nhds hz₀_ne1] with z hz
      have h := riemannZeta_eq_inv_sub_mul hz
      have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      calc riemannZeta₁ z = (z - 1) * ((z - 1)⁻¹ * riemannZeta₁ z) := by field_simp [hsub]
        _ = (z - 1) * riemannZeta z := by rw [← h]
    have hd_rhs : HasDerivAt (fun z : ℂ => (z - 1) * riemannZeta z)
        ((z₀ - 1) * deriv riemannZeta z₀) z₀ := by
      refine (((hasDerivAt_id z₀).sub_const (1 : ℂ)).mul
        (differentiableAt_riemannZeta hz₀_ne1).hasDerivAt).congr_deriv ?_
      rw [hz₀_zeta0]; dsimp only [id]; ring
    have hd_z1 := hd_rhs.congr_of_eventuallyEq heq
    rw [hd_z1.deriv]
    exact mul_ne_zero (sub_ne_zero.mpr hz₀_ne1) (deriv_riemannZeta_trivial_zero_ne_zero n)
  have han : AnalyticAt ℂ riemannZeta₁ z₀ :=
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ) z₀ trivial
  have hne_top : analyticOrderAt riemannZeta₁ z₀ ≠ ⊤ := by
    intro htop
    have hzero := (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ trivial (analyticOrderAt_eq_top.mp htop)
    have h1 := hzero (Set.mem_univ (1 : ℂ))
    simp at h1
  obtain ⟨g, hg_an, _, hg_eq⟩ := (han.analyticOrderAt_ne_top).mp hne_top
  set m : ℕ := analyticOrderNatAt riemannZeta₁ z₀
  by_contra hgt1
  have hm2 : 2 ≤ m := by omega
  obtain ⟨k, hm_eq⟩ := Nat.exists_eq_add_of_le hm2
  have heq2 : riemannZeta₁ =ᶠ[nhds z₀]
      (fun z : ℂ => ((z - z₀) * (z - z₀)) * ((z - z₀) ^ k * g z)) := by
    refine hg_eq.mono fun z hz => ?_
    change riemannZeta₁ z = (z - z₀) ^ m • g z at hz
    rw [hz, smul_eq_mul, hm_eq, pow_add]; ring
  have hd_zero : HasDerivAt (fun z : ℂ => ((z - z₀) * (z - z₀)) * ((z - z₀) ^ k * g z)) 0 z₀ := by
    have hsub_d : HasDerivAt (fun z : ℂ => z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
    have hd1 : HasDerivAt (fun z : ℂ => (z - z₀) * (z - z₀)) 0 z₀ :=
      (hsub_d.mul hsub_d).congr_deriv (by simp)
    have hd2 : DifferentiableAt ℂ (fun z : ℂ => (z - z₀) ^ k * g z) z₀ :=
      (((differentiableAt_id (x := z₀)).sub_const z₀).pow k).mul hg_an.differentiableAt
    exact (hd1.mul hd2.hasDerivAt).congr_deriv (by simp)
  exact hz1_deriv_nz (hd_zero.congr_of_eventuallyEq heq2).deriv

/-- Uniform upper bound `‖Complex.tan w‖ ≤ 2` and `‖Complex.cot w‖ ≤ 2` whenever `2 ≤ |w.im|`. -/
lemma norm_tan_cot_of_two_le_abs_im {w : ℂ} (hw : 2 ≤ |w.im|) :
    ‖Complex.tan w‖ ≤ 2 ∧ ‖Complex.cot w‖ ≤ 2 := by
  have hpos_case : ∀ z : ℂ, 2 ≤ z.im → ‖Complex.tan z‖ ≤ 2 ∧ ‖Complex.cot z‖ ≤ 2 := by
    intro z hz
    let u : ℂ := Complex.exp (z * Complex.I)
    have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
    have hu_norm : ‖u‖ ≤ 1 / 2 := by
      dsimp only [u]; rw [Complex.norm_exp]
      have hre : (z * Complex.I).re = -z.im := by simp
      rw [hre]
      have he1 : 2 < Real.exp 1 := Real.exp_one_gt_two
      have hem1 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ zero_lt_two he1
      exact le_trans (Real.exp_le_exp.mpr (by linarith : -z.im ≤ -1)) (le_of_lt hem1)
    have hu2_le : ‖u ^ (2 : ℕ)‖ ≤ 1 / 4 := by
      rw [norm_pow]; nlinarith [norm_nonneg u]
    have hinv : u * Complex.exp (-(z * Complex.I)) = 1 := by
      dsimp only [u]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have halg1 : ∀ a b : ℂ, 2 * a * ((a + b) / 2) = a ^ (2 : ℕ) + a * b := fun _ _ => by ring
    have halg2 : ∀ a b : ℂ, 2 * a * ((b - a) * Complex.I / 2) = (a * b - a ^ (2 : ℕ)) * Complex.I :=
      fun _ _ => by ring
    have hcos_eq : 2 * u * Complex.cos z = u ^ (2 : ℕ) + 1 := by
      rw [Complex.cos, neg_mul]
      change 2 * u * ((u + Complex.exp (-(z * Complex.I))) / 2) = u ^ (2 : ℕ) + 1
      rw [halg1, hinv]
    have hsin_eq : 2 * u * Complex.sin z = (1 - u ^ (2 : ℕ)) * Complex.I := by
      rw [Complex.sin, neg_mul]
      change 2 * u * ((Complex.exp (-(z * Complex.I)) - u) * Complex.I / 2) = (1 - u ^ (2 : ℕ)) * Complex.I
      rw [halg2, hinv]
    have h2u_ne : 2 * u ≠ 0 := mul_ne_zero two_ne_zero hu_ne
    have hnc_lo : (3 / 4 : ℝ) ≤ ‖2 * u * Complex.cos z‖ := by
      rw [hcos_eq]
      have h1 : (u ^ (2 : ℕ) + 1) + -(u ^ (2 : ℕ)) = 1 := by ring
      have h2 := norm_add_le (u ^ (2 : ℕ) + 1) (-(u ^ (2 : ℕ)))
      rw [h1, norm_one, norm_neg] at h2
      linarith
    have hnc_hi : ‖2 * u * Complex.cos z‖ ≤ 5 / 4 := by
      rw [hcos_eq]
      have h := norm_add_le (u ^ (2 : ℕ)) (1 : ℂ)
      rw [norm_one] at h; linarith
    have hns_lo : (3 / 4 : ℝ) ≤ ‖2 * u * Complex.sin z‖ := by
      rw [hsin_eq, norm_mul, Complex.norm_I, mul_one]
      have h := norm_sub_le (1 : ℂ) (u ^ (2 : ℕ))
      have h2 := norm_add_le (1 - u ^ (2 : ℕ)) (u ^ (2 : ℕ))
      simp only [sub_add_cancel, norm_one] at h2
      linarith
    have hns_hi : ‖2 * u * Complex.sin z‖ ≤ 5 / 4 := by
      rw [hsin_eq, norm_mul, Complex.norm_I, mul_one]
      have h := norm_sub_le (1 : ℂ) (u ^ (2 : ℕ))
      rw [norm_one] at h; linarith
    have htan : Complex.tan z = (2 * u * Complex.sin z) / (2 * u * Complex.cos z) := by
      rw [Complex.tan, mul_div_mul_left _ _ h2u_ne]
    have hcot : Complex.cot z = (2 * u * Complex.cos z) / (2 * u * Complex.sin z) := by
      rw [Complex.cot, mul_div_mul_left _ _ h2u_ne]
    constructor
    · rw [htan, norm_div]
      exact (div_le_div₀ (by norm_num) hns_hi (by norm_num) hnc_lo).trans (by norm_num)
    · rw [hcot, norm_div]
      exact (div_le_div₀ (by norm_num) hnc_hi (by norm_num) hns_lo).trans (by norm_num)
  by_cases him_nn : 0 ≤ w.im
  · rw [abs_of_nonneg him_nn] at hw
    exact hpos_case w hw
  · have him_neg : w.im < 0 := lt_of_not_ge him_nn
    rw [abs_of_neg him_neg] at hw
    obtain ⟨h1, h2⟩ := hpos_case (-w) (by simp; linarith)
    have ht_neg : Complex.tan (-w) = -Complex.tan w := by
      simp [Complex.tan, Complex.sin_neg, Complex.cos_neg, neg_div]
    have hc_neg : Complex.cot (-w) = -Complex.cot w := by
      simp [Complex.cot, Complex.sin_neg, Complex.cos_neg, div_neg]
    rw [ht_neg, norm_neg] at h1
    rw [hc_neg, norm_neg] at h2
    exact ⟨h1, h2⟩

/-- Exact unit-norm identity `‖Complex.tan (π * (-(2K + 1/2) + i y) / 2)‖ = 1` and
`‖Complex.cot (π * (-(2K + 1/2) + i y))‖ ≤ 1` for **every** `K : ℕ` and **every** `y : ℝ`. -/
lemma norm_tan_cot_half_int_le (K : ℕ) (y : ℝ) :
    let z : ℂ := ((-((2 * (K : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I)
    ‖Complex.tan ((Real.pi : ℂ) * z / 2)‖ ≤ 2 ∧
    ‖Complex.cot ((Real.pi : ℂ) * z)‖ ≤ 1 := by
  intro z
  have htan_sub_pi : ∀ (m : ℕ) (η : ℂ), Complex.tan (η - (m : ℂ) * (Real.pi : ℂ)) = Complex.tan η := by
    intro m η
    induction m with
    | zero => simp
    | succ d ih =>
      have hstep : η - ((d + 1 : ℕ) : ℂ) * (Real.pi : ℂ) = (η - (d : ℂ) * (Real.pi : ℂ)) - (Real.pi : ℂ) := by
        push_cast; ring
      rw [hstep, Complex.tan, Complex.sin_sub_pi, Complex.cos_sub_pi, neg_div_neg_eq, ← Complex.tan, ih]
  have hcot_sub_two_pi : ∀ (m : ℕ) (ζ : ℂ),
      Complex.cot (ζ - (m : ℂ) * (2 * (Real.pi : ℂ))) = Complex.cot ζ := by
    intro m ζ
    induction m with
    | zero => simp
    | succ d ih =>
      have hstep : ζ - ((d + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ)) =
          (ζ - (d : ℂ) * (2 * (Real.pi : ℂ))) - 2 * (Real.pi : ℂ) := by
        push_cast; ring
      rw [hstep, Complex.cot, Complex.cos_sub_two_pi, Complex.sin_sub_two_pi, ← Complex.cot, ih]
  constructor
  · let v : ℝ := Real.pi * y / 2
    let η : ℂ := -(Real.pi : ℂ) / 4 + (v : ℂ) * Complex.I
    have hw2 : (Real.pi : ℂ) * z / 2 = η - (K : ℂ) * (Real.pi : ℂ) := by
      dsimp only [z, η, v]; push_cast; ring
    rw [hw2, htan_sub_pi K η]
    let r : ℝ := Real.exp (-2 * v)
    have hr_pos : 0 < r := Real.exp_pos _
    have hexp_2iη : Complex.exp (2 * η * Complex.I) = -Complex.I * (r : ℂ) := by
      have harg : 2 * η * Complex.I = ((-2 * v : ℝ) : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        dsimp only [η]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
      simp [r, Real.cos_neg, Real.sin_neg]; ring
    let u : ℂ := Complex.exp (η * Complex.I)
    have hu2 : u ^ (2 : ℕ) = -Complex.I * (r : ℂ) := by
      dsimp only [u]; rw [← Complex.exp_nat_mul]; push_cast
      rw [show (2 : ℂ) * (η * Complex.I) = 2 * η * Complex.I by ring, hexp_2iη]
    have hu_ne : 2 * u ≠ 0 := mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
    have hinv : u * Complex.exp (-(η * Complex.I)) = 1 := by
      dsimp only [u]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have halg1 : ∀ a b : ℂ, 2 * a * ((a + b) / 2) = a ^ (2 : ℕ) + a * b := fun _ _ => by ring
    have halg2 : ∀ a b : ℂ, 2 * a * ((b - a) * Complex.I / 2) = (a * b - a ^ (2 : ℕ)) * Complex.I :=
      fun _ _ => by ring
    have hcos_u : 2 * u * Complex.cos η = 1 - Complex.I * (r : ℂ) := by
      rw [Complex.cos, neg_mul]
      change 2 * u * ((u + Complex.exp (-(η * Complex.I))) / 2) = 1 - Complex.I * (r : ℂ)
      rw [halg1, hu2, hinv]; ring
    have hsin_u : 2 * u * Complex.sin η = (1 + Complex.I * (r : ℂ)) * Complex.I := by
      rw [Complex.sin, neg_mul]
      change 2 * u * ((Complex.exp (-(η * Complex.I)) - u) * Complex.I / 2) = (1 + Complex.I * (r : ℂ)) * Complex.I
      rw [halg2, hu2, hinv]; ring
    have htan_eq : Complex.tan η = ((1 + Complex.I * (r : ℂ)) * Complex.I) / (1 - Complex.I * (r : ℂ)) := by
      rw [Complex.tan, ← mul_div_mul_left (Complex.sin η) (Complex.cos η) hu_ne, hsin_u, hcos_u]
    rw [htan_eq, norm_div, norm_mul, Complex.norm_I, mul_one]
    have hnsq_eq : Complex.normSq (1 + Complex.I * (r : ℂ)) = Complex.normSq (1 - Complex.I * (r : ℂ)) := by
      simp [Complex.normSq_apply]
    have hnorm_eq : ‖1 + Complex.I * (r : ℂ)‖ = ‖1 - Complex.I * (r : ℂ)‖ := by
      rw [Complex.norm_def, Complex.norm_def, hnsq_eq]
    have hden_ne : ‖1 - Complex.I * (r : ℂ)‖ ≠ 0 := by
      refine ne_of_gt (lt_of_lt_of_le zero_lt_one ?_)
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      simp
    rw [hnorm_eq, div_self hden_ne]; norm_num
  · let w : ℝ := Real.pi * y
    let ζ : ℂ := -(Real.pi : ℂ) / 2 + (w : ℂ) * Complex.I
    have hw1 : (Real.pi : ℂ) * z = ζ - (K : ℂ) * (2 * (Real.pi : ℂ)) := by
      dsimp only [z, ζ, w]; push_cast; ring
    rw [hw1, hcot_sub_two_pi K ζ, Complex.cot]
    have hnp : -(Real.pi : ℂ) / 2 = ((-(Real.pi / 2) : ℝ) : ℂ) := by push_cast; ring
    have hsin_ζ : Complex.sin ζ = -Complex.cos ((w : ℂ) * Complex.I) := by
      dsimp only [ζ]; rw [hnp, Complex.sin_add, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
        Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two]; simp
    have hcos_ζ : Complex.cos ζ = Complex.sin ((w : ℂ) * Complex.I) := by
      dsimp only [ζ]; rw [hnp, Complex.cos_add, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
        Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two]; simp
    rw [hcos_ζ, hsin_ζ, norm_div, norm_neg]
    let r : ℝ := Real.exp w
    have hr_pos : 0 < r := Real.exp_pos w
    have hri_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
    have hexp_pos : Complex.exp (((w : ℂ) * Complex.I) * Complex.I) = ((r⁻¹ : ℝ) : ℂ) := by
      have : ((w : ℂ) * Complex.I) * Complex.I = ((-w : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.I_mul_I]; push_cast; ring
      rw [this, ← Complex.ofReal_exp, Real.exp_neg]
    have hexp_neg : Complex.exp (-(((w : ℂ) * Complex.I) * Complex.I)) = (r : ℂ) := by
      have : -(((w : ℂ) * Complex.I) * Complex.I) = (w : ℂ) := by
        rw [mul_assoc, Complex.I_mul_I]; ring
      rw [this, ← Complex.ofReal_exp]
    have hcos_wi : Complex.cos ((w : ℂ) * Complex.I) = (((r⁻¹ + r) / 2 : ℝ) : ℂ) := by
      rw [Complex.cos, neg_mul, hexp_pos, hexp_neg]; push_cast; ring
    have hsin_wi : Complex.sin ((w : ℂ) * Complex.I) = (((r - r⁻¹) / 2 : ℝ) : ℂ) * Complex.I := by
      rw [Complex.sin, neg_mul, hexp_neg, hexp_pos]; push_cast; ring
    rw [hsin_wi, hcos_wi, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < (r⁻¹ + r) / 2)]
    rw [div_le_one (by positivity : 0 < (r⁻¹ + r) / 2), abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Reflection bound `‖logDeriv riemannZeta z‖ ≤ 3 * Real.log (‖1 - z‖ + 2) + 40` and `riemannZeta z ≠ 0`
both on the half-integer left line `z = -(2K + 1/2) + i y` (`1 ≤ K`, `y : ℝ`) and on high-ordinate
left horizontal segments `z = u + i v` (`u ≤ -1`, `4 ≤ |v|`). -/
lemma norm_logDeriv_zeta_left_reflect_le {z : ℂ}
    (hz_re : z.re ≤ -1) (hz_not_int : ∀ m : ℤ, z ≠ (m : ℂ))
    (htan : ‖Complex.tan ((Real.pi : ℂ) * z / 2)‖ ≤ 2)
    (hcot : ‖Complex.cot ((Real.pi : ℂ) * z)‖ ≤ 2) :
    riemannZeta z ≠ 0 ∧
      ‖logDeriv riemannZeta z‖ ≤ 3 * Real.log (‖(1 : ℂ) - z‖ + 2) + 40 := by
  have hz_nz : riemannZeta z ≠ 0 := by
    have hnot_neg : ∀ m : ℕ, (1 : ℂ) - z ≠ -(m : ℂ) := fun m hm => by
      have : ((1 : ℂ) - z).re = -(m : ℝ) := by rw [hm]; simp
      simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1mz_ne1 : (1 : ℂ) - z ≠ 1 := fun h1 => by
      have : ((1 : ℂ) - z).re = 1 := by rw [h1]; simp
      simp at this; linarith
    have hfe := riemannZeta_one_sub hnot_neg h1mz_ne1
    rw [show (1 : ℂ) - ((1 : ℂ) - z) = z by ring] at hfe
    rw [hfe]
    have hc1 : (2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-((1 : ℂ) - z))) ≠ 0 := by
      refine mul_ne_zero two_ne_zero ?_
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _
    have hc2 : Complex.Gamma ((1 : ℂ) - z) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hc3 : Complex.cos ((Real.pi : ℂ) * ((1 : ℂ) - z) / 2) ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h0
      apply hz_not_int (-2 * k)
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hmul : (((Real.pi : ℂ) * ((1 : ℂ) - z) / 2) * 2) / (Real.pi : ℂ) =
          (((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2) * 2) / (Real.pi : ℂ) := by rw [hk]
      have hl : ((Real.pi : ℂ) * ((1 : ℂ) - z) / 2) * 2 / (Real.pi : ℂ) = (1 : ℂ) - z := by
        field_simp [hpi_ne]
      have hr : ((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2) * 2 / (Real.pi : ℂ) = 2 * (k : ℂ) + 1 := by
        field_simp [hpi_ne]
      rw [hl, hr] at hmul
      push_cast; linear_combination -hmul
    have hc4 : riemannZeta ((1 : ℂ) - z) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc1 hc2) hc3) hc4
  refine ⟨hz_nz, ?_⟩
  rw [logDeriv_riemannZeta_one_sub hz_not_int hz_nz]
  have hdig_sub : Complex.digamma z = Complex.digamma ((1 : ℂ) - z) - (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) := by
    linear_combination -(Complex.digamma_one_sub hz_not_int)
  rw [hdig_sub]
  have hb1 : ‖-logDeriv riemannZeta ((1 : ℂ) - z)‖ ≤ 12 := by
    rw [norm_neg]
    exact norm_logDeriv_riemannZeta_le_of_two_le_re (by simp; linarith)
  have hb2 : ‖Complex.log (2 * (Real.pi : ℂ))‖ ≤ 3 := by
    have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_log (by positivity), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
    have : 2 * Real.pi ≤ (Real.exp 1) ^ (3 : ℕ) := by
      have hp := pow_lt_pow_left₀ Real.exp_one_gt_two zero_le_two (by decide : (3 : ℕ) ≠ 0)
      have h23 : (2 : ℝ) ^ (3 : ℕ) = 8 := by norm_num
      linarith [Real.pi_le_four]
    have hl := Real.log_le_log (by positivity) this
    rwa [Real.log_pow, Real.log_exp, mul_one, Nat.cast_ofNat] at hl
  have hb3 : ‖Complex.digamma ((1 : ℂ) - z)‖ ≤ 3 * Real.log (‖(1 : ℂ) - z‖ + 2) + 12 :=
    norm_digamma_le_of_half_le_re (by simp; linarith)
  have hb4 : ‖(Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z)‖ ≤ 8 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_le_four, norm_nonneg (Complex.cot ((Real.pi : ℂ) * z))]
  have hb5 : ‖(Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * z / 2)‖ ≤ 4 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
    nlinarith [Real.pi_le_four, norm_nonneg (Complex.tan ((Real.pi : ℂ) * z / 2))]
  have hrw : -logDeriv riemannZeta ((1 : ℂ) - z) + Complex.log (2 * (Real.pi : ℂ)) -
      (Complex.digamma ((1 : ℂ) - z) - (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z)) +
      (Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * z / 2) =
      ((-logDeriv riemannZeta ((1 : ℂ) - z) + Complex.log (2 * (Real.pi : ℂ))) -
        Complex.digamma ((1 : ℂ) - z)) +
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) +
        (Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * z / 2)) := by ring
  rw [hrw]
  have t1 := norm_add_le
    ((-logDeriv riemannZeta ((1 : ℂ) - z) + Complex.log (2 * (Real.pi : ℂ))) -
      Complex.digamma ((1 : ℂ) - z))
    ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) +
      (Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * z / 2))
  have t2 := norm_sub_le
    (-logDeriv riemannZeta ((1 : ℂ) - z) + Complex.log (2 * (Real.pi : ℂ)))
    (Complex.digamma ((1 : ℂ) - z))
  have t3 := norm_add_le (-logDeriv riemannZeta ((1 : ℂ) - z)) (Complex.log (2 * (Real.pi : ℂ)))
  have t4 := norm_add_le
    ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z))
    ((Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * z / 2))
  linarith

/-! ## Part 5b: Double-Pole Residue Formula & Pointwise Contour Inequality on `[a_L, 5] × [-U, U]` -/

private lemma riemannZeta_conj_sh (s : ℂ) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  by_cases hs : s = 0
  · subst hs; simp [riemannZeta_zero, map_ofNat]
  · have hcs : conj s ≠ 0 := star_ne_zero.mpr hs
    rw [riemannZeta_def_of_ne_zero hcs, riemannZeta_def_of_ne_zero hs,
      completedRiemannZeta_conj, Complex.Gammaℝ_conj, map_div₀]

private lemma logDeriv_riemannZeta_conj_sh (s : ℂ) :
    logDeriv riemannZeta (conj s) = conj (logDeriv riemannZeta s) := by
  have hfn : (conj ∘ riemannZeta ∘ conj) = riemannZeta := by
    ext z; simp [Function.comp_apply]
  have hd := congrFun (deriv_conj_conj (f := riemannZeta)) s
  rw [hfn] at hd
  have hd' : deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := by
    have := congrArg conj hd
    simpa [Function.comp_apply] using this.symm
  rw [logDeriv_apply, logDeriv_apply, hd', riemannZeta_conj_sh, map_div₀]

private lemma analyticOrderNatAt_riemannZeta₁_eq_sh {ρ : ℂ} (hρ1 : ρ ≠ 1) :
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

/-- Exact rectangle residue identity for `(1 / (z - q)) * (exp ((z - s) * L) / (z - s)^2)`
when `q ≠ s` are both strictly inside `(a, b) × (c, d)`. -/
lemma rectBoundaryIntegral_inv_sub_mul_exp_div_sq
    {a b c d L : ℝ} {q s : ℂ} (hqs : q ≠ s)
    (hq : a < q.re ∧ q.re < b ∧ c < q.im ∧ q.im < d)
    (hs : a < s.re ∧ s.re < b ∧ c < s.im ∧ s.im < d) :
    rectBoundaryIntegral
      (fun z => ((1 : ℂ) / (z - q)) * (Complex.exp ((z - s) * (L : ℂ)) / (z - s) ^ (2 : ℕ)))
      a b c d =
      2 * (Real.pi : ℂ) * Complex.I *
        (Complex.exp ((q - s) * (L : ℂ)) / (q - s) ^ (2 : ℕ) +
          (L : ℂ) / (s - q) - (1 : ℂ) / (s - q) ^ (2 : ℕ)) := by
  have hab : a ≤ b := le_of_lt (lt_trans hs.1 hs.2.1)
  have hcd : c ≤ d := le_of_lt (lt_trans hs.2.2.1 hs.2.2.2)
  let E : ℂ → ℂ := fun z => Complex.exp ((z - s) * (L : ℂ))
  have hd_E : Differentiable ℂ E := fun z =>
    (((differentiableAt_id (x := z)).sub_const s).mul_const (L : ℂ)).cexp
  have han_E : AnalyticOnNhd ℂ E Set.univ := hd_E.differentiableOn.analyticOnNhd isOpen_univ
  have hd_ds : DifferentiableOn ℂ (dslope E q) Set.univ := (han_E.dslope q).differentiableOn
  have hdecomp : ∀ z : ℂ, z ≠ q → z ≠ s →
      ((1 : ℂ) / (z - q)) * (E z / (z - s) ^ (2 : ℕ)) =
        E q * (((1 : ℂ) / (z - q)) * ((1 : ℂ) / (z - s) ^ (2 : ℕ))) +
          dslope E q z / (z - s) ^ (2 : ℕ) := by
    intro z hzq hzs
    rw [dslope_of_ne E hzq, slope_def_field]
    have h1 : z - q ≠ 0 := sub_ne_zero.mpr hzq
    have h2 : z - s ≠ 0 := sub_ne_zero.mpr hzs
    generalize E z = ez, E q = eq_v
    field_simp [h1, h2]; ring
  have hne_b : ∀ p : ℂ, c < p.im → ∀ u : ℝ, (u : ℂ) + (c : ℂ) * Complex.I ≠ p := fun p hp u heq => by
    have : (((u : ℂ) + (c : ℂ) * Complex.I)).im = p.im := congrArg Complex.im heq
    simp at this; linarith
  have hne_t : ∀ p : ℂ, p.im < d → ∀ u : ℝ, (u : ℂ) + (d : ℂ) * Complex.I ≠ p := fun p hp u heq => by
    have : (((u : ℂ) + (d : ℂ) * Complex.I)).im = p.im := congrArg Complex.im heq
    simp at this; linarith
  have hne_l : ∀ p : ℂ, a < p.re → ∀ v : ℝ, (a : ℂ) + (v : ℂ) * Complex.I ≠ p := fun p hp v heq => by
    have : (((a : ℂ) + (v : ℂ) * Complex.I)).re = p.re := congrArg Complex.re heq
    simp at this; linarith
  have hne_r : ∀ p : ℂ, p.re < b → ∀ v : ℝ, (b : ℂ) + (v : ℂ) * Complex.I ≠ p := fun p hp v heq => by
    have : (((b : ℂ) + (v : ℂ) * Complex.I)).re = p.re := congrArg Complex.re heq
    simp at this; linarith
  have hc_h : Continuous (fun u : ℝ => (u : ℂ) + (c : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_t : Continuous (fun u : ℝ => (u : ℂ) + (d : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_l : Continuous (fun v : ℝ => (a : ℂ) + (v : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc_r : Continuous (fun v : ℝ => (b : ℂ) + (v : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc_p1 : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ t, γ t ≠ q) → (∀ t, γ t ≠ s) →
      Continuous (fun t : ℝ => E q * (((1 : ℂ) / (γ t - q)) * ((1 : ℂ) / (γ t - s) ^ (2 : ℕ)))) :=
    fun hγ h1 h2 => continuous_const.mul ((continuous_one_div_sub_sh hγ h1).mul (continuous_one_div_sub_sq_sh hγ h2))
  have hc_p2 : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ t, γ t ≠ s) →
      Continuous (fun t : ℝ => dslope E q (γ t) / (γ t - s) ^ (2 : ℕ)) := by
    intro γ hγ hs_ne
    have hds_c : Continuous (dslope E q) := differentiableOn_univ.mp hd_ds |>.continuous
    have heq : (fun t : ℝ => dslope E q (γ t) / (γ t - s) ^ (2 : ℕ)) =
        (fun t : ℝ => dslope E q (γ t) * ((1 : ℂ) / (γ t - s) ^ (2 : ℕ))) := by
      ext t; rw [div_eq_mul_one_div]
    rw [heq]; exact (hds_c.comp hγ).mul (continuous_one_div_sub_sq_sh hγ hs_ne)
  rw [rectBoundaryIntegral_congr
    (f := fun z => ((1 : ℂ) / (z - q)) * (E z / (z - s) ^ (2 : ℕ)))
    (g := fun z => E q * (((1 : ℂ) / (z - q)) * ((1 : ℂ) / (z - s) ^ (2 : ℕ))) +
      dslope E q z / (z - s) ^ (2 : ℕ))
    (a := a) (b := b) (c := c) (d := d) hab hcd
    (fun u _ => hdecomp _ (hne_b q hq.2.2.1 u) (hne_b s hs.2.2.1 u))
    (fun u _ => hdecomp _ (hne_t q hq.2.2.2 u) (hne_t s hs.2.2.2 u))
    (fun v _ => hdecomp _ (hne_l q hq.1 v) (hne_l s hs.1 v))
    (fun v _ => hdecomp _ (hne_r q hq.2.1 v) (hne_r s hs.2.1 v)),
    rectBoundaryIntegral_add
      (f := fun z => E q * (((1 : ℂ) / (z - q)) * ((1 : ℂ) / (z - s) ^ (2 : ℕ))))
      (g := fun z => dslope E q z / (z - s) ^ (2 : ℕ))
      (a := a) (b := b) (c := c) (d := d) hab hcd
      (hc_p1 hc_h (hne_b q hq.2.2.1) (hne_b s hs.2.2.1)).continuousOn
      (hc_p1 hc_t (hne_t q hq.2.2.2) (hne_t s hs.2.2.2)).continuousOn
      (hc_p1 hc_l (hne_l q hq.1) (hne_l s hs.1)).continuousOn
      (hc_p1 hc_r (hne_r q hq.2.1) (hne_r s hs.2.1)).continuousOn
      (hc_p2 hc_h (hne_b s hs.2.2.1)).continuousOn
      (hc_p2 hc_t (hne_t s hs.2.2.2)).continuousOn
      (hc_p2 hc_l (hne_l s hs.1)).continuousOn
      (hc_p2 hc_r (hne_r s hs.2.1)).continuousOn,
    rectBoundaryIntegral_const_mul,
    rectBoundaryIntegral_inv_mul_inv_sub_sq hqs hq hs,
    mul_zero, zero_add,
    rectBoundaryIntegral_div_sub_sq_on isOpen_univ hd_ds (Set.subset_univ _) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2]
  congr 1
  have hev_ds : dslope E q =ᶠ[nhds s] (fun w : ℂ => (E w - E q) * (w - q)⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hqs.symm] with w hw
    rw [dslope_of_ne E hw, slope_def_field, div_eq_mul_inv]
  have hEs : E s = 1 := by dsimp only [E]; simp
  have hd_Ew : HasDerivAt (fun w : ℂ => E w - E q) (L : ℂ) s := by
    have hlin : HasDerivAt (fun w : ℂ => (w - s) * (L : ℂ)) (L : ℂ) s :=
      (((hasDerivAt_id s).sub_const s).mul_const (L : ℂ)).congr_deriv (one_mul _)
    have hdE : HasDerivAt E (L : ℂ) s := hlin.cexp.congr_deriv (by simp)
    exact hdE.sub_const (E q)
  have hd_inv : HasDerivAt (fun w : ℂ => (w - q)⁻¹) (-(1 : ℂ) / (s - q) ^ (2 : ℕ)) s :=
    ((hasDerivAt_id s).sub_const q).inv (sub_ne_zero.mpr hqs.symm)
  have hd_prod : HasDerivAt (fun w : ℂ => (E w - E q) * (w - q)⁻¹)
      (E q / (q - s) ^ (2 : ℕ) + (L : ℂ) / (s - q) - (1 : ℂ) / (s - q) ^ (2 : ℕ)) s := by
    refine (hd_Ew.mul hd_inv).congr_deriv ?_
    rw [hEs]
    have h1 : q - s ≠ 0 := sub_ne_zero.mpr hqs
    have h2 : s - q ≠ 0 := sub_ne_zero.mpr hqs.symm
    generalize E q = eq_v
    field_simp [h1, h2]; ring
  exact (hd_prod.congr_of_eventuallyEq hev_ds).deriv

private lemma rectBoundaryIntegral_sum_poles_exp_div_sq
    {a b c d L : ℝ} {s : ℂ} (m : ℂ → ℕ) (S : Finset ℂ)
    (hs : a < s.re ∧ s.re < b ∧ c < s.im ∧ s.im < d)
    (hS : ∀ q ∈ S, q ≠ s ∧ a < q.re ∧ q.re < b ∧ c < q.im ∧ q.im < d) :
    rectBoundaryIntegral
      (fun z => (∑ q ∈ S, (m q : ℂ) / (z - q)) *
        (Complex.exp ((z - s) * (L : ℂ)) / (z - s) ^ (2 : ℕ))) a b c d =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑ q ∈ S, (m q : ℂ) *
          (Complex.exp ((q - s) * (L : ℂ)) / (q - s) ^ (2 : ℕ) +
            (L : ℂ) / (s - q) - (1 : ℂ) / (s - q) ^ (2 : ℕ)) := by
  have hab : a ≤ b := le_of_lt (lt_trans hs.1 hs.2.1)
  have hcd : c ≤ d := le_of_lt (lt_trans hs.2.2.1 hs.2.2.2)
  let K_s : ℂ → ℂ := fun z => Complex.exp ((z - s) * (L : ℂ)) / (z - s) ^ (2 : ℕ)
  have hKs_cont : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ t, γ t ≠ s) → Continuous (fun t : ℝ => K_s (γ t)) := by
    intro γ hγ hne
    have heq : (fun t : ℝ => K_s (γ t)) =
        (fun t : ℝ => Complex.exp ((γ t - s) * (L : ℂ)) * ((1 : ℂ) / (γ t - s) ^ (2 : ℕ))) := by
      ext t; dsimp only [K_s]; rw [div_eq_mul_one_div]
    rw [heq]
    exact (Complex.continuous_exp.comp ((hγ.sub continuous_const).mul continuous_const)).mul
      (continuous_one_div_sub_sq_sh hγ hne)
  have hne_b : ∀ p : ℂ, c < p.im → ∀ u : ℝ, (u : ℂ) + (c : ℂ) * Complex.I ≠ p := fun p hp u heq => by
    have : (((u : ℂ) + (c : ℂ) * Complex.I)).im = p.im := congrArg Complex.im heq
    simp at this; linarith
  have hne_t : ∀ p : ℂ, p.im < d → ∀ u : ℝ, (u : ℂ) + (d : ℂ) * Complex.I ≠ p := fun p hp u heq => by
    have : (((u : ℂ) + (d : ℂ) * Complex.I)).im = p.im := congrArg Complex.im heq
    simp at this; linarith
  have hne_l : ∀ p : ℂ, a < p.re → ∀ v : ℝ, (a : ℂ) + (v : ℂ) * Complex.I ≠ p := fun p hp v heq => by
    have : (((a : ℂ) + (v : ℂ) * Complex.I)).re = p.re := congrArg Complex.re heq
    simp at this; linarith
  have hne_r : ∀ p : ℂ, p.re < b → ∀ v : ℝ, (b : ℂ) + (v : ℂ) * Complex.I ≠ p := fun p hp v heq => by
    have : (((b : ℂ) + (v : ℂ) * Complex.I)).re = p.re := congrArg Complex.re heq
    simp at this; linarith
  have hc_h : Continuous (fun u : ℝ => (u : ℂ) + (c : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_t : Continuous (fun u : ℝ => (u : ℂ) + (d : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_l : Continuous (fun v : ℝ => (a : ℂ) + (v : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc_r : Continuous (fun v : ℝ => (b : ℂ) + (v : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  induction S using Finset.induction_on with
  | empty =>
    simpa using rectBoundaryIntegral_eq_zero_of_differentiableOn
      (a := a) (b := b) (c := c) (d := d) hab hcd (differentiableOn_const 0)
  | @insert q r hqr ihr =>
    have hq := hS q (Finset.mem_insert_self q r)
    have hr : ∀ p ∈ r, p ≠ s ∧ a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d :=
      fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hfn_ins : (fun z : ℂ => (∑ p ∈ insert q r, (m p : ℂ) / (z - p)) * K_s z) =
        (fun z : ℂ => (m q : ℂ) * (((1 : ℂ) / (z - q)) * K_s z) +
          (∑ p ∈ r, (m p : ℂ) / (z - p)) * K_s z) := by
      ext z; rw [Finset.sum_insert hqr, add_mul, div_eq_mul_one_div, mul_assoc]
    have hc_single : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ t, γ t ≠ q) → (∀ t, γ t ≠ s) →
        Continuous (fun t : ℝ => (m q : ℂ) * (((1 : ℂ) / (γ t - q)) * K_s (γ t))) :=
      fun hγ h1 h2 => continuous_const.mul ((continuous_one_div_sub_sh hγ h1).mul (hKs_cont hγ h2))
    have hc_rest : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ p ∈ r, ∀ t, γ t ≠ p) → (∀ t, γ t ≠ s) →
        Continuous (fun t : ℝ => (∑ p ∈ r, (m p : ℂ) / (γ t - p)) * K_s (γ t)) := by
      intro γ hγ hp_ne hs_ne
      refine (continuous_sum_finset_sh r fun p hp => ?_).mul (hKs_cont hγ hs_ne)
      have heq : (fun t : ℝ => (m p : ℂ) / (γ t - p)) =
          (fun t : ℝ => (m p : ℂ) * ((1 : ℂ) / (γ t - p))) := by
        ext t; rw [div_eq_mul_one_div]
      rw [heq]; exact continuous_const.mul (continuous_one_div_sub_sh hγ (hp_ne p hp))
    change rectBoundaryIntegral (fun z => (∑ p ∈ insert q r, (m p : ℂ) / (z - p)) * K_s z) a b c d = _
    rw [hfn_ins, rectBoundaryIntegral_add
      (f := fun z => (m q : ℂ) * (((1 : ℂ) / (z - q)) * K_s z))
      (g := fun z => (∑ p ∈ r, (m p : ℂ) / (z - p)) * K_s z)
      (a := a) (b := b) (c := c) (d := d) hab hcd
      (hc_single hc_h (hne_b q hq.2.2.2.1) (hne_b s hs.2.2.1)).continuousOn
      (hc_single hc_t (hne_t q hq.2.2.2.2) (hne_t s hs.2.2.2)).continuousOn
      (hc_single hc_l (hne_l q hq.2.1) (hne_l s hs.1)).continuousOn
      (hc_single hc_r (hne_r q hq.2.2.1) (hne_r s hs.2.1)).continuousOn
      (hc_rest hc_h (fun p hp => hne_b p (hr p hp).2.2.2.1) (hne_b s hs.2.2.1)).continuousOn
      (hc_rest hc_t (fun p hp => hne_t p (hr p hp).2.2.2.2) (hne_t s hs.2.2.2)).continuousOn
      (hc_rest hc_l (fun p hp => hne_l p (hr p hp).2.1) (hne_l s hs.1)).continuousOn
      (hc_rest hc_r (fun p hp => hne_r p (hr p hp).2.2.1) (hne_r s hs.2.1)).continuousOn,
      rectBoundaryIntegral_const_mul,
      rectBoundaryIntegral_inv_sub_mul_exp_div_sq hq.1 hq.2 hs,
      ihr hr, Finset.sum_insert hqr, mul_add]
    ring

/-- Exact contour residue identity for `(-logDeriv riemannZeta z) * (exp ((z - s) * L) / (z - s)^2)`
around `[a_L, 5] × [-U, U]` (`a_L < 1 < 5`, `0 < U`, `s ≠ 1`, `riemannZeta s ≠ 0`). -/
private lemma zeta_contour_residue_eq
    {a_L U L : ℝ} {s : ℂ} {Z_tot : Finset ℂ}
    (haL_lt1 : a_L < 1) (hU_pos : 0 < U)
    (hs_in : a_L < s.re ∧ s.re < 5 ∧ -U < s.im ∧ s.im < U)
    (hs_ne1 : s ≠ 1) (hzeta_s : riemannZeta s ≠ 0)
    (hZ_zero : ∀ q ∈ Z_tot, riemannZeta q = 0)
    (hZ_in : ∀ q ∈ Z_tot, a_L < q.re ∧ q.re < 5 ∧ -U < q.im ∧ q.im < U)
    (hZ_all : ∀ w : ℂ, a_L ≤ w.re → w.re ≤ 5 → -U ≤ w.im → w.im ≤ U →
      riemannZeta₁ w = 0 → w ∈ Z_tot) :
    ((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      rectBoundaryIntegral
        (fun z => (-logDeriv riemannZeta z) *
          (Complex.exp ((z - s) * (L : ℂ)) / (z - s) ^ (2 : ℕ)))
        a_L 5 (-U) U =
      (-deriv (logDeriv riemannZeta) s - logDeriv riemannZeta s * (L : ℂ)) +
        Complex.exp (((1 : ℂ) - s) * (L : ℂ)) / ((1 : ℂ) - s) ^ (2 : ℕ) -
        ∑ q ∈ Z_tot, (analyticOrderNatAt riemannZeta₁ q : ℂ) *
          (Complex.exp ((q - s) * (L : ℂ)) / (q - s) ^ (2 : ℕ)) := by
  have hab : a_L ≤ 5 := by linarith
  have hcd : -U ≤ U := by linarith
  have hz1_0_nz : riemannZeta₁ 0 ≠ 0 := by
    intro h0
    have hz := riemannZeta_eq_inv_sub_mul (by norm_num : (0 : ℂ) ≠ 1)
    rw [h0, mul_zero, riemannZeta_zero] at hz
    norm_num at hz
  obtain ⟨h, hh_diff, hh_eq, hh_ne_Z, hh_out⟩ :=
    entire_factor_finset_zeros differentiable_riemannZeta₁ hz1_0_nz Z_tot
  have hh_ne_rect : ∀ w ∈ Set.Icc a_L 5 ×ℂ Set.Icc (-U) U, h w ≠ 0 := by
    intro w hw
    obtain ⟨hre, him⟩ := Complex.mem_reProdIm.mp hw
    by_cases hwZ : w ∈ Z_tot
    · exact hh_ne_Z w hwZ
    · exact (hh_out w hwZ).1.not.mpr fun h0 => hwZ (hZ_all w hre.1 hre.2 him.1 him.2 h0)
  have hs_not_Z : ∀ q ∈ Z_tot, q ≠ s := fun q hq hqs => hzeta_s (hqs ▸ hZ_zero q hq)
  let U_open : Set ℂ := {w : ℂ | h w ≠ 0}
  have hU_open : IsOpen U_open := isOpen_ne.preimage hh_diff.continuous
  have hld_h_on : DifferentiableOn ℂ (logDeriv h) U_open := by
    have heq : Set.EqOn (fun w => deriv h w / h w) (logDeriv h) U_open := fun _ _ => rfl
    exact (DifferentiableOn.fun_div hh_diff.deriv.differentiableOn hh_diff.differentiableOn
      fun _ hw => hw).congr heq
  let E : ℂ → ℂ := fun z => Complex.exp ((z - s) * (L : ℂ))
  have hd_E : Differentiable ℂ E := fun z =>
    (((differentiableAt_id (x := z)).sub_const s).mul_const (L : ℂ)).cexp
  let g_h : ℂ → ℂ := fun z => (-logDeriv h z) * E z
  have hgh_on : DifferentiableOn ℂ g_h U_open := hld_h_on.neg.mul hd_E.differentiableOn
  let m : ℂ → ℕ := fun q => analyticOrderNatAt riemannZeta₁ q
  -- Pointwise decomposition of `-logDeriv riemannZeta w` away from `1`, `Z_tot`, and `{h = 0}`
  have hneg_ld_zeta : ∀ w : ℂ, w ≠ 1 → h w ≠ 0 → (∀ q ∈ Z_tot, w ≠ q) →
      -logDeriv riemannZeta w =
        (1 : ℂ) / (w - 1) - (∑ q ∈ Z_tot, (m q : ℂ) / (w - q)) - logDeriv h w := by
    intro w hw1 hhw hne_Z
    have heq_z : riemannZeta =ᶠ[nhds w] ((fun z : ℂ => (z - 1)⁻¹) * riemannZeta₁) := by
      filter_upwards [isOpen_ne.mem_nhds hw1] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    have hz1_w_nz : riemannZeta₁ w ≠ 0 := by
      rw [hh_eq w]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => ?_) hhw
      exact pow_ne_zero _ (sub_ne_zero.mpr (hne_Z q hq))
    have hinv_ne : (w - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hw1)
    have hd_inv_w : HasDerivAt (fun z : ℂ => (z - 1)⁻¹) (-(1 : ℂ) / (w - 1) ^ (2 : ℕ)) w :=
      ((hasDerivAt_id w).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hw1)
    have hld_mul := logDeriv_mul (f := fun z : ℂ => (z - 1)⁻¹) (g := riemannZeta₁) w
      hinv_ne hz1_w_nz hd_inv_w.differentiableAt (differentiable_riemannZeta₁ w)
    have hld_inv : logDeriv (fun z : ℂ => (z - 1)⁻¹) w = -(1 : ℂ) / (w - 1) := by
      rw [logDeriv_apply, hd_inv_w.deriv]
      have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
      field_simp [hsub]
    have hld_z1 := logDeriv_factor_finset_decomp hh_diff hh_eq hhw hne_Z
    have hld_eq := (logDeriv_congr_nhds heq_z).eq_of_nhds
    change logDeriv riemannZeta w = logDeriv ((fun z : ℂ => (z - 1)⁻¹) * riemannZeta₁) w at hld_eq
    rw [hld_eq, hld_mul, hld_inv, hld_z1]
    dsimp only [m]; ring
  let K_s : ℂ → ℂ := fun z => E z / (z - s) ^ (2 : ℕ)
  have h1_in : a_L < (1 : ℂ).re ∧ (1 : ℂ).re < 5 ∧ -U < (1 : ℂ).im ∧ (1 : ℂ).im < U := by
    simp only [Complex.one_re, Complex.one_im]
    exact ⟨haL_lt1, by norm_num, by linarith, by linarith⟩
  have hne_b : ∀ p : ℂ, -U < p.im → ∀ u : ℝ, (u : ℂ) + ((-U : ℝ) : ℂ) * Complex.I ≠ p := fun p hp u heq => by
    have : (((u : ℂ) + ((-U : ℝ) : ℂ) * Complex.I)).im = p.im := congrArg Complex.im heq
    simp at this; linarith
  have hne_t : ∀ p : ℂ, p.im < U → ∀ u : ℝ, (u : ℂ) + (U : ℂ) * Complex.I ≠ p := fun p hp u heq => by
    have : (((u : ℂ) + (U : ℂ) * Complex.I)).im = p.im := congrArg Complex.im heq
    simp at this; linarith
  have hne_l : ∀ p : ℂ, a_L < p.re → ∀ v : ℝ, (a_L : ℂ) + (v : ℂ) * Complex.I ≠ p := fun p hp v heq => by
    have : (((a_L : ℂ) + (v : ℂ) * Complex.I)).re = p.re := congrArg Complex.re heq
    simp at this; linarith
  have hne_r : ∀ p : ℂ, p.re < 5 → ∀ v : ℝ, (5 : ℂ) + (v : ℂ) * Complex.I ≠ p := fun p hp v heq => by
    have : (((5 : ℂ) + (v : ℂ) * Complex.I)).re = p.re := congrArg Complex.re heq
    simp at this; linarith
  have hc_h : Continuous (fun u : ℝ => (u : ℂ) + ((-U : ℝ) : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_t : Continuous (fun u : ℝ => (u : ℂ) + (U : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hc_l : Continuous (fun v : ℝ => (a_L : ℂ) + (v : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc_r : Continuous (fun v : ℝ => (5 : ℂ) + (v : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hm_b : ∀ u ∈ Set.Icc a_L 5, (u : ℂ) + ((-U : ℝ) : ℂ) * Complex.I ∈ Set.Icc a_L 5 ×ℂ Set.Icc (-U) U := by
    intro u hu; exact Complex.mem_reProdIm.mpr ⟨by simpa using hu, ⟨by simp, by simp [hcd]⟩⟩
  have hm_t : ∀ u ∈ Set.Icc a_L 5, (u : ℂ) + (U : ℂ) * Complex.I ∈ Set.Icc a_L 5 ×ℂ Set.Icc (-U) U := by
    intro u hu; exact Complex.mem_reProdIm.mpr ⟨by simpa using hu, ⟨by simp [hcd], by simp⟩⟩
  have hm_l : ∀ v ∈ Set.Icc (-U) U, (a_L : ℂ) + (v : ℂ) * Complex.I ∈ Set.Icc a_L 5 ×ℂ Set.Icc (-U) U := by
    intro v hv; exact Complex.mem_reProdIm.mpr ⟨⟨by simp, by simp [hab]⟩, by simpa using hv⟩
  have hm_r : ∀ v ∈ Set.Icc (-U) U, (5 : ℂ) + (v : ℂ) * Complex.I ∈ Set.Icc a_L 5 ×ℂ Set.Icc (-U) U := by
    intro v hv; exact Complex.mem_reProdIm.mpr ⟨⟨by simp [hab], by simp⟩, by simpa using hv⟩
  have hKs_cont : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ t, γ t ≠ s) → Continuous (fun t : ℝ => K_s (γ t)) := by
    intro γ hγ hs_ne
    have heq : (fun t : ℝ => K_s (γ t)) =
        (fun t : ℝ => E (γ t) * ((1 : ℂ) / (γ t - s) ^ (2 : ℕ))) := by
      ext t; dsimp only [K_s]; rw [div_eq_mul_one_div]
    rw [heq]; exact (hd_E.continuous.comp hγ).mul (continuous_one_div_sub_sq_sh hγ hs_ne)
  have hc_pole1 : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ t, γ t ≠ 1) → (∀ t, γ t ≠ s) →
      Continuous (fun t : ℝ => ((1 : ℂ) / (γ t - 1)) * K_s (γ t)) :=
    fun hγ h1 h2 => (continuous_one_div_sub_sh hγ h1).mul (hKs_cont hγ h2)
  have hc_sumZ : ∀ {γ : ℝ → ℂ}, Continuous γ → (∀ q ∈ Z_tot, ∀ t, γ t ≠ q) → (∀ t, γ t ≠ s) →
      Continuous (fun t : ℝ => (-(1 : ℂ)) * ((∑ q ∈ Z_tot, (m q : ℂ) / (γ t - q)) * K_s (γ t))) := by
    intro γ hγ hq_ne hs_ne
    refine continuous_const.mul ((continuous_sum_finset_sh Z_tot fun q hq => ?_).mul (hKs_cont hγ hs_ne))
    have heq : (fun t : ℝ => (m q : ℂ) / (γ t - q)) =
        (fun t : ℝ => (m q : ℂ) * ((1 : ℂ) / (γ t - q))) := by
      ext t; rw [div_eq_mul_one_div]
    rw [heq]; exact continuous_const.mul (continuous_one_div_sub_sh hγ (hq_ne q hq))
  have hc_gh : ∀ {γ : ℝ → ℂ} {S : Set ℝ}, Continuous γ →
      (∀ t ∈ S, γ t ∈ Set.Icc a_L 5 ×ℂ Set.Icc (-U) U) → (∀ t, γ t ≠ s) →
      ContinuousOn (fun t : ℝ => g_h (γ t) / (γ t - s) ^ (2 : ℕ)) S := by
    intro γ S hγ hm hs_ne
    have hc1 : ContinuousOn (fun t : ℝ => g_h (γ t)) S :=
      (hgh_on.continuousOn.mono hh_ne_rect).comp hγ.continuousOn hm
    have heq : (fun t : ℝ => g_h (γ t) / (γ t - s) ^ (2 : ℕ)) =
        (fun t : ℝ => g_h (γ t) * ((1 : ℂ) / (γ t - s) ^ (2 : ℕ))) := by
      ext t; rw [div_eq_mul_one_div]
    rw [heq]; exact hc1.mul (continuous_one_div_sub_sq_sh hγ hs_ne).continuousOn
  have hpt_bdry : ∀ w : ℂ, w ≠ 1 → h w ≠ 0 → (∀ q ∈ Z_tot, w ≠ q) →
      (-logDeriv riemannZeta w) * K_s w =
        ((1 : ℂ) / (w - 1)) * K_s w +
          ((-(1 : ℂ)) * ((∑ q ∈ Z_tot, (m q : ℂ) / (w - q)) * K_s w) +
            g_h w / (w - s) ^ (2 : ℕ)) := by
    intro w hw1 hhw hne_Z
    rw [hneg_ld_zeta w hw1 hhw hne_Z]
    dsimp only [K_s, g_h]; ring
  have hrect_eq : rectBoundaryIntegral (fun z => (-logDeriv riemannZeta z) * K_s z) a_L 5 (-U) U =
      2 * (Real.pi : ℂ) * Complex.I *
        ((E 1 / ((1 : ℂ) - s) ^ (2 : ℕ) + (L : ℂ) / (s - 1) - (1 : ℂ) / (s - 1) ^ (2 : ℕ)) -
          (∑ q ∈ Z_tot, (m q : ℂ) *
            (E q / (q - s) ^ (2 : ℕ) + (L : ℂ) / (s - q) - (1 : ℂ) / (s - q) ^ (2 : ℕ))) +
          deriv g_h s) := by
    rw [rectBoundaryIntegral_congr
      (f := fun z => (-logDeriv riemannZeta z) * K_s z)
      (g := fun z => ((1 : ℂ) / (z - 1)) * K_s z +
        ((-(1 : ℂ)) * ((∑ q ∈ Z_tot, (m q : ℂ) / (z - q)) * K_s z) + g_h z / (z - s) ^ (2 : ℕ)))
      (a := a_L) (b := 5) (c := -U) (d := U) hab hcd
      (fun u hu => hpt_bdry _ (hne_b 1 h1_in.2.2.1 u) (hh_ne_rect _ (hm_b u hu))
        (fun q hq => hne_b q (hZ_in q hq).2.2.1 u))
      (fun u hu => hpt_bdry _ (hne_t 1 h1_in.2.2.2 u) (hh_ne_rect _ (hm_t u hu))
        (fun q hq => hne_t q (hZ_in q hq).2.2.2 u))
      (fun v hv => hpt_bdry _ (hne_l 1 h1_in.1 v) (hh_ne_rect _ (hm_l v hv))
        (fun q hq => hne_l q (hZ_in q hq).1 v))
      (fun v hv => hpt_bdry _ (hne_r 1 h1_in.2.1 v) (hh_ne_rect _ (hm_r v hv))
        (fun q hq => hne_r q (hZ_in q hq).2.1 v)),
      rectBoundaryIntegral_add
        (f := fun z => ((1 : ℂ) / (z - 1)) * K_s z)
        (g := fun z => (-(1 : ℂ)) * ((∑ q ∈ Z_tot, (m q : ℂ) / (z - q)) * K_s z) + g_h z / (z - s) ^ (2 : ℕ))
        (a := a_L) (b := 5) (c := -U) (d := U) hab hcd
        (hc_pole1 hc_h (hne_b 1 h1_in.2.2.1) (hne_b s hs_in.2.2.1)).continuousOn
        (hc_pole1 hc_t (hne_t 1 h1_in.2.2.2) (hne_t s hs_in.2.2.2)).continuousOn
        (hc_pole1 hc_l (hne_l 1 h1_in.1) (hne_l s hs_in.1)).continuousOn
        (hc_pole1 hc_r (hne_r 1 h1_in.2.1) (hne_r s hs_in.2.1)).continuousOn
        ((hc_sumZ hc_h (fun q hq => hne_b q (hZ_in q hq).2.2.1) (hne_b s hs_in.2.2.1)).continuousOn.add
          (hc_gh hc_h hm_b (hne_b s hs_in.2.2.1)))
        ((hc_sumZ hc_t (fun q hq => hne_t q (hZ_in q hq).2.2.2) (hne_t s hs_in.2.2.2)).continuousOn.add
          (hc_gh hc_t hm_t (hne_t s hs_in.2.2.2)))
        ((hc_sumZ hc_l (fun q hq => hne_l q (hZ_in q hq).1) (hne_l s hs_in.1)).continuousOn.add
          (hc_gh hc_l hm_l (hne_l s hs_in.1)))
        ((hc_sumZ hc_r (fun q hq => hne_r q (hZ_in q hq).2.1) (hne_r s hs_in.2.1)).continuousOn.add
          (hc_gh hc_r hm_r (hne_r s hs_in.2.1))),
      rectBoundaryIntegral_add
        (f := fun z => (-(1 : ℂ)) * ((∑ q ∈ Z_tot, (m q : ℂ) / (z - q)) * K_s z))
        (g := fun z => g_h z / (z - s) ^ (2 : ℕ))
        (a := a_L) (b := 5) (c := -U) (d := U) hab hcd
        (hc_sumZ hc_h (fun q hq => hne_b q (hZ_in q hq).2.2.1) (hne_b s hs_in.2.2.1)).continuousOn
        (hc_sumZ hc_t (fun q hq => hne_t q (hZ_in q hq).2.2.2) (hne_t s hs_in.2.2.2)).continuousOn
        (hc_sumZ hc_l (fun q hq => hne_l q (hZ_in q hq).1) (hne_l s hs_in.1)).continuousOn
        (hc_sumZ hc_r (fun q hq => hne_r q (hZ_in q hq).2.1) (hne_r s hs_in.2.1)).continuousOn
        (hc_gh hc_h hm_b (hne_b s hs_in.2.2.1))
        (hc_gh hc_t hm_t (hne_t s hs_in.2.2.2))
        (hc_gh hc_l hm_l (hne_l s hs_in.1))
        (hc_gh hc_r hm_r (hne_r s hs_in.2.1)),
      rectBoundaryIntegral_const_mul,
      rectBoundaryIntegral_inv_sub_mul_exp_div_sq hs_ne1.symm h1_in hs_in,
      rectBoundaryIntegral_sum_poles_exp_div_sq m Z_tot hs_in
        (fun q hq => ⟨hs_not_Z q hq, hZ_in q hq⟩),
      rectBoundaryIntegral_div_sub_sq_on hU_open hgh_on hh_ne_rect
        hs_in.1 hs_in.2.1 hs_in.2.2.1 hs_in.2.2.2]
    dsimp only [E]; ring
  -- Evaluate `deriv g_h s` and `-deriv (logDeriv riemannZeta) s` at `s`!
  have hs_mem_rect : s ∈ Set.Icc a_L 5 ×ℂ Set.Icc (-U) U :=
    Complex.mem_reProdIm.mpr
      ⟨⟨le_of_lt hs_in.1, le_of_lt hs_in.2.1⟩, ⟨le_of_lt hs_in.2.2.1, le_of_lt hs_in.2.2.2⟩⟩
  have hhs_nz : h s ≠ 0 := hh_ne_rect s hs_mem_rect
  have hd_ldh_s : DifferentiableAt ℂ (logDeriv h) s :=
    ((hld_h_on.analyticOnNhd hU_open) s hhs_nz).differentiableAt
  have hderiv_gh : deriv g_h s = -deriv (logDeriv h) s - logDeriv h s * (L : ℂ) := by
    have hEs : E s = 1 := by dsimp only [E]; simp
    have hlin : HasDerivAt (fun w : ℂ => (w - s) * (L : ℂ)) (L : ℂ) s :=
      (((hasDerivAt_id s).sub_const s).mul_const (L : ℂ)).congr_deriv (one_mul _)
    have hdE : HasDerivAt E (L : ℂ) s := hlin.cexp.congr_deriv (by simp)
    have hd_prod : HasDerivAt g_h (-deriv (logDeriv h) s - logDeriv h s * (L : ℂ)) s := by
      refine (hd_ldh_s.hasDerivAt.neg.mul hdE).congr_deriv ?_
      rw [hEs, Pi.neg_apply]; ring
    exact hd_prod.deriv
  have hev_Z : ∀ᶠ w : ℂ in nhds s, ∀ q ∈ Z_tot, w ≠ q := by
    have key : ∀ S : Finset ℂ, (∀ q ∈ S, q ≠ s) → ∀ᶠ w : ℂ in nhds s, ∀ q ∈ S, w ≠ q := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; exact Filter.Eventually.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim
      | @insert q r _ ihr =>
        intro hSr
        have hq : ∀ᶠ w : ℂ in nhds s, w ≠ q :=
          isOpen_ne.mem_nhds (hSr q (Finset.mem_insert_self q r)).symm
        filter_upwards [hq, ihr (fun p hp => hSr p (Finset.mem_insert_of_mem hp))] with w hwq hwr p hp
        rcases Finset.mem_insert.mp hp with rfl | hpr
        · exact hwq
        · exact hwr p hpr
    exact key Z_tot hs_not_Z
  have hderiv_neg_ld : -deriv (logDeriv riemannZeta) s =
      -(1 : ℂ) / (s - 1) ^ (2 : ℕ) +
        (∑ q ∈ Z_tot, (m q : ℂ) * ((1 : ℂ) / (s - q) ^ (2 : ℕ))) -
        deriv (logDeriv h) s := by
    have hev_eq : (fun w : ℂ => -logDeriv riemannZeta w) =ᶠ[nhds s]
        (fun w : ℂ => (w - 1)⁻¹ - (∑ q ∈ Z_tot, (m q : ℂ) * (w - q)⁻¹) - logDeriv h w) := by
      filter_upwards [isOpen_ne.mem_nhds hs_ne1, hU_open.mem_nhds hhs_nz, hev_Z] with w hw1 hhw hne_Z
      rw [hneg_ld_zeta w hw1 hhw hne_Z]
      simp_rw [one_div, div_eq_mul_inv]
    have hd_rhs : HasDerivAt
        (fun w : ℂ => (w - 1)⁻¹ - (∑ q ∈ Z_tot, (m q : ℂ) * (w - q)⁻¹) - logDeriv h w)
        (-(1 : ℂ) / (s - 1) ^ (2 : ℕ) -
          (∑ q ∈ Z_tot, (m q : ℂ) * (-(1 : ℂ) / (s - q) ^ (2 : ℕ))) -
          deriv (logDeriv h) s) s := by
      have hd1 : HasDerivAt (fun w : ℂ => (w - 1)⁻¹) (-(1 : ℂ) / (s - 1) ^ (2 : ℕ)) s :=
        ((hasDerivAt_id s).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hs_ne1)
      have hd2 : HasDerivAt (fun w : ℂ => ∑ q ∈ Z_tot, (m q : ℂ) * (w - q)⁻¹)
          (∑ q ∈ Z_tot, (m q : ℂ) * (-(1 : ℂ) / (s - q) ^ (2 : ℕ))) s := by
        refine HasDerivAt.fun_sum fun q hq => ?_
        exact (((hasDerivAt_id s).sub_const q).inv (sub_ne_zero.mpr (hs_not_Z q hq).symm)).const_mul (m q : ℂ)
      exact (hd1.sub hd2).sub hd_ldh_s.hasDerivAt
    have hd_zeta_ld : DifferentiableAt ℂ (logDeriv riemannZeta) s := by
      have han := analyticOn_riemannZeta s hs_ne1
      have heq : logDeriv riemannZeta = fun w => deriv riemannZeta w * (riemannZeta w)⁻¹ := by
        ext w; rw [logDeriv_apply, div_eq_mul_inv]
      rw [heq]
      exact han.deriv.differentiableAt.mul (han.differentiableAt.inv hzeta_s)
    have hval := ((hd_zeta_ld.hasDerivAt.neg).congr_of_eventuallyEq hev_eq.symm).unique hd_rhs
    rw [hval]
    have hsum_neg : (∑ q ∈ Z_tot, (m q : ℂ) * (-(1 : ℂ) / (s - q) ^ (2 : ℕ))) =
        -(∑ q ∈ Z_tot, (m q : ℂ) * ((1 : ℂ) / (s - q) ^ (2 : ℕ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hsum_neg]; ring
  have hval_neg_ld := hneg_ld_zeta s hs_ne1 hhs_nz fun q hq => (hs_not_Z q hq).symm
  change ((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
    rectBoundaryIntegral (fun z => (-logDeriv riemannZeta z) * K_s z) a_L 5 (-U) U = _
  rw [hrect_eq, hderiv_gh]
  have h2pi_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hcancel_2pi : ((1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      (2 * (Real.pi : ℂ) * Complex.I *
        ((E 1 / ((1 : ℂ) - s) ^ (2 : ℕ) + (L : ℂ) / (s - 1) - (1 : ℂ) / (s - 1) ^ (2 : ℕ)) -
          (∑ q ∈ Z_tot, (m q : ℂ) *
            (E q / (q - s) ^ (2 : ℕ) + (L : ℂ) / (s - q) - (1 : ℂ) / (s - q) ^ (2 : ℕ))) +
          (-deriv (logDeriv h) s - logDeriv h s * (L : ℂ)))) =
      (E 1 / ((1 : ℂ) - s) ^ (2 : ℕ) + (L : ℂ) / (s - 1) - (1 : ℂ) / (s - 1) ^ (2 : ℕ)) -
        (∑ q ∈ Z_tot, (m q : ℂ) *
          (E q / (q - s) ^ (2 : ℕ) + (L : ℂ) / (s - q) - (1 : ℂ) / (s - q) ^ (2 : ℕ))) +
        (-deriv (logDeriv h) s - logDeriv h s * (L : ℂ)) := by
    generalize
      ((E 1 / ((1 : ℂ) - s) ^ (2 : ℕ) + (L : ℂ) / (s - 1) - (1 : ℂ) / (s - 1) ^ (2 : ℕ)) -
        (∑ q ∈ Z_tot, (m q : ℂ) *
          (E q / (q - s) ^ (2 : ℕ) + (L : ℂ) / (s - q) - (1 : ℂ) / (s - q) ^ (2 : ℕ))) +
        (-deriv (logDeriv h) s - logDeriv h s * (L : ℂ))) = W
    field_simp [h2pi_ne]
  rw [hcancel_2pi]
  have hsum_split : (∑ q ∈ Z_tot, (m q : ℂ) *
        (E q / (q - s) ^ (2 : ℕ) + (L : ℂ) / (s - q) - (1 : ℂ) / (s - q) ^ (2 : ℕ))) =
      (∑ q ∈ Z_tot, (m q : ℂ) * (E q / (q - s) ^ (2 : ℕ))) +
        (∑ q ∈ Z_tot, (m q : ℂ) / (s - q)) * (L : ℂ) -
        (∑ q ∈ Z_tot, (m q : ℂ) * ((1 : ℂ) / (s - q) ^ (2 : ℕ))) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    generalize E q = eq_v; ring
  rw [hsum_split]
  have hld_mul_L : -logDeriv riemannZeta s * (L : ℂ) =
      (L : ℂ) / (s - 1) - (∑ q ∈ Z_tot, (m q : ℂ) / (s - q)) * (L : ℂ) - logDeriv h s * (L : ℂ) := by
    rw [hval_neg_ld]; ring
  have hE1 : E 1 = Complex.exp (((1 : ℂ) - s) * (L : ℂ)) := rfl
  have hsum_Em : (∑ q ∈ Z_tot, (m q : ℂ) * (E q / (q - s) ^ (2 : ℕ))) =
      ∑ q ∈ Z_tot, (analyticOrderNatAt riemannZeta₁ q : ℂ) *
        (Complex.exp ((q - s) * (L : ℂ)) / (q - s) ^ (2 : ℕ)) := rfl
  rw [hE1, hsum_Em]
  generalize Complex.exp (((1 : ℂ) - s) * (L : ℂ)) / ((1 : ℂ) - s) ^ (2 : ℕ) = P1
  generalize (∑ q ∈ Z_tot, (analyticOrderNatAt riemannZeta₁ q : ℂ) *
    (Complex.exp ((q - s) * (L : ℂ)) / (q - s) ^ (2 : ℕ))) = PZ
  linear_combination -hderiv_neg_ld - hld_mul_L

/-- Bounds on the bottom and top horizontal edges of `[a_L, 5] × [-U, U]` (`K := 20 * ⌈Real.log T⌉₊ + 2`). -/
private lemma zeta_contour_horiz_edges_le
    {T U x σ t : ℝ}
    (hT : Real.exp 2000 ≤ T)
    (hx2 : 2 ≤ x) (hxT2 : x ≤ T ^ (2 : ℕ))
    (hσ_gt : 1 / 2 < σ) (_hσ_le : σ ≤ 4)
    (ht_lo : T - 1 ≤ t) (ht_hi : t ≤ 2 * T + 1)
    (hU_lo : T ^ (12 : ℕ) ≤ U) (hU_hi : U ≤ T ^ (12 : ℕ) + 1)
    (hhor_U : ∀ u ∈ Set.Icc (-1 : ℝ) 5,
      ‖logDeriv riemannZeta ((u : ℂ) + (U : ℂ) * Complex.I)‖ ≤
        90000 * (Real.log (T ^ (12 : ℕ))) ^ (2 : ℕ)) :
    let K : ℕ := 20 * ⌈Real.log T⌉₊ + 2
    let a_L : ℝ := -(2 * (K : ℝ) + 1 / 2)
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let F : ℂ → ℂ := fun z => (-logDeriv riemannZeta z) *
      (Complex.exp ((z - s) * (Real.log x : ℂ)) / (z - s) ^ (2 : ℕ))
    ‖∫ u : ℝ in a_L..5, F ((u : ℂ) + ((-U : ℝ) : ℂ) * Complex.I)‖ ≤ 1 ∧
    ‖∫ u : ℝ in a_L..5, F ((u : ℂ) + (U : ℂ) * Complex.I)‖ ≤ 1 := by
  intro K a_L s F
  have hT_gt_1e9 : (1000000000 : ℝ) ≤ T := by
    have h2_30 : (1000000000 : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
    have he_30 : (2 : ℝ) ^ (30 : ℕ) ≤ (Real.exp 1) ^ (30 : ℕ) :=
      pow_le_pow_left₀ zero_le_two (le_of_lt Real.exp_one_gt_two) 30
    have hexp : (Real.exp 1) ^ (30 : ℕ) ≤ Real.exp 2000 := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hT_pos : 0 < T := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogT_ge2000 : 2000 ≤ Real.log T := by
    have hl := Real.log_le_log (Real.exp_pos 2000) hT
    rwa [Real.log_exp] at hl
  have hlogT_sq_le_4T : (Real.log T) ^ (2 : ℕ) ≤ 4 * T := by
    have hsq_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
    have hl1 : Real.log (Real.sqrt T) ≤ Real.sqrt T := by
      linarith [Real.log_le_sub_one_of_pos hsq_pos]
    rw [Real.log_sqrt (le_of_lt hT_pos)] at hl1
    have hl2 : Real.log T ≤ 2 * Real.sqrt T := by linarith
    have hp := pow_le_pow_left₀ (by linarith) hl2 2
    have hrhs : (2 * Real.sqrt T) ^ (2 : ℕ) = 4 * T := by
      calc (2 * Real.sqrt T) ^ (2 : ℕ) = 4 * (Real.sqrt T ^ (2 : ℕ)) := by ring
        _ = 4 * T := by rw [Real.sq_sqrt (le_of_lt hT_pos)]
    rwa [hrhs] at hp
  let U₀ : ℝ := T ^ (12 : ℕ)
  have hU₀_def : U₀ = T ^ (12 : ℕ) := rfl
  have hU₀_ge_100T : 100 * T ≤ U₀ := by
    rw [hU₀_def]
    have : T * 100 ≤ T * (T ^ (11 : ℕ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hT_pos)
      have h2_11 : (2 : ℝ) ^ (11 : ℕ) ≤ T ^ (11 : ℕ) :=
        pow_le_pow_left₀ zero_le_two (by linarith) 11
      linarith [show (100 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) by norm_num]
    linarith [show T * T ^ (11 : ℕ) = T ^ (12 : ℕ) by ring]
  have hU_pos : 0 < U := by linarith
  have hK_lo : 20 * Real.log T + 2 ≤ (K : ℝ) := by
    dsimp only [K]; push_cast; linarith [Nat.le_ceil (Real.log T)]
  have hK_hi : (K : ℝ) ≤ 22 * Real.log T := by
    dsimp only [K]; push_cast
    have hc : (⌈Real.log T⌉₊ : ℝ) ≤ Real.log T + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by linarith))
    linarith
  have haL_hi : a_L ≤ -40 * Real.log T - 4 := by
    have haL_def : a_L = -(2 * (K : ℝ) + 1 / 2) := rfl
    rw [haL_def]; linarith
  have haL_lo : -45 * T ≤ a_L := by
    have haL_def : a_L = -(2 * (K : ℝ) + 1 / 2) := rfl
    have hlT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT_pos]
    rw [haL_def]; linarith
  have hab : a_L ≤ 5 := by linarith
  have hlen_h : 5 - a_L ≤ U₀ := by linarith
  have hlogU₀_ge1 : 1 ≤ Real.log U₀ := by
    rw [hU₀_def, Real.log_pow, Nat.cast_ofNat]; linarith
  have hld_horiz : ∀ u ∈ Set.Icc a_L 5, ∀ sgn : ℝ, |sgn| = 1 →
      ‖logDeriv riemannZeta ((u : ℂ) + ((sgn * U : ℝ) : ℂ) * Complex.I)‖ ≤
        90000 * (Real.log U₀) ^ (2 : ℕ) := by
    intro u hu sgn hsgn
    by_cases hu_m1 : -1 ≤ u
    · have hu_mem : u ∈ Set.Icc (-1 : ℝ) 5 := ⟨hu_m1, hu.2⟩
      rcases abs_eq (zero_le_one' ℝ) |>.mp hsgn with rfl | rfl
      · simpa only [one_mul] using hhor_U u hu_mem
      · have hconj : (u : ℂ) + ((-1 * U : ℝ) : ℂ) * Complex.I =
            conj ((u : ℂ) + (U : ℂ) * Complex.I) := by
          apply Complex.ext <;> simp
        rw [hconj, logDeriv_riemannZeta_conj_sh, Complex.norm_conj]
        exact hhor_U u hu_mem
    · have hu_le : u ≤ -1 := le_of_not_ge hu_m1
      let z : ℂ := (u : ℂ) + ((sgn * U : ℝ) : ℂ) * Complex.I
      have hzim_abs : |z.im| = U := by
        simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, abs_mul, hsgn,
          one_mul, abs_of_pos hU_pos]
      have hz_not_int : ∀ m : ℤ, z ≠ (m : ℂ) := fun m hm => by
        have : |z.im| = 0 := by rw [hm]; simp
        linarith
      have hpz2_im : 2 ≤ |((Real.pi : ℂ) * z / 2).im| := by
        have him : ((Real.pi : ℂ) * z / 2).im = (Real.pi / 2) * z.im := by
          simp [Complex.mul_im, div_eq_mul_inv]; ring
        rw [him, abs_mul, hzim_abs, abs_of_pos (by positivity)]
        nlinarith [Real.pi_gt_three]
      have hpz_im : 2 ≤ |((Real.pi : ℂ) * z).im| := by
        have him : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp [Complex.mul_im]
        rw [him, abs_mul, hzim_abs, abs_of_pos Real.pi_pos]
        nlinarith [Real.pi_gt_three]
      have hrefl := (norm_logDeriv_zeta_left_reflect_le (z := z) (by simp [z, hu_le]) hz_not_int
        (norm_tan_cot_of_two_le_abs_im hpz2_im).1
        (norm_tan_cot_of_two_le_abs_im hpz_im).2).2
      have h1mz_le : ‖(1 : ℂ) - z‖ + 2 ≤ U₀ ^ (2 : ℕ) := by
        have htr : ‖(1 : ℂ) - z‖ ≤ 1 + (|z.re| + |z.im|) :=
          le_trans (norm_sub_le 1 z) (by rw [norm_one]; linarith [Complex.norm_le_abs_re_add_abs_im z])
        have hzre_abs : |z.re| ≤ 45 * T := by
          simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
          rw [abs_of_neg (by linarith)]; linarith [hu.1]
        rw [hzim_abs] at htr
        calc ‖(1 : ℂ) - z‖ + 2 ≤ 3 * U₀ := by linarith [htr, hzre_abs, hU_hi, hU₀_ge_100T]
          _ ≤ U₀ * U₀ := by nlinarith [hU₀_ge_100T]
          _ = U₀ ^ (2 : ℕ) := by ring
      have hlog_le : Real.log (‖(1 : ℂ) - z‖ + 2) ≤ 2 * Real.log U₀ := by
        have h := Real.log_le_log (by positivity) h1mz_le
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      have hsq1 : Real.log U₀ ≤ (Real.log U₀) ^ (2 : ℕ) := by nlinarith [hlogU₀_ge1]
      have hsq2 : 1 ≤ (Real.log U₀) ^ (2 : ℕ) := by nlinarith [hlogU₀_ge1]
      change ‖logDeriv riemannZeta z‖ ≤ 90000 * (Real.log U₀) ^ (2 : ℕ)
      linarith
  have hx5_le : x ^ (5 : ℝ) ≤ T ^ (10 : ℕ) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc x ^ (5 : ℕ) ≤ (T ^ (2 : ℕ)) ^ (5 : ℕ) := pow_le_pow_left₀ (le_of_lt hx_pos) hxT2 5
      _ = T ^ (10 : ℕ) := by ring
  have hhor_edge_bound : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ u : ℝ in a_L..5, F ((u : ℂ) + ((sgn * U : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
    intro sgn hsgn
    have hp : ∀ u ∈ Set.uIoc a_L 5,
        ‖F ((u : ℂ) + ((sgn * U : ℝ) : ℂ) * Complex.I)‖ ≤
          (90000 * (Real.log U₀) ^ (2 : ℕ)) * (4 * (T ^ (10 : ℕ)) / (U₀ ^ (2 : ℕ))) := by
      intro u hu
      rw [Set.uIoc_of_le hab] at hu
      have hu_icc : u ∈ Set.Icc a_L 5 := ⟨le_of_lt hu.1, hu.2⟩
      dsimp only [F]
      rw [norm_mul, norm_neg, norm_div, Complex.norm_exp, norm_pow]
      have hld := hld_horiz u hu_icc sgn hsgn
      have hre : ((((u : ℂ) + ((sgn * U : ℝ) : ℂ) * Complex.I) - s) * (Real.log x : ℂ)).re =
          (u - σ) * Real.log x := by simp [s, Complex.mul_re]
      rw [hre]
      have hexp_le : Real.exp ((u - σ) * Real.log x) ≤ T ^ (10 : ℕ) := by
        have h1 : (u - σ) * Real.log x ≤ 5 * Real.log x :=
          mul_le_mul_of_nonneg_right (by linarith [hu.2]) (Real.log_nonneg (by linarith))
        have h2 : Real.exp (5 * Real.log x) = x ^ (5 : ℝ) := by
          rw [Real.rpow_def_of_pos hx_pos, mul_comm]
        exact le_trans (h2 ▸ Real.exp_le_exp.mpr h1) hx5_le
      have hdist_ge : U₀ / 2 ≤ ‖((u : ℂ) + ((sgn * U : ℝ) : ℂ) * Complex.I) - s‖ := by
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        have him : (((u : ℂ) + ((sgn * U : ℝ) : ℂ) * Complex.I) - s).im = sgn * U - t := by
          simp [s]
        rw [him]
        rcases abs_eq (zero_le_one' ℝ) |>.mp hsgn with rfl | rfl
        · rw [one_mul, abs_of_pos (by linarith)]; linarith
        · rw [neg_one_mul, abs_of_neg (by linarith)]; linarith
      have hsq_ge : (U₀ ^ (2 : ℕ)) / 4 ≤
          ‖((u : ℂ) + ((sgn * U : ℝ) : ℂ) * Complex.I) - s‖ ^ (2 : ℕ) := by
        have hm := pow_le_pow_left₀ (by linarith) hdist_ge 2
        linarith [show (U₀ / 2) ^ (2 : ℕ) = (U₀ ^ (2 : ℕ)) / 4 by ring]
      have hkern : Real.exp ((u - σ) * Real.log x) /
          (‖((u : ℂ) + ((sgn * U : ℝ) : ℂ) * Complex.I) - s‖ ^ (2 : ℕ)) ≤
          4 * (T ^ (10 : ℕ)) / (U₀ ^ (2 : ℕ)) := by
        calc Real.exp ((u - σ) * Real.log x) /
            (‖((u : ℂ) + ((sgn * U : ℝ) : ℂ) * Complex.I) - s‖ ^ (2 : ℕ))
          ≤ (T ^ (10 : ℕ)) / ((U₀ ^ (2 : ℕ)) / 4) :=
            div_le_div₀ (by positivity) hexp_le (by positivity) hsq_ge
          _ = 4 * (T ^ (10 : ℕ)) / (U₀ ^ (2 : ℕ)) := by ring
      exact mul_le_mul hld hkern (by positivity) (by positivity)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hp
    rw [abs_of_pos (by linarith : 0 < 5 - a_L)] at hb
    calc
      ‖∫ u : ℝ in a_L..5, F ((u : ℂ) + ((sgn * U : ℝ) : ℂ) * Complex.I)‖
        ≤ ((90000 * (Real.log U₀) ^ (2 : ℕ)) * (4 * (T ^ (10 : ℕ)) / (U₀ ^ (2 : ℕ)))) * U₀ :=
          le_trans hb (mul_le_mul_of_nonneg_left hlen_h (by positivity))
      _ = (360000 * (Real.log U₀) ^ (2 : ℕ) * (T ^ (10 : ℕ))) / U₀ := by
          field_simp [show U₀ ≠ 0 by linarith]; ring
      _ ≤ 1 := by
          rw [hU₀_def, Real.log_pow, Nat.cast_ofNat, div_le_one (by positivity)]
          have hlog_sq : (12 * Real.log T) ^ (2 : ℕ) ≤ 576 * T := by
            calc (12 * Real.log T) ^ (2 : ℕ) = 144 * ((Real.log T) ^ (2 : ℕ)) := by ring
              _ ≤ 144 * (4 * T) := mul_le_mul_of_nonneg_left hlogT_sq_le_4T (by norm_num)
              _ = 576 * T := by ring
          calc
            360000 * (12 * Real.log T) ^ (2 : ℕ) * T ^ (10 : ℕ)
              ≤ 360000 * (576 * T) * T ^ (10 : ℕ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_sq (by norm_num)) (by positivity)
            _ = 207360000 * T * T ^ (10 : ℕ) := by ring
            _ ≤ T * T * T ^ (10 : ℕ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by linarith [hT_gt_1e9]) (le_of_lt hT_pos)) (by positivity)
            _ = T ^ (12 : ℕ) := by ring
  exact ⟨by simpa only [neg_one_mul] using hhor_edge_bound (-1) (by norm_num),
    by simpa only [one_mul] using hhor_edge_bound 1 (by norm_num)⟩

/-- Bound on the left vertical edge of `[a_L, 5] × [-U, U]` (`K := 20 * ⌈Real.log T⌉₊ + 2`). -/
private lemma zeta_contour_left_edge_le
    {T U x σ t : ℝ}
    (hT : Real.exp 2000 ≤ T)
    (hx2 : 2 ≤ x)
    (hσ_gt : 1 / 2 < σ)
    (hU_lo : T ^ (12 : ℕ) ≤ U) (hU_hi : U ≤ T ^ (12 : ℕ) + 1) :
    let K : ℕ := 20 * ⌈Real.log T⌉₊ + 2
    let a_L : ℝ := -(2 * (K : ℝ) + 1 / 2)
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let F : ℂ → ℂ := fun z => (-logDeriv riemannZeta z) *
      (Complex.exp ((z - s) * (Real.log x : ℂ)) / (z - s) ^ (2 : ℕ))
    ‖Complex.I * ∫ v : ℝ in (-U)..U, F ((a_L : ℂ) + (v : ℂ) * Complex.I)‖ ≤ 1 := by
  intro K a_L s F
  have he2000 : (2000 : ℝ) < Real.exp 2000 := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hT_ge2000 : 2000 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hlogT_ge2000 : 2000 ≤ Real.log T := by
    have hl := Real.log_le_log (Real.exp_pos 2000) hT
    rwa [Real.log_exp] at hl
  let U₀ : ℝ := T ^ (12 : ℕ)
  have hU₀_def : U₀ = T ^ (12 : ℕ) := rfl
  have hU₀_ge_100T : 100 * T ≤ U₀ := by
    rw [hU₀_def]
    have : T * 100 ≤ T * (T ^ (11 : ℕ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hT_pos)
      have h2_11 : (2 : ℝ) ^ (11 : ℕ) ≤ T ^ (11 : ℕ) :=
        pow_le_pow_left₀ zero_le_two (by linarith) 11
      linarith [show (100 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) by norm_num]
    linarith [show T * T ^ (11 : ℕ) = T ^ (12 : ℕ) by ring]
  have hU_pos : 0 < U := by linarith
  have hK_lo : 20 * Real.log T + 2 ≤ (K : ℝ) := by
    dsimp only [K]; push_cast; linarith [Nat.le_ceil (Real.log T)]
  have hK_hi : (K : ℝ) ≤ 22 * Real.log T := by
    dsimp only [K]; push_cast
    have hc : (⌈Real.log T⌉₊ : ℝ) ≤ Real.log T + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by linarith))
    linarith
  have haL_hi : a_L ≤ -40 * Real.log T - 4 := by
    have haL_def : a_L = -(2 * (K : ℝ) + 1 / 2) := rfl
    rw [haL_def]; linarith
  have haL_lo : -45 * T ≤ a_L := by
    have haL_def : a_L = -(2 * (K : ℝ) + 1 / 2) := rfl
    have hlT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT_pos]
    rw [haL_def]; linarith
  rw [norm_mul, Complex.norm_I, one_mul]
  have hlogx_ge_half : (1 / 2 : ℝ) ≤ Real.log x := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := div_one_add_le_log_one_add (u := 1) zero_le_one
      norm_num at h; exact h
    exact le_trans h2 (Real.log_le_log zero_lt_two hx2)
  have hp : ∀ v ∈ Set.uIoc (-U) U,
      ‖F ((a_L : ℂ) + (v : ℂ) * Complex.I)‖ ≤ (100 * T) * ((T ^ (20 : ℕ))⁻¹) := by
    intro v hv
    rw [Set.uIoc_of_le (by linarith : -U ≤ U)] at hv
    let z : ℂ := (a_L : ℂ) + (v : ℂ) * Complex.I
    have hz_not_int : ∀ m : ℤ, z ≠ (m : ℂ) := fun m hm => by
      have h1 : z.re = (m : ℝ) := by rw [hm]; simp
      have hzre : z.re = -(2 * (K : ℝ) + 1 / 2) := by simp [z, a_L]
      have h2m : (2 * m : ℤ) = -(4 * (K : ℤ) + 1) := by
        have hr : ((2 * m : ℤ) : ℝ) = ((-(4 * (K : ℤ) + 1) : ℤ) : ℝ) := by
          push_cast; linarith [h1, hzre]
        exact_mod_cast hr
      omega
    obtain ⟨htan, hcot⟩ := norm_tan_cot_half_int_le K v
    have hld := (norm_logDeriv_zeta_left_reflect_le (z := z) (by simp [z]; linarith) hz_not_int
      htan (le_trans hcot (by norm_num))).2
    have h1mz_le : ‖(1 : ℂ) - z‖ + 2 ≤ U₀ ^ (2 : ℕ) := by
      have htr : ‖(1 : ℂ) - z‖ ≤ 1 + (|z.re| + |z.im|) :=
        le_trans (norm_sub_le 1 z) (by rw [norm_one]; linarith [Complex.norm_le_abs_re_add_abs_im z])
      have hzre_abs : |z.re| ≤ 45 * T := by
        simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        rw [abs_of_neg (by linarith)]; linarith
      have hzim_abs : |z.im| ≤ U := by
        simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        exact abs_le.mpr ⟨le_of_lt hv.1, hv.2⟩
      calc ‖(1 : ℂ) - z‖ + 2 ≤ 3 * U₀ := by linarith [htr, hzre_abs, hzim_abs, hU_hi, hU₀_ge_100T]
        _ ≤ U₀ * U₀ := by nlinarith [hU₀_ge_100T]
        _ = U₀ ^ (2 : ℕ) := by ring
    have hld_100T : ‖logDeriv riemannZeta z‖ ≤ 100 * T := by
      have hl1 : Real.log (‖(1 : ℂ) - z‖ + 2) ≤ 2 * Real.log U₀ := by
        have h := Real.log_le_log (by positivity) h1mz_le
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      have hl2 : Real.log U₀ = 12 * Real.log T := by rw [hU₀_def, Real.log_pow, Nat.cast_ofNat]
      have hlT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT_pos]
      linarith
    change ‖(-logDeriv riemannZeta z) * (Complex.exp ((z - s) * (Real.log x : ℂ)) / (z - s) ^ (2 : ℕ))‖ ≤ _
    rw [norm_mul, norm_neg, norm_div, Complex.norm_exp, norm_pow]
    have hre : ((z - s) * (Real.log x : ℂ)).re = (a_L - σ) * Real.log x := by
      simp [z, s, Complex.mul_re]
    rw [hre]
    have hexp_le : Real.exp ((a_L - σ) * Real.log x) ≤ (T ^ (20 : ℕ))⁻¹ := by
      have hprod_le : (a_L - σ) * Real.log x ≤ -20 * Real.log T := by
        have hneg : a_L - σ ≤ -40 * Real.log T := by linarith [haL_hi, hσ_gt]
        calc (a_L - σ) * Real.log x ≤ (-40 * Real.log T) * Real.log x :=
            mul_le_mul_of_nonneg_right hneg (by linarith)
          _ ≤ (-40 * Real.log T) * (1 / 2) :=
            mul_le_mul_of_nonpos_left hlogx_ge_half (by linarith)
          _ = -20 * Real.log T := by ring
      have hT20 : Real.exp (-20 * Real.log T) = (T ^ (20 : ℕ))⁻¹ := by
        rw [show -20 * Real.log T = -(((20 : ℕ) : ℝ) * Real.log T) by push_cast; ring,
          Real.exp_neg, Real.exp_nat_mul, Real.exp_log hT_pos]
      exact hT20 ▸ Real.exp_le_exp.mpr hprod_le
    have hden1 : (1 : ℝ) ≤ ‖z - s‖ ^ (2 : ℕ) := by
      refine one_le_pow₀ (le_trans ?_ (Complex.abs_re_le_norm (z - s)))
      have hre_zs : (z - s).re = a_L - σ := by simp [z, s]
      rw [hre_zs, abs_of_neg (by linarith)]; linarith
    exact mul_le_mul hld_100T (le_trans (div_le_self (le_of_lt (Real.exp_pos _)) hden1) hexp_le)
      (by positivity) (by positivity)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hp
  rw [show U - (-U) = 2 * U by ring, abs_of_pos (by linarith)] at hb
  have h2U_le : 2 * U ≤ 3 * (T ^ (12 : ℕ)) := by linarith [hU_hi, hU₀_ge_100T]
  calc
    ‖∫ v : ℝ in (-U)..U, F ((a_L : ℂ) + (v : ℂ) * Complex.I)‖
      ≤ ((100 * T) * (T ^ (20 : ℕ))⁻¹) * (3 * (T ^ (12 : ℕ))) :=
        le_trans hb (mul_le_mul_of_nonneg_left h2U_le (by positivity))
    _ = (300 * (T ^ (13 : ℕ))) / (T ^ (20 : ℕ)) := by rw [div_eq_mul_inv]; ring
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h300 : (300 : ℝ) ≤ T ^ (7 : ℕ) := by
          have h3_7 : (3 : ℝ) ^ (7 : ℕ) ≤ T ^ (7 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) (by linarith) 7
          linarith [show (300 : ℝ) ≤ (3 : ℝ) ^ (7 : ℕ) by norm_num]
        calc
          300 * T ^ (13 : ℕ) ≤ T ^ (7 : ℕ) * T ^ (13 : ℕ) :=
            mul_le_mul_of_nonneg_right h300 (by positivity)
          _ = T ^ (20 : ℕ) := by ring

/-- **Pointwise Contour Approximation (`zeta_contour_pointwise_approx`)**:
For `1/2 < σ ≤ 4` and `t ∈ [T - 1, 2 * T + 1]`, bounds `-(ζ'/ζ)'(s).re - (ζ'/ζ)(s).re * log x`
by the `⌊x⌋₊`-truncated Dirichlet polynomial plus the symmetric Hadamard `x^{1/2 - σ}` sum + `10`. -/
theorem zeta_contour_pointwise_approx (h_rh : RiemannZetaZerosOnLine)
    {T U x σ t : ℝ}
    (hT : Real.exp 2000 ≤ T)
    (hx2 : 2 ≤ x) (hxT2 : x ≤ T ^ (2 : ℕ))
    (hσ_gt : 1 / 2 < σ) (hσ_le : σ ≤ 4)
    (ht_lo : T - 1 ≤ t) (ht_hi : t ≤ 2 * T + 1)
    (hU_lo : T ^ (12 : ℕ) ≤ U) (hU_hi : U ≤ T ^ (12 : ℕ) + 1)
    (hnz_U : ∀ u ∈ Set.Icc (-1 : ℝ) 5, riemannZeta ((u : ℂ) + (U : ℂ) * Complex.I) ≠ 0)
    (hhor_U : ∀ u ∈ Set.Icc (-1 : ℝ) 5,
      ‖logDeriv riemannZeta ((u : ℂ) + (U : ℂ) * Complex.I)‖ ≤
        90000 * (Real.log (T ^ (12 : ℕ))) ^ (2 : ℕ)) :
    -(deriv (logDeriv riemannZeta) ((σ : ℂ) + (t : ℂ) * Complex.I)).re -
      (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re * Real.log x ≤
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
          Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ))) +
      (∑ ρ ∈ xiZeroSetSymm U,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          (x ^ (1 / 2 - σ) / ((σ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) + 10 := by
  have he2000 : (2000 : ℝ) < Real.exp 2000 := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hT_ge2000 : 2000 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hx_pos : 0 < x := by linarith
  have hU_ge : 5 * T ≤ U := by
    have : T * 5 ≤ T * (T ^ (11 : ℕ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hT_pos)
      have : (2000 : ℝ) ^ (11 : ℕ) ≤ T ^ (11 : ℕ) := pow_le_pow_left₀ (by norm_num) hT_ge2000 11
      linarith [show (5 : ℝ) ≤ (2000 : ℝ) ^ (11 : ℕ) by norm_num]
    linarith [show T * T ^ (11 : ℕ) = T ^ (12 : ℕ) by ring]
  have hU_pos : 0 < U := by linarith
  let K : ℕ := 20 * ⌈Real.log T⌉₊ + 2
  let a_L : ℝ := -(2 * (K : ℝ) + 1 / 2)
  have hK_hi : (K : ℝ) ≤ 22 * T := by
    dsimp only [K]; push_cast
    have hc : (⌈Real.log T⌉₊ : ℝ) ≤ Real.log T + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (Real.log_nonneg (by linarith)))
    have hlT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT_pos]
    linarith
  have haL_lt_m1 : a_L < -1 := by
    dsimp only [a_L, K]; push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ⌈Real.log T⌉₊]
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_ne1 : s ≠ 1 := fun h1 => by have := congrArg Complex.im h1; simp [s] at this; linarith
  have hzeta_s : riemannZeta s ≠ 0 := by
    intro h0
    have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩; have := congrArg Complex.im hn; simp [s] at this; linarith
    have hre := h_rh s h0 htriv hs_ne1
    simp [s] at hre; linarith
  let Z_triv : Finset ℂ := (Finset.range K).image (fun n : ℕ => -2 * ((n : ℂ) + 1))
  let Z_tot : Finset ℂ := xiZeroSetSymm U ∪ Z_triv
  have hdisj : Disjoint (xiZeroSetSymm U) Z_triv := by
    rw [Finset.disjoint_left]
    intro ρ hxi htr
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp htr
    unfold xiZeroSetSymm at hxi
    rcases Finset.mem_union.mp hxi with hp | hn
    · have him := (mem_zetaZeroSetIoc le_rfl).mp hp |>.2.1
      simp at him
    · obtain ⟨q, hq, hcq⟩ := Finset.mem_image.mp hn
      have him := (mem_zetaZeroSetIoc le_rfl).mp hq |>.2.1
      have h0 : (conj q).im = 0 := by rw [hcq]; simp
      simp at h0; linarith
  have hZ_zero : ∀ q ∈ Z_tot, riemannZeta q = 0 := by
    intro q hq
    rcases Finset.mem_union.mp hq with hxi | htr
    · unfold xiZeroSetSymm at hxi
      rcases Finset.mem_union.mp hxi with hp | hn
      · exact ((mem_zetaZeroSetIoc le_rfl).mp hp).1.1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
        rw [riemannZeta_conj_sh, ((mem_zetaZeroSetIoc le_rfl).mp hp).1.1, map_zero]
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp htr
      exact riemannZeta_neg_two_mul_nat_add_one n
  have hZ_in : ∀ q ∈ Z_tot, a_L < q.re ∧ q.re < 5 ∧ -U < q.im ∧ q.im < U := by
    intro q hq
    rcases Finset.mem_union.mp hq with hxi | htr
    · unfold xiZeroSetSymm at hxi
      rcases Finset.mem_union.mp hxi with hp | hn
      · obtain ⟨hnt, _, himU⟩ := (mem_zetaZeroSetIoc le_rfl).mp hp
        have hre := h_rh q hnt.1 hnt.2.1 hnt.2.2
        have him_ne : q.im ≠ U := fun heq => by
          have hc : q = (q.re : ℂ) + (U : ℂ) * Complex.I := by
            rw [← heq]; exact (Complex.re_add_im q).symm
          rw [hc] at hnt
          exact hnz_U q.re ⟨by linarith, by linarith⟩ hnt.1
        exact ⟨by linarith, by linarith, by linarith, lt_of_le_of_ne himU him_ne⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hnt, _, himU⟩ := (mem_zetaZeroSetIoc le_rfl).mp hp
        have hre := h_rh p hnt.1 hnt.2.1 hnt.2.2
        have him_ne : p.im ≠ U := fun heq => by
          have hc : p = (p.re : ℂ) + (U : ℂ) * Complex.I := by
            rw [← heq]; exact (Complex.re_add_im p).symm
          rw [hc] at hnt
          exact hnz_U p.re ⟨by linarith, by linarith⟩ hnt.1
        have hlt := lt_of_le_of_ne himU him_ne
        simp only [Complex.conj_re, Complex.conj_im]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨n, hnK, rfl⟩ := Finset.mem_image.mp htr
      have hn_lt : (n : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Finset.mem_range.mp hnK
      have haL_def : a_L = -(2 * (K : ℝ) + 1 / 2) := rfl
      have hre_q : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      have him_q : (-2 * ((n : ℂ) + 1)).im = 0 := by simp
      rw [hre_q, him_q]
      exact ⟨by rw [haL_def]; linarith [Nat.cast_nonneg (α := ℝ) n],
        by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith, by linarith⟩
  have hZ_all : ∀ w : ℂ, a_L ≤ w.re → w.re ≤ 5 → -U ≤ w.im → w.im ≤ U →
      riemannZeta₁ w = 0 → w ∈ Z_tot := by
    intro w hw_re_lo _ hw_im_lo hw_im_hi hz1_0
    have hw_ne1 : w ≠ 1 := fun h1 => by rw [h1] at hz1_0; simp at hz1_0
    have hzw0 : riemannZeta w = 0 := by rw [riemannZeta_eq_inv_sub_mul hw_ne1, hz1_0, mul_zero]
    by_cases htriv : ∃ n : ℕ, w = -2 * ((n : ℂ) + 1)
    · obtain ⟨n, rfl⟩ := htriv
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr ?_, rfl⟩)
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      have haL_def : a_L = -(2 * (K : ℝ) + 1 / 2) := rfl
      rw [hre, haL_def] at hw_re_lo
      have hlt_r : (n : ℝ) < (K : ℝ) := by linarith
      exact_mod_cast hlt_r
    · have hnt : IsNontrivialZetaZero w := ⟨hzw0, htriv, hw_ne1⟩
      have hxi0 : riemannXi w = 0 := riemannXi_eq_zero_iff_nontrivial.mpr hnt
      have habs := nontrivialZero_abs_im_gt_three_halves hnt
      refine Finset.mem_union_left _ ?_
      unfold xiZeroSetSymm
      rcases lt_trichotomy w.im 0 with hneg | h0 | hpos
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨conj w, ?_, Complex.conj_conj w⟩)
        have hxi_c : riemannXi (conj w) = 0 := by rw [riemannXi_conj, hxi0, map_zero]
        exact (mem_zetaZeroSetIoc le_rfl).mpr
          ⟨riemannXi_eq_zero_iff_nontrivial.mp hxi_c, by simp; linarith, by simp; linarith⟩
      · rw [h0] at habs; norm_num at habs
      · exact Finset.mem_union_left _ ((mem_zetaZeroSetIoc le_rfl).mpr ⟨hnt, hpos, hw_im_hi⟩)
  have hs_in : a_L < s.re ∧ s.re < 5 ∧ -U < s.im ∧ s.im < U := by
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hres := zeta_contour_residue_eq (L := Real.log x) (by linarith : a_L < 1) hU_pos
    hs_in hs_ne1 hzeta_s hZ_zero hZ_in hZ_all
  obtain ⟨hb_bot, hb_top⟩ := zeta_contour_horiz_edges_le hT hx2 hxT2 hσ_gt hσ_le
    ht_lo ht_hi hU_lo hU_hi hhor_U
  have hb_left := zeta_contour_left_edge_le (t := t) hT hx2 hσ_gt hU_lo hU_hi
  have hfejer := right_edge_fejer_dirichlet_le hT_ge2000 hx2 hxT2 hσ_gt hσ_le
    (by rw [abs_of_pos (by linarith)]; linarith : |t| ≤ 3 * T) hU_lo hU_hi
  let F : ℂ → ℂ := fun z => (-logDeriv riemannZeta z) *
    (Complex.exp ((z - s) * (Real.log x : ℂ)) / (z - s) ^ (2 : ℕ))
  let D_sum : ℂ := ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
    (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((n : ℂ) ^ s)) * ((Real.log (x / (n : ℝ)) : ℝ) : ℂ)
  let c_2pi : ℂ := (1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)
  have hc2pi_le1 : ‖c_2pi‖ ≤ 1 := by
    dsimp only [c_2pi]
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    exact div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity)
  change c_2pi * rectBoundaryIntegral F a_L 5 (-U) U = _ at hres
  unfold rectBoundaryIntegral at hres
  rw [Finset.sum_union hdisj] at hres
  -- Bound the `1 - s` pole term by `1`
  have hpole1_le : ‖Complex.exp (((1 : ℂ) - s) * (Real.log x : ℂ)) / ((1 : ℂ) - s) ^ (2 : ℕ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_exp, norm_pow]
    have hre : ((((1 : ℂ) - s) * (Real.log x : ℂ))).re = (1 - σ) * Real.log x := by
      simp [s, Complex.mul_re]
    rw [hre]
    have hexp_le : Real.exp ((1 - σ) * Real.log x) ≤ T := by
      have h1 : (1 - σ) * Real.log x ≤ (1 / 2) * Real.log (T ^ (2 : ℕ)) := by
        have hlx : Real.log x ≤ Real.log (T ^ (2 : ℕ)) := Real.log_le_log hx_pos hxT2
        calc (1 - σ) * Real.log x ≤ (1 / 2) * Real.log x :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by linarith))
          _ ≤ (1 / 2) * Real.log (T ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left hlx (by norm_num)
      rw [Real.log_pow, Nat.cast_ofNat, show (1 / 2 : ℝ) * (2 * Real.log T) = Real.log T by ring] at h1
      exact (Real.exp_log hT_pos) ▸ Real.exp_le_exp.mpr h1
    have hden_ge : (T / 2) ^ (2 : ℕ) ≤ ‖(1 : ℂ) - s‖ ^ (2 : ℕ) := by
      refine pow_le_pow_left₀ (by linarith) (le_trans ?_ (Complex.abs_im_le_norm _)) 2
      have him : ((1 : ℂ) - s).im = -t := by simp [s]
      rw [him, abs_neg, abs_of_pos (by linarith)]; linarith
    calc
      Real.exp ((1 - σ) * Real.log x) / (‖(1 : ℂ) - s‖ ^ (2 : ℕ))
        ≤ T / ((T / 2) ^ (2 : ℕ)) := div_le_div₀ (le_of_lt hT_pos) hexp_le (by positivity) hden_ge
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith
  -- Bound the trivial-zero sum over `Z_triv` by `1`
  have htriv_sum_le : ‖∑ q ∈ Z_triv, (analyticOrderNatAt riemannZeta₁ q : ℂ) *
      (Complex.exp ((q - s) * (Real.log x : ℂ)) / (q - s) ^ (2 : ℕ))‖ ≤ 1 := by
    have hpt : ∀ q ∈ Z_triv, ‖(analyticOrderNatAt riemannZeta₁ q : ℂ) *
        (Complex.exp ((q - s) * (Real.log x : ℂ)) / (q - s) ^ (2 : ℕ))‖ ≤ 4 / (T ^ (2 : ℕ)) := by
      intro q hq
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hq
      rw [norm_mul, Complex.norm_natCast, norm_div, Complex.norm_exp, norm_pow]
      have hord : (analyticOrderNatAt riemannZeta₁ (-2 * ((n : ℂ) + 1)) : ℝ) ≤ 1 :=
        by exact_mod_cast trivial_zero_order_le_one n
      have hre : (((-2 * ((n : ℂ) + 1) - s) * (Real.log x : ℂ))).re =
          (-2 * ((n : ℝ) + 1) - σ) * Real.log x := by simp [s, Complex.mul_re]
      rw [hre]
      have hexp_le1 : Real.exp ((-2 * ((n : ℝ) + 1) - σ) * Real.log x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Real.log_nonneg (by linarith)))
      have hden_ge : (T / 2) ^ (2 : ℕ) ≤ ‖-2 * ((n : ℂ) + 1) - s‖ ^ (2 : ℕ) := by
        refine pow_le_pow_left₀ (by linarith) (le_trans ?_ (Complex.abs_im_le_norm _)) 2
        have him : (-2 * ((n : ℂ) + 1) - s).im = -t := by simp [s]
        rw [him, abs_neg, abs_of_pos (by linarith)]; linarith
      have hfrac : Real.exp ((-2 * ((n : ℝ) + 1) - σ) * Real.log x) /
          (‖-2 * ((n : ℂ) + 1) - s‖ ^ (2 : ℕ)) ≤ 4 / (T ^ (2 : ℕ)) := by
        calc Real.exp ((-2 * ((n : ℝ) + 1) - σ) * Real.log x) / (‖-2 * ((n : ℂ) + 1) - s‖ ^ (2 : ℕ))
          ≤ 1 / ((T / 2) ^ (2 : ℕ)) := div_le_div₀ zero_le_one hexp_le1 (by positivity) hden_ge
          _ = 4 / (T ^ (2 : ℕ)) := by ring
      exact le_trans (mul_le_mul hord hfrac (by positivity) zero_le_one) (by linarith)
    have hcard_le : (Z_triv.card : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_trans Finset.card_image_le (by simp)
    calc
      ‖∑ q ∈ Z_triv, (analyticOrderNatAt riemannZeta₁ q : ℂ) *
          (Complex.exp ((q - s) * (Real.log x : ℂ)) / (q - s) ^ (2 : ℕ))‖
        ≤ ∑ q ∈ Z_triv, (4 / (T ^ (2 : ℕ))) :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum hpt)
      _ = (Z_triv.card : ℝ) * (4 / (T ^ (2 : ℕ))) := by simp
      _ ≤ (22 * T) * (4 / (T ^ (2 : ℕ))) :=
          mul_le_mul_of_nonneg_right (le_trans hcard_le hK_hi) (by positivity)
      _ = 88 / T := by field_simp [ne_of_gt hT_pos]; ring
      _ ≤ 1 := (div_le_one hT_pos).mpr (by linarith)
  -- Bound the nontrivial-zero sum over `xiZeroSetSymm U`
  have hxi_sum_re : (∑ ρ ∈ xiZeroSetSymm U, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
      (Complex.exp ((ρ - s) * (Real.log x : ℂ)) / (ρ - s) ^ (2 : ℕ))).re ≤
      ∑ ρ ∈ xiZeroSetSymm U, (analyticOrderNatAt riemannXi ρ : ℝ) *
        (x ^ (1 / 2 - σ) / ((σ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ))) := by
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have hρ_re : ρ.re = 1 / 2 := by
      unfold xiZeroSetSymm at hρ
      rcases Finset.mem_union.mp hρ with hp | hn
      · obtain ⟨hnt, _, _⟩ := (mem_zetaZeroSetIoc le_rfl).mp hp
        exact h_rh ρ hnt.1 hnt.2.1 hnt.2.2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hnt, _, _⟩ := (mem_zetaZeroSetIoc le_rfl).mp hp
        simpa using h_rh p hnt.1 hnt.2.1 hnt.2.2
    have hρ_ne1 : ρ ≠ 1 := fun h1 => by rw [h1] at hρ_re; norm_num at hρ_re
    have hord_eq : analyticOrderNatAt riemannZeta₁ ρ = analyticOrderNatAt riemannXi ρ := by
      rw [analyticOrderNatAt_riemannZeta₁_eq_sh hρ_ne1,
        analyticOrderNatAt_riemannXi_eq_zetaZeroMult (by linarith) hρ_ne1]
    rw [hord_eq]
    refine le_trans (Complex.re_le_norm _) ?_
    rw [norm_mul, Complex.norm_natCast, norm_div, Complex.norm_exp, norm_pow]
    have hre : (((ρ - s) * (Real.log x : ℂ))).re = (1 / 2 - σ) * Real.log x := by
      simp [s, hρ_re, Complex.mul_re]
    have hexp_eq : Real.exp ((1 / 2 - σ) * Real.log x) = x ^ (1 / 2 - σ) := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
    have hden_eq : ‖ρ - s‖ ^ (2 : ℕ) = (σ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hr : (ρ - s).re = 1 / 2 - σ := by simp [s, hρ_re]
      have hi : (ρ - s).im = ρ.im - t := by simp [s]
      rw [hr, hi]; ring
    rw [hre, hexp_eq, hden_eq]
  -- Assemble real parts!
  let I_bot := ∫ u : ℝ in a_L..5, F ((u : ℂ) + ((-U : ℝ) : ℂ) * Complex.I)
  let I_top := ∫ u : ℝ in a_L..5, F ((u : ℂ) + (U : ℂ) * Complex.I)
  let I_right := Complex.I * ∫ v : ℝ in (-U)..U, F ((5 : ℂ) + (v : ℂ) * Complex.I)
  let I_left := Complex.I * ∫ v : ℝ in (-U)..U, F ((a_L : ℂ) + (v : ℂ) * Complex.I)
  change c_2pi * (I_bot - I_top + I_right - I_left) = _ at hres
  change ‖c_2pi * I_right - D_sum‖ ≤ 1 at hfejer
  let rem_c : ℂ := (c_2pi * I_right - D_sum) + c_2pi * (I_bot - I_top - I_left) -
    Complex.exp (((1 : ℂ) - s) * (Real.log x : ℂ)) / ((1 : ℂ) - s) ^ (2 : ℕ) +
    ∑ q ∈ Z_triv, (analyticOrderNatAt riemannZeta₁ q : ℂ) *
      (Complex.exp ((q - s) * (Real.log x : ℂ)) / (q - s) ^ (2 : ℕ))
  have hisolate : -deriv (logDeriv riemannZeta) s - logDeriv riemannZeta s * (Real.log x : ℂ) =
      D_sum + (∑ ρ ∈ xiZeroSetSymm U, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
        (Complex.exp ((ρ - s) * (Real.log x : ℂ)) / (ρ - s) ^ (2 : ℕ))) + rem_c := by
    dsimp only [rem_c]; linear_combination -hres
  have hlhs_re : (-deriv (logDeriv riemannZeta) s - logDeriv riemannZeta s * (Real.log x : ℂ)).re =
      -(deriv (logDeriv riemannZeta) s).re - (logDeriv riemannZeta s).re * Real.log x := by
    simp [Complex.mul_re]
  have hrhs_re : (D_sum + (∑ ρ ∈ xiZeroSetSymm U, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
      (Complex.exp ((ρ - s) * (Real.log x : ℂ)) / (ρ - s) ^ (2 : ℕ))) + rem_c).re =
      D_sum.re + (∑ ρ ∈ xiZeroSetSymm U, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
        (Complex.exp ((ρ - s) * (Real.log x : ℂ)) / (ρ - s) ^ (2 : ℕ))).re + rem_c.re := by
    simp only [Complex.add_re]
  have hre_eq : -(deriv (logDeriv riemannZeta) s).re - (logDeriv riemannZeta s).re * Real.log x =
      D_sum.re + (∑ ρ ∈ xiZeroSetSymm U, (analyticOrderNatAt riemannZeta₁ ρ : ℂ) *
        (Complex.exp ((ρ - s) * (Real.log x : ℂ)) / (ρ - s) ^ (2 : ℕ))).re + rem_c.re := by
    rw [← hlhs_re, ← hrhs_re, hisolate]
  have hD_re : D_sum.re = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
      ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
        Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ)) :=
    re_dirichlet_log_sum_eq x σ t
  have h3edges : ‖c_2pi * (I_bot - I_top - I_left)‖ ≤ 3 := by
    rw [norm_mul]
    have t1 := norm_sub_le (I_bot - I_top) I_left
    have t2 := norm_sub_le I_bot I_top
    calc ‖c_2pi‖ * ‖I_bot - I_top - I_left‖
      ≤ 1 * 3 := mul_le_mul hc2pi_le1 (by linarith [hb_bot, hb_top, hb_left]) (norm_nonneg _) zero_le_one
      _ = 3 := one_mul 3
  have herr_re : rem_c.re ≤ 6 := by
    refine le_trans (Complex.re_le_norm _) ?_
    dsimp only [rem_c]
    have t1 := norm_add_le
      ((c_2pi * I_right - D_sum) + c_2pi * (I_bot - I_top - I_left) -
        Complex.exp (((1 : ℂ) - s) * (Real.log x : ℂ)) / ((1 : ℂ) - s) ^ (2 : ℕ))
      (∑ q ∈ Z_triv, (analyticOrderNatAt riemannZeta₁ q : ℂ) *
        (Complex.exp ((q - s) * (Real.log x : ℂ)) / (q - s) ^ (2 : ℕ)))
    have t2 := norm_sub_le
      ((c_2pi * I_right - D_sum) + c_2pi * (I_bot - I_top - I_left))
      (Complex.exp (((1 : ℂ) - s) * (Real.log x : ℂ)) / ((1 : ℂ) - s) ^ (2 : ℕ))
    have t3 := norm_add_le (c_2pi * I_right - D_sum) (c_2pi * (I_bot - I_top - I_left))
    linarith [hfejer, h3edges, hpole1_le, htriv_sum_le]
  change -(deriv (logDeriv riemannZeta) s).re - (logDeriv riemannZeta s).re * Real.log x ≤ _
  linarith [hre_eq, hD_re, hxi_sum_re, herr_re]

/-! ## Part 6: Master `log ‖ζ(σ₀ + i t)‖` Bound, Soundararajan Lemma 1, & Harper Shifted Inputs -/

/-- Uniform horizontal endpoint bound `|Real.log ‖riemannZeta (4 + i t)‖| ≤ 1` for all `t : ℝ`. -/
lemma log_norm_zeta_four_le (t : ℝ) :
    |Real.log ‖riemannZeta ((4 : ℂ) + (t : ℂ) * Complex.I)‖| ≤ 1 := by
  let s : ℂ := (4 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : 1 < s.re := by simp [s]
  have hs_sum : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) := by
    have h0 : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s) :=
      Complex.summable_one_div_nat_cpow.mpr hs_re
    refine ((summable_nat_add_iff 1).mpr h0).congr fun n => ?_
    push_cast; rfl
  have hzeta_sub : riemannZeta s - 1 = ∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s := by
    have h1 := zeta_eq_tsum_one_div_nat_add_one_cpow hs_re
    rw [hs_sum.tsum_eq_zero_add] at h1
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one] at h1
    linear_combination h1
  let b : ℕ → ℝ := fun n => (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))
  have hb_nn : ∀ n : ℕ, 0 ≤ b n := fun n => by
    dsimp only [b]
    refine mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have hb_hasSum : HasSum b (1 / 2 : ℝ) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hb_nn]
    have htele : ∀ N : ℕ, ∑ k ∈ Finset.range N, b k =
        (1 / 2 : ℝ) * (1 - 1 / ((N + 1 : ℕ) : ℝ)) := by
      intro N
      induction N with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [b]; push_cast; ring
    simp_rw [htele]
    have ht0 : Filter.Tendsto (fun N : ℕ => 1 / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
        fun N => by simp [one_div]
    have hc1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
    have hlim : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) * (1 - 1 / ((N + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds ((1 / 2 : ℝ) * (1 - 0))) := (hc1.sub ht0).const_mul (1 / 2 : ℝ)
    simpa using hlim
  have hterm_le : ∀ n : ℕ, ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ b n := by
    intro n
    have hc : (((n + 1 : ℕ) : ℂ) + 1) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [hc, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hs4 : s.re = (4 : ℝ) := by simp [s]
    rw [hs4, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hbn : b n = 1 / (2 * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
      dsimp only [b]
      have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]
      push_cast; ring
    rw [hbn]
    refine one_div_le_one_div_of_le (by positivity) ?_
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm1 : (1 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast Nat.succ_pos n
    have hm2 : ((n + 2 : ℕ) : ℝ) = m + 1 := by dsimp only [m]; push_cast; ring
    rw [hm2]
    have hsq1 : 2 * m ≤ (m + 1) ^ (2 : ℕ) := by nlinarith
    have hsq2 : m + 1 ≤ (m + 1) ^ (2 : ℕ) := by nlinarith
    calc 2 * m * (m + 1) ≤ ((m + 1) ^ (2 : ℕ)) * ((m + 1) ^ (2 : ℕ)) :=
        mul_le_mul hsq1 hsq2 (by linarith) (by positivity)
      _ = (m + 1) ^ (4 : ℕ) := by ring
  have hsum_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hb_hasSum.summable
  have hdiff_le : ‖riemannZeta s - 1‖ ≤ 1 / 2 := by
    rw [hzeta_sub]
    exact le_trans (norm_tsum_le_tsum_norm hsum_norm)
      (le_trans (hsum_norm.tsum_le_tsum hterm_le hb_hasSum.summable) (le_of_eq hb_hasSum.tsum_eq))
  have hlo : (1 / 2 : ℝ) ≤ ‖riemannZeta s‖ := by
    have h1 := norm_add_le (riemannZeta s - 1) (-(riemannZeta s))
    have h2 : (riemannZeta s - 1) + (-(riemannZeta s)) = -1 := by ring
    rw [h2, norm_neg, norm_one, norm_neg] at h1
    linarith
  have hhi : ‖riemannZeta s‖ ≤ 3 / 2 := by
    have h1 := norm_add_le (riemannZeta s - 1) (1 : ℂ)
    have h2 : (riemannZeta s - 1) + 1 = riemannZeta s := by ring
    rw [h2, norm_one] at h1
    linarith
  have hem1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact le_of_lt (inv_strictAnti₀ zero_lt_two Real.exp_one_gt_two)
  have he1 : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_two]
  have hlog_lo : -1 ≤ Real.log ‖riemannZeta s‖ := by
    have h := Real.log_le_log (Real.exp_pos (-1)) (le_trans hem1 hlo)
    rwa [Real.log_exp] at h
  have hlog_hi : Real.log ‖riemannZeta s‖ ≤ 1 := by
    have h := Real.log_le_log (by linarith) (le_trans hhi he1)
    rwa [Real.log_exp] at h
  exact abs_le.mpr ⟨hlog_lo, hlog_hi⟩

/-- Pointwise bound on `-(logDeriv riemannZeta (σ + i t)).re` for `σ ∈ (1/2, 4]` and `t ∈ [T - 1, 2T + 1]`. -/
private lemma re_neg_logDeriv_zeta_pt_le (h_rh : RiemannZetaZerosOnLine)
    {T U σ t : ℝ}
    (hT : Real.exp 2000 ≤ T)
    (hσ_gt : 1 / 2 < σ) (hσ_le : σ ≤ 4)
    (ht_lo : T - 1 ≤ t) (ht_hi : t ≤ 2 * T + 1)
    (hU_lo : T ^ (12 : ℕ) ≤ U) (hU_hi : U ≤ T ^ (12 : ℕ) + 1)
    (hnz_U : ∀ u ∈ Set.Icc (-1 : ℝ) 5, riemannZeta ((u : ℂ) + (U : ℂ) * Complex.I) ≠ 0)
    (hhor_U : ∀ u ∈ Set.Icc (-1 : ℝ) 5,
      ‖logDeriv riemannZeta ((u : ℂ) + (U : ℂ) * Complex.I)‖ ≤
        90000 * (Real.log (T ^ (12 : ℕ))) ^ (2 : ℕ)) :
    -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
      ((1 / 2 : ℝ) * Real.log T + 14) -
        ∑ ρ ∈ xiZeroSetSymm U,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ))) := by
  have he2000 : (2000 : ℝ) < Real.exp 2000 := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hT_ge2000 : 2000 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  let U₀ : ℝ := T ^ (12 : ℕ)
  have hU₀_ge : 2 * t + 20 ≤ U₀ := by
    dsimp only [U₀]
    have hT6 : 6 * T ≤ T ^ (12 : ℕ) := by
      have : T * 6 ≤ T * (T ^ (11 : ℕ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hT_pos)
        have h2_11 : (2 : ℝ) ^ (11 : ℕ) ≤ T ^ (11 : ℕ) :=
          pow_le_pow_left₀ zero_le_two (by linarith) 11
        linarith [show (6 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) by norm_num]
      linarith [show T * T ^ (11 : ℕ) = T ^ (12 : ℕ) by ring]
    linarith
  have herr_le1 : 50000000 * (Real.log U₀) ^ (2 : ℕ) / U₀ ≤ 1 := by
    dsimp only [U₀]
    rw [Real.log_pow, Nat.cast_ofNat, div_le_one (by positivity)]
    have hlog_le_T : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT_pos]
    have hT10 : 7200000000 ≤ T ^ (10 : ℕ) := by
      have h10 : (10 : ℝ) ^ (10 : ℕ) ≤ T ^ (10 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 10
      linarith [show (7200000000 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ) by norm_num]
    have hsq : (12 * Real.log T) ^ (2 : ℕ) ≤ 144 * (T ^ (2 : ℕ)) := by
      have : (Real.log T) ^ (2 : ℕ) ≤ T ^ (2 : ℕ) :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le_T 2
      linarith
    calc
      50000000 * (12 * Real.log T) ^ (2 : ℕ)
        ≤ 50000000 * (144 * T ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = 7200000000 * T ^ (2 : ℕ) := by ring
      _ ≤ T ^ (10 : ℕ) * T ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hT10 (by positivity)
      _ = T ^ (12 : ℕ) := by ring
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs1 : s ≠ 1 := fun h1 => by have := congrArg Complex.im h1; simp [s] at this; linarith
  have hzeta_nz : riemannZeta s ≠ 0 := by
    intro h0
    have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩; have := congrArg Complex.im hn; simp [s] at this; linarith
    have hre := h_rh s h0 htriv hs1
    simp [s] at hre; linarith
  have hxi_eq := congrArg Complex.re
    (logDeriv_riemannXi_eq (s := s) (by simp [s]; linarith) hs1 hzeta_nz)
  simp only [Complex.add_re, Complex.sub_re] at hxi_eq
  have hap := re_logDeriv_riemannXi_approx h_rh hσ_gt hσ_le
    (by linarith : 20 ≤ t) hU₀_ge hU_lo hU_hi hnz_U hhor_U
  have hxi_lo : (∑ ρ ∈ xiZeroSetSymm U,
      (analyticOrderNatAt riemannXi ρ : ℝ) *
        ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) - 1 ≤
      (logDeriv riemannXi s).re := by
    have h1 := (abs_le.mp hap).1
    linarith [herr_le1]
  have hs_im : s.im = t := by simp [s]
  have hs2_im : |(s / 2).im| = t / 2 := by
    rw [Complex.div_ofNat_im, hs_im, abs_of_pos (by linarith : 0 < t / 2)]
  have hdig_re : ((1 / 2 : ℂ) * Complex.digamma (s / 2)).re ≤ (1 / 2 : ℝ) * Real.log T + 9 := by
    have hd := norm_digamma_sub_log_le (z := s / 2)
      (by simp [s]; linarith) (by simp [s]; linarith) (by rw [hs2_im]; linarith)
    have hre_le : (Complex.digamma (s / 2) - (Real.log |(s / 2).im| : ℂ)).re ≤ 15 :=
      le_trans (Complex.re_le_norm _) hd
    simp only [Complex.sub_re, Complex.ofReal_re] at hre_le
    rw [hs2_im] at hre_le
    have hlog_t2 : Real.log (t / 2) ≤ Real.log T + 1 := by
      have hle : t / 2 ≤ 2 * T := by linarith
      have hl := Real.log_le_log (by linarith) hle
      rw [Real.log_mul two_ne_zero (ne_of_gt hT_pos)] at hl
      linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have hmul_re : ((1 / 2 : ℂ) * Complex.digamma (s / 2)).re =
        (1 / 2 : ℝ) * (Complex.digamma (s / 2)).re := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    rw [hmul_re]; linarith
  have h1s : ((1 : ℂ) / s).re ≤ 1 := by
    refine le_trans (Complex.re_le_norm _) ?_
    rw [norm_div, norm_one]
    have : (1 : ℝ) ≤ ‖s‖ := le_trans (by rw [hs_im, abs_of_pos (by linarith)]; linarith)
      (Complex.abs_im_le_norm s)
    exact (one_div_le_one_div_of_le zero_lt_one this).trans (by norm_num)
  have h1s1 : ((1 : ℂ) / (s - 1)).re ≤ 1 := by
    refine le_trans (Complex.re_le_norm _) ?_
    rw [norm_div, norm_one]
    have hs1_im : |(s - 1).im| = t := by
      rw [Complex.sub_im, Complex.one_im, sub_zero, hs_im, abs_of_pos (by linarith)]
    have : (1 : ℝ) ≤ ‖s - 1‖ := le_trans (by rw [hs1_im]; linarith) (Complex.abs_im_le_norm (s - 1))
    exact (one_div_le_one_div_of_le zero_lt_one this).trans (by norm_num)
  have hpi_nn : 0 ≤ ((1 / 2 : ℂ) * (Real.log Real.pi : ℂ)).re := by
    have : ((1 / 2 : ℂ) * (Real.log Real.pi : ℂ)).re = (1 / 2 : ℝ) * Real.log Real.pi := by simp
    rw [this]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Real.two_le_pi]))
  linarith [hxi_eq, hxi_lo, hdig_re, h1s, h1s1, hpi_nn]

/-- Horizontal integral of the Dirichlet polynomial over `σ ∈ [σ₀, 4]` divided by `Real.log x`. -/
private lemma dirichlet_log_integral_le {x σ₀ t : ℝ}
    (hx2 : 2 ≤ x) (_hσ₀_le : σ₀ ≤ 4) :
    (1 / Real.log x) *
      (∫ σ : ℝ in σ₀..4,
        ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
            Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ))) ≤
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) / (((n : ℝ) ^ σ₀) * Real.log (n : ℝ))) *
          (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (t * Real.log (n : ℝ))) + 1 := by
  have hx_gt1 : 1 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hc_term : ∀ n ∈ Finset.Icc 2 ⌊x⌋₊,
      ContinuousOn (fun σ : ℝ =>
        ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
          Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ))) (Set.uIcc σ₀ 4) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two (Finset.mem_Icc.mp hn).1)
    have hrw : (fun σ : ℝ =>
        ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
          Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ))) =
        (fun σ : ℝ => ((ArithmeticFunction.vonMangoldt n : ℝ) *
          Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ))) *
          Real.exp (-σ * Real.log (n : ℝ))) := by
      ext σ
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) σ, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
      ring
    rw [hrw]
    exact continuousOn_const.mul
      ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn)
  rw [integral_sum_finset_real_sh (Finset.Icc 2 ⌊x⌋₊) hc_term, Finset.mul_sum]
  have hpt : ∀ n ∈ Finset.Icc 2 ⌊x⌋₊,
      (1 / Real.log x) *
        (∫ σ : ℝ in σ₀..4,
          ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
            Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ))) ≤
      ((ArithmeticFunction.vonMangoldt n : ℝ) / (((n : ℝ) ^ σ₀) * Real.log (n : ℝ))) *
        (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (t * Real.log (n : ℝ)) +
      1 / ((n : ℝ) ^ (2 : ℕ)) := by
    intro n hn
    obtain ⟨hn2, hn_fl⟩ := Finset.mem_Icc.mp hn
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hn2)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn_gt1
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff (le_of_lt hx_pos)).mp hn_fl
    let C_n : ℝ := (ArithmeticFunction.vonMangoldt n : ℝ) *
      Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ))
    have hint_eq : (∫ σ : ℝ in σ₀..4,
        ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
          Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ))) =
        C_n * ((1 / ((n : ℝ) ^ σ₀) - 1 / ((n : ℝ) ^ (4 : ℝ))) / Real.log (n : ℝ)) := by
      have hfn : (fun σ : ℝ =>
          ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
            Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ))) =
          (fun σ : ℝ => C_n * Real.exp (-σ * Real.log (n : ℝ))) := by
        ext σ
        dsimp only [C_n]
        rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) σ, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
        ring
      rw [hfn, intervalIntegral.integral_const_mul]
      congr 1
      have hd : ∀ σ ∈ Set.uIcc σ₀ 4,
          HasDerivAt (fun u : ℝ => -Real.exp (-u * Real.log (n : ℝ)) / Real.log (n : ℝ))
            (Real.exp (-σ * Real.log (n : ℝ))) σ := by
        intro σ _
        have hlin : HasDerivAt (fun u : ℝ => -u * Real.log (n : ℝ)) (-Real.log (n : ℝ)) σ :=
          (((hasDerivAt_id σ).neg).mul_const (Real.log (n : ℝ))).congr_deriv (by ring)
        refine ((hlin.exp.neg).div_const (Real.log (n : ℝ))).congr_deriv ?_
        have hne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlogn_pos
        generalize Real.exp (-σ * Real.log (n : ℝ)) = ev
        field_simp [hne]
      have hc_e : Continuous (fun σ : ℝ => Real.exp (-σ * Real.log (n : ℝ))) :=
        Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_e.intervalIntegrable (μ := volume) σ₀ 4)]
      have hrp : ∀ u : ℝ, Real.exp (-u * Real.log (n : ℝ)) = 1 / ((n : ℝ) ^ u) := fun u => by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) u,
          show -u * Real.log (n : ℝ) = -(u * Real.log (n : ℝ)) by ring, Real.exp_neg, one_div]
      rw [hrp 4, hrp σ₀]; ring
    rw [hint_eq]
    have hsplit : (1 / Real.log x) * (C_n * ((1 / ((n : ℝ) ^ σ₀) - 1 / ((n : ℝ) ^ (4 : ℝ))) / Real.log (n : ℝ))) =
        ((ArithmeticFunction.vonMangoldt n : ℝ) / (((n : ℝ) ^ σ₀) * Real.log (n : ℝ))) *
          (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (t * Real.log (n : ℝ)) -
        ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
          (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (t * Real.log (n : ℝ)) *
          (1 / ((n : ℝ) ^ (4 : ℝ))) := by
      dsimp only [C_n]; ring
    rw [hsplit]
    have htail_le : -(((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
        (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (t * Real.log (n : ℝ)) *
        (1 / ((n : ℝ) ^ (4 : ℝ)))) ≤ 1 / ((n : ℝ) ^ (2 : ℕ)) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_neg, abs_mul, abs_mul, abs_mul]
      have hb1 : |(ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_of_lt hlogn_pos))]
        exact (div_le_one hlogn_pos).mpr ArithmeticFunction.vonMangoldt_le_log
      have hb2 : |Real.log (x / (n : ℝ)) / Real.log x| ≤ 1 := by
        have hnn : 0 ≤ Real.log (x / (n : ℝ)) := Real.log_nonneg ((one_le_div hn_pos).mpr hnx)
        rw [abs_of_nonneg (div_nonneg hnn (le_of_lt hlogx_pos)), div_le_one hlogx_pos,
          Real.log_div (ne_of_gt hx_pos) (ne_of_gt hn_pos)]
        linarith
      have hb3 : |Real.cos (t * Real.log (n : ℝ))| ≤ 1 := Real.abs_cos_le_one _
      have hb4 : |1 / ((n : ℝ) ^ (4 : ℝ))| ≤ 1 / ((n : ℝ) ^ (2 : ℕ)) := by
        rw [abs_of_nonneg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (le_of_lt hn_gt1) (by decide : 2 ≤ 4))
      have hm12 : |(ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)| *
          |Real.log (x / (n : ℝ)) / Real.log x| ≤ 1 := by
        nlinarith [abs_nonneg ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)),
          abs_nonneg (Real.log (x / (n : ℝ)) / Real.log x)]
      have hm123 : |(ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)| *
          |Real.log (x / (n : ℝ)) / Real.log x| * |Real.cos (t * Real.log (n : ℝ))| ≤ 1 := by
        nlinarith [abs_nonneg (Real.cos (t * Real.log (n : ℝ))),
          mul_nonneg (abs_nonneg ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)))
            (abs_nonneg (Real.log (x / (n : ℝ)) / Real.log x))]
      calc
        |(ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)| *
            |Real.log (x / (n : ℝ)) / Real.log x| * |Real.cos (t * Real.log (n : ℝ))| *
            |1 / ((n : ℝ) ^ (4 : ℝ))|
          ≤ 1 * (1 / ((n : ℝ) ^ (2 : ℕ))) :=
            mul_le_mul hm123 hb4 (abs_nonneg _) zero_le_one
        _ = 1 / ((n : ℝ) ^ (2 : ℕ)) := one_mul _
    linarith
  calc
    ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        (1 / Real.log x) *
          (∫ σ : ℝ in σ₀..4,
            ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
              Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ)))
      ≤ ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (((ArithmeticFunction.vonMangoldt n : ℝ) / (((n : ℝ) ^ σ₀) * Real.log (n : ℝ))) *
            (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (t * Real.log (n : ℝ)) +
          1 / ((n : ℝ) ^ (2 : ℕ))) := Finset.sum_le_sum hpt
    _ = (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) / (((n : ℝ) ^ σ₀) * Real.log (n : ℝ))) *
            (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (t * Real.log (n : ℝ))) +
        ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, (1 / ((n : ℝ) ^ (2 : ℕ))) := Finset.sum_add_distrib
    _ ≤ _ + 1 := add_le_add le_rfl (sum_inv_sq_le_one ⌊x⌋₊)

/-- **Unified Master `log ‖ζ(σ₀ + i t)‖` Bound (`master_log_norm_zeta_le`)**:
Powers both Soundararajan's Lemma 1 (`σ₀ = 1/2 + (log x)⁻¹`, `t = γ`) and Harper's shifted bound
(`σ₀ = 1/2 + (log x)⁻¹ + α.re`, `t = γ + α.im`). -/
theorem master_log_norm_zeta_le (h_rh : RiemannZetaZerosOnLine)
    {T U x σ₀ t : ℝ}
    (hT : Real.exp 2000 ≤ T)
    (hx2 : 2 ≤ x) (hxT2 : x ≤ T ^ (2 : ℕ))
    (hσ₀_lo : 1 / 2 + (Real.log x)⁻¹ ≤ σ₀) (hσ₀_hi : σ₀ ≤ 3)
    (ht_lo : T - 1 ≤ t) (ht_hi : t ≤ 2 * T + 1)
    (hU_lo : T ^ (12 : ℕ) ≤ U) (hU_hi : U ≤ T ^ (12 : ℕ) + 1)
    (hnz_U : ∀ u ∈ Set.Icc (-1 : ℝ) 5, riemannZeta ((u : ℂ) + (U : ℂ) * Complex.I) ≠ 0)
    (hhor_U : ∀ u ∈ Set.Icc (-1 : ℝ) 5,
      ‖logDeriv riemannZeta ((u : ℂ) + (U : ℂ) * Complex.I)‖ ≤
        90000 * (Real.log (T ^ (12 : ℕ))) ^ (2 : ℕ)) :
    Real.log ‖riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) / (((n : ℝ) ^ σ₀) * Real.log (n : ℝ))) *
          (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (t * Real.log (n : ℝ))) +
      (Real.exp (-1 : ℝ) - 1) * (1 / Real.log x) *
        (∑ ρ ∈ xiZeroSetSymm U,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) +
      (1 / 2 : ℝ) * (Real.log T / Real.log x) + 150 := by
  have he2000 : (2000 : ℝ) < Real.exp 2000 := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hT_ge2000 : 2000 ≤ T := by linarith
  have hx_gt1 : 1 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hinv_logx_le2 : (Real.log x)⁻¹ ≤ 2 := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := div_one_add_le_log_one_add (u := 1) zero_le_one
      norm_num at h; exact h
    have hl : (1 / 2 : ℝ) ≤ Real.log x := le_trans h2 (Real.log_le_log zero_lt_two hx2)
    have hd := one_div_le_one_div_of_le (by norm_num) hl
    norm_num at hd; exact hd
  have hσ₀_gt : 1 / 2 < σ₀ := lt_of_lt_of_le (by linarith [inv_pos.mpr hlogx_pos]) hσ₀_lo
  have hσ₀_le4 : σ₀ ≤ 4 := by linarith
  let S_zero : ℝ := ∑ ρ ∈ xiZeroSetSymm U,
    (analyticOrderNatAt riemannXi ρ : ℝ) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ))
  have hS_zero_nn : 0 ≤ S_zero := Finset.sum_nonneg fun _ _ =>
    div_nonneg (Nat.cast_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  -- 1. Pointwise inequality on `σ ∈ [σ₀, 4]`
  let lhs_fn : ℝ → ℝ := fun σ =>
    -(deriv (logDeriv riemannZeta) ((σ : ℂ) + (t : ℂ) * Complex.I)).re -
      (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re * Real.log x
  let rhs_fn : ℝ → ℝ := fun σ =>
    (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
      ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
        Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ))) +
    S_zero * (x ^ (1 / 2 - σ)) + 10
  have hpt_le : ∀ σ ∈ Set.Icc σ₀ 4, lhs_fn σ ≤ rhs_fn σ := by
    intro σ hσ
    have hσ_gt_half : 1 / 2 < σ := lt_of_lt_of_le hσ₀_gt hσ.1
    have hc := zeta_contour_pointwise_approx h_rh hT hx2 hxT2 hσ_gt_half hσ.2
      ht_lo ht_hi hU_lo hU_hi hnz_U hhor_U
    have hzero_mono : (∑ ρ ∈ xiZeroSetSymm U,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          (x ^ (1 / 2 - σ) / ((σ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) ≤
        S_zero * (x ^ (1 / 2 - σ)) := by
      dsimp only [S_zero]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ρ _ => ?_
      have hd_pos : 0 < (σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ) :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hσ₀_gt)) (sq_nonneg _)
      have hd_le : (σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ) ≤
          (σ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ) :=
        add_le_add (pow_le_pow_left₀ (le_of_lt (sub_pos.mpr hσ₀_gt))
          (by linarith [hσ.1] : σ₀ - 1 / 2 ≤ σ - 1 / 2) 2) le_rfl
      have hfrac : x ^ (1 / 2 - σ) / ((σ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)) ≤
          x ^ (1 / 2 - σ) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hx_pos) _) hd_pos hd_le
      have hm := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannXi ρ))
      linarith [show (analyticOrderNatAt riemannXi ρ : ℝ) *
        (x ^ (1 / 2 - σ) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ))) =
        ((analyticOrderNatAt riemannXi ρ : ℝ) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ))) *
        (x ^ (1 / 2 - σ)) by ring]
    exact le_trans hc (add_le_add (add_le_add le_rfl hzero_mono) le_rfl)
  -- 2. Continuity & FTC on `[σ₀, 4]` for `lhs_fn`
  have hzeta_nz_gt : ∀ σ : ℝ, 1 / 2 < σ → riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro σ hσ h0
    have hs1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
      intro h1; have := congrArg Complex.im h1; simp at this; linarith
    have htriv : ¬∃ n : ℕ, (σ : ℂ) + (t : ℂ) * Complex.I = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩; have := congrArg Complex.im hn; simp at this; linarith
    have hre := h_rh _ h0 htriv hs1
    simp at hre; linarith
  have han_ld : ∀ σ : ℝ, 1 / 2 < σ →
      AnalyticAt ℂ (logDeriv riemannZeta) ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro σ hσ
    have hs1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
      intro h1; have := congrArg Complex.im h1; simp at this; linarith
    have han := analyticOn_riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) hs1
    have heq : logDeriv riemannZeta = fun w => deriv riemannZeta w * (riemannZeta w)⁻¹ := by
      ext w; rw [logDeriv_apply, div_eq_mul_inv]
    rw [heq]
    exact han.deriv.mul (han.inv (hzeta_nz_gt σ hσ))
  have hlhs_cont : ContinuousOn lhs_fn (Set.Icc σ₀ 4) := by
    intro σ hσ
    have hgt : 1 / 2 < σ := lt_of_lt_of_le hσ₀_gt hσ.1
    let seg : ℝ → ℂ := fun u => (u : ℂ) + (t : ℂ) * Complex.I
    have hc_seg : Continuous seg := Complex.continuous_ofReal.add continuous_const
    have han := han_ld σ hgt
    have hc1 := Complex.continuous_re.continuousAt.comp (han.deriv.continuousAt.comp hc_seg.continuousAt (x := σ))
    have hc2 := Complex.continuous_re.continuousAt.comp (han.continuousAt.comp hc_seg.continuousAt (x := σ))
    exact ((hc1.neg).sub (hc2.mul continuousAt_const)).continuousWithinAt
  let L_prim : ℝ → ℝ := fun σ =>
    -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re -
      Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.log x
  have hftc_lhs : (∫ σ : ℝ in σ₀..4, lhs_fn σ) = L_prim 4 - L_prim σ₀ := by
    have hd : ∀ σ ∈ Set.uIcc σ₀ 4, HasDerivAt L_prim (lhs_fn σ) σ := by
      intro σ hσ
      rw [Set.uIcc_of_le hσ₀_le4] at hσ
      have hgt : 1 / 2 < σ := lt_of_lt_of_le hσ₀_gt hσ.1
      have hs1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
        intro h1; have := congrArg Complex.im h1; simp at this; linarith
      have hd1 := (hasDerivAt_re_im_horiz (han_ld σ hgt).differentiableAt).1.neg
      have hd2 := (hasDerivAt_log_norm_horiz (differentiableAt_riemannZeta hs1) (hzeta_nz_gt σ hgt)).mul_const (Real.log x)
      exact hd1.sub hd2
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hlhs_cont.intervalIntegrable_of_Icc hσ₀_le4)
  -- 3. Integrate `rhs_fn` over `[σ₀, 4]`
  let D_fn : ℝ → ℝ := fun σ => ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
    ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
      Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ))
  have hD_cont : Continuous D_fn := by
    dsimp only [D_fn]
    have key : ∀ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n) → Continuous (fun σ : ℝ =>
        ∑ n ∈ S, ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
          Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ))) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
      | @insert a r har ihr =>
        intro hSr
        have ha2 : 2 ≤ a := hSr a (Finset.mem_insert_self a r)
        have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
        have hstep : (fun σ : ℝ => ∑ n ∈ insert a r,
            ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
              Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ))) =
            (fun σ : ℝ => (((ArithmeticFunction.vonMangoldt a : ℝ) *
              Real.log (x / (a : ℝ)) * Real.cos (t * Real.log (a : ℝ))) *
              Real.exp (-σ * Real.log (a : ℝ))) +
              ∑ n ∈ r, ((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ σ)) *
                Real.log (x / (n : ℝ)) * Real.cos (t * Real.log (n : ℝ))) := by
          ext σ; rw [Finset.sum_insert har, Real.rpow_def_of_pos ha_pos, mul_comm (Real.log (a : ℝ)) σ,
            div_eq_mul_inv, ← Real.exp_neg, neg_mul]; ring
        rw [hstep]
        exact (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).add
          (ihr fun n hn => hSr n (Finset.mem_insert_of_mem hn))
    exact key (Finset.Icc 2 ⌊x⌋₊) fun n hn => (Finset.mem_Icc.mp hn).1
  have hx_rpow_cont : Continuous (fun σ : ℝ => x ^ (1 / 2 - σ)) := by
    have hrw : (fun σ : ℝ => x ^ (1 / 2 - σ)) =
        (fun σ : ℝ => Real.exp ((1 / 2 - σ) * Real.log x)) := by
      ext σ; rw [Real.rpow_def_of_pos hx_pos, mul_comm]
    rw [hrw]
    exact Real.continuous_exp.comp ((continuous_const.sub continuous_id).mul continuous_const)
  have hrhs_cont : Continuous rhs_fn := (hD_cont.add (continuous_const.mul hx_rpow_cont)).add continuous_const
  have hint_mono := intervalIntegral.integral_mono_on hσ₀_le4
    (hlhs_cont.intervalIntegrable_of_Icc (μ := volume) hσ₀_le4)
    (hrhs_cont.intervalIntegrable (μ := volume) σ₀ 4) hpt_le
  have hrhs_int_split : (∫ σ : ℝ in σ₀..4, rhs_fn σ) =
      (∫ σ : ℝ in σ₀..4, D_fn σ) + S_zero * (∫ σ : ℝ in σ₀..4, x ^ (1 / 2 - σ)) + 10 * (4 - σ₀) := by
    have hrhs_eq : rhs_fn = fun σ : ℝ => D_fn σ + S_zero * (x ^ (1 / 2 - σ)) + 10 := rfl
    have hi1 : IntervalIntegrable D_fn volume σ₀ 4 := hD_cont.intervalIntegrable σ₀ 4
    have hi2 : IntervalIntegrable (fun σ : ℝ => S_zero * (x ^ (1 / 2 - σ))) volume σ₀ 4 :=
      (continuous_const.mul hx_rpow_cont).intervalIntegrable σ₀ 4
    have hi3 : IntervalIntegrable (fun _ : ℝ => (10 : ℝ)) volume σ₀ 4 :=
      continuous_const.intervalIntegrable σ₀ 4
    rw [hrhs_eq, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, mul_comm (4 - σ₀)]
  have hx_int_le : ∫ σ : ℝ in σ₀..4, x ^ (1 / 2 - σ) ≤ x ^ (1 / 2 - σ₀) / Real.log x := by
    have hd : ∀ σ ∈ Set.uIcc σ₀ 4,
        HasDerivAt (fun u : ℝ => -Real.exp ((1 / 2 - u) * Real.log x) / Real.log x)
          (x ^ (1 / 2 - σ)) σ := by
      intro σ _
      have hlin : HasDerivAt (fun u : ℝ => (1 / 2 - u) * Real.log x) (-Real.log x) σ :=
        (((hasDerivAt_id σ).const_sub (1 / 2 : ℝ)).mul_const (Real.log x)).congr_deriv (by ring)
      refine ((hlin.exp.neg).div_const (Real.log x)).congr_deriv ?_
      rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) (1 / 2 - σ)]
      have hne : Real.log x ≠ 0 := ne_of_gt hlogx_pos
      generalize Real.exp ((1 / 2 - σ) * Real.log x) = ev
      field_simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hx_rpow_cont.intervalIntegrable (μ := volume) σ₀ 4)]
    have he0 : Real.exp ((1 / 2 - σ₀) * Real.log x) = x ^ (1 / 2 - σ₀) := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
    have hpos4 : 0 ≤ Real.exp ((1 / 2 - 4) * Real.log x) / Real.log x :=
      div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hlogx_pos)
    rw [he0, neg_div, neg_div]
    linarith
  -- 4. Divide by `Real.log x` and combine with `re_neg_logDeriv_zeta_pt_le`!
  rw [hftc_lhs, hrhs_int_split] at hint_mono
  have hint_div := div_le_div_of_nonneg_right hint_mono (le_of_lt hlogx_pos)
  have hD_int_le := dirichlet_log_integral_le (t := t) hx2 hσ₀_le4
  have hlog4 := (abs_le.mp (log_norm_zeta_four_le t)).2
  have hld4_le : |(logDeriv riemannZeta ((4 : ℂ) + (t : ℂ) * Complex.I)).re| ≤ 12 :=
    le_trans (Complex.abs_re_le_norm _) (norm_logDeriv_riemannZeta_le_of_two_le_re (by simp; norm_num))
  have hld4_div : (logDeriv riemannZeta ((4 : ℂ) + (t : ℂ) * Complex.I)).re / Real.log x ≤ 24 := by
    rw [div_eq_mul_inv]
    calc (logDeriv riemannZeta ((4 : ℂ) + (t : ℂ) * Complex.I)).re * (Real.log x)⁻¹
      ≤ 12 * (Real.log x)⁻¹ :=
        mul_le_mul_of_nonneg_right (abs_le.mp hld4_le).2 (inv_nonneg.mpr (le_of_lt hlogx_pos))
      _ ≤ 12 * 2 := mul_le_mul_of_nonneg_left hinv_logx_le2 (by norm_num)
      _ = 24 := by norm_num
  have h10_div : (10 * (4 - σ₀)) / Real.log x ≤ 80 := by
    rw [div_eq_mul_inv]
    have h40 : 10 * (4 - σ₀) ≤ 40 := by linarith
    calc (10 * (4 - σ₀)) * (Real.log x)⁻¹
      ≤ 40 * (Real.log x)⁻¹ := mul_le_mul_of_nonneg_right h40 (inv_nonneg.mpr (le_of_lt hlogx_pos))
      _ ≤ 40 * 2 := mul_le_mul_of_nonneg_left hinv_logx_le2 (by norm_num)
      _ = 80 := by norm_num
  have hld0 := re_neg_logDeriv_zeta_pt_le h_rh hT hσ₀_gt hσ₀_le4 ht_lo ht_hi hU_lo hU_hi hnz_U hhor_U
  have hld0_div := div_le_div_of_nonneg_right hld0 (le_of_lt hlogx_pos)
  have hx_e1 : x ^ (1 / 2 - σ₀) / Real.log x ≤ Real.exp (-1 : ℝ) * (σ₀ - 1 / 2) := by
    have h1 : x ^ (1 / 2 - σ₀) ≤ Real.exp (-1 : ℝ) := by
      rw [Real.rpow_def_of_pos hx_pos]
      refine Real.exp_le_exp.mpr ?_
      have hle : 1 / 2 - σ₀ ≤ -(Real.log x)⁻¹ := by linarith
      calc Real.log x * (1 / 2 - σ₀) ≤ Real.log x * (-(Real.log x)⁻¹) :=
          mul_le_mul_of_nonneg_left hle (le_of_lt hlogx_pos)
        _ = -1 := by field_simp [ne_of_gt hlogx_pos]
    have h2 : 1 / Real.log x ≤ σ₀ - 1 / 2 := by rw [one_div]; linarith
    rw [div_eq_mul_one_div]
    exact mul_le_mul h1 h2 (by positivity) (le_of_lt (Real.exp_pos _))
  have hzero_comb : -(∑ ρ ∈ xiZeroSetSymm U,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) / Real.log x +
      (S_zero * (∫ σ : ℝ in σ₀..4, x ^ (1 / 2 - σ))) / Real.log x ≤
      (Real.exp (-1 : ℝ) - 1) * (1 / Real.log x) *
        (∑ ρ ∈ xiZeroSetSymm U,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) := by
    have hS_eq : ∑ ρ ∈ xiZeroSetSymm U,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ))) =
        S_zero * (σ₀ - 1 / 2) := by
      dsimp only [S_zero]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hS_eq]
    have hstep1 : (S_zero * (∫ σ : ℝ in σ₀..4, x ^ (1 / 2 - σ))) / Real.log x ≤
        (S_zero * (Real.exp (-1 : ℝ) * (σ₀ - 1 / 2))) / Real.log x :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_trans hx_int_le hx_e1) hS_zero_nn)
        (le_of_lt hlogx_pos)
    have hid : -(S_zero * (σ₀ - 1 / 2)) / Real.log x +
        (S_zero * (Real.exp (-1 : ℝ) * (σ₀ - 1 / 2))) / Real.log x =
        (Real.exp (-1 : ℝ) - 1) * (1 / Real.log x) * (S_zero * (σ₀ - 1 / 2)) := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div]; ring
    exact (add_le_add le_rfl hstep1).trans_eq hid
  have hlhs_alg : (L_prim 4 - L_prim σ₀) / Real.log x =
      Real.log ‖riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ -
        Real.log ‖riemannZeta ((4 : ℂ) + (t : ℂ) * Complex.I)‖ -
        (logDeriv riemannZeta ((4 : ℂ) + (t : ℂ) * Complex.I)).re / Real.log x +
        (logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re / Real.log x := by
    have hL4 : L_prim 4 = -(logDeriv riemannZeta ((4 : ℂ) + (t : ℂ) * Complex.I)).re -
        Real.log ‖riemannZeta ((4 : ℂ) + (t : ℂ) * Complex.I)‖ * Real.log x := rfl
    have hL0 : L_prim σ₀ = -(logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re -
        Real.log ‖riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.log x := rfl
    rw [hL4, hL0]
    have hcancel : ∀ a : ℝ, (a * Real.log x) * (Real.log x)⁻¹ = a :=
      fun a => mul_inv_cancel_right₀ (ne_of_gt hlogx_pos) a
    generalize (logDeriv riemannZeta ((4 : ℂ) + (t : ℂ) * Complex.I)).re = d4
    generalize (logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re = d0
    generalize Real.log ‖riemannZeta ((4 : ℂ) + (t : ℂ) * Complex.I)‖ = l4
    generalize Real.log ‖riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ = l0
    simp only [div_eq_mul_inv]
    have hc0 := hcancel l0
    have hc4 := hcancel l4
    generalize (Real.log x)⁻¹ = rx at hc0 hc4 ⊢
    have hexp_ring : (-d4 - l4 * Real.log x - (-d0 - l0 * Real.log x)) * rx =
        -d4 * rx - (l4 * Real.log x) * rx + d0 * rx + (l0 * Real.log x) * rx := by ring
    linarith [hc0, hc4, hexp_ring]
  have hrhs_alg : ((∫ σ : ℝ in σ₀..4, D_fn σ) +
      S_zero * (∫ σ : ℝ in σ₀..4, x ^ (1 / 2 - σ)) + 10 * (4 - σ₀)) / Real.log x =
      (1 / Real.log x) * (∫ σ : ℝ in σ₀..4, D_fn σ) +
        (S_zero * (∫ σ : ℝ in σ₀..4, x ^ (1 / 2 - σ))) / Real.log x +
        (10 * (4 - σ₀)) / Real.log x := by
    generalize (∫ σ : ℝ in σ₀..4, D_fn σ) = ID
    generalize (∫ σ : ℝ in σ₀..4, x ^ (1 / 2 - σ)) = IX
    simp only [div_eq_mul_inv]; ring
  have h14_div : (((1 / 2 : ℝ) * Real.log T + 14) -
      ∑ ρ ∈ xiZeroSetSymm U,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) / Real.log x ≤
      (1 / 2 : ℝ) * (Real.log T / Real.log x) + 28 -
        (∑ ρ ∈ xiZeroSetSymm U,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) / Real.log x := by
    have h14 : (14 : ℝ) / Real.log x ≤ 28 := by
      rw [div_eq_mul_inv]
      linarith [mul_le_mul_of_nonneg_left hinv_logx_le2 (by norm_num : (0 : ℝ) ≤ 14)]
    have hsplit_div : (((1 / 2 : ℝ) * Real.log T + 14) -
        ∑ ρ ∈ xiZeroSetSymm U,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) / Real.log x =
        (1 / 2 : ℝ) * (Real.log T / Real.log x) + (14 : ℝ) / Real.log x -
          (∑ ρ ∈ xiZeroSetSymm U,
            (analyticOrderNatAt riemannXi ρ : ℝ) *
              ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) / Real.log x := by
      generalize (∑ ρ ∈ xiZeroSetSymm U,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) = SZ
      simp only [div_eq_mul_inv]; ring
    linarith
  have hneg_ld0 : -(logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re / Real.log x =
      -((logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re / Real.log x) := neg_div _ _
  have hD_int_le' : (1 / Real.log x) * (∫ σ : ℝ in σ₀..4, D_fn σ) ≤
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) / (((n : ℝ) ^ σ₀) * Real.log (n : ℝ))) *
          (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (t * Real.log (n : ℝ))) + 1 := hD_int_le
  rw [hlhs_alg, hrhs_alg] at hint_div
  rw [hneg_ld0] at hld0_div
  rw [neg_div] at hzero_comb
  generalize Real.log ‖riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ = A_l0 at hint_div ⊢
  generalize Real.log ‖riemannZeta ((4 : ℂ) + (t : ℂ) * Complex.I)‖ = A_l4 at hint_div hlog4
  generalize (logDeriv riemannZeta ((4 : ℂ) + (t : ℂ) * Complex.I)).re / Real.log x = A_d4 at hint_div hld4_div
  generalize (logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)).re / Real.log x = A_d0 at hint_div hld0_div
  generalize (1 / Real.log x) * (∫ σ : ℝ in σ₀..4, D_fn σ) = A_ID at hint_div hD_int_le'
  generalize (S_zero * (∫ σ : ℝ in σ₀..4, x ^ (1 / 2 - σ))) / Real.log x = A_IX at hint_div hzero_comb
  generalize (10 * (4 - σ₀)) / Real.log x = A_10 at hint_div h10_div
  generalize (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
    ((ArithmeticFunction.vonMangoldt n : ℝ) / (((n : ℝ) ^ σ₀) * Real.log (n : ℝ))) *
      (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (t * Real.log (n : ℝ))) = A_Dsum at hD_int_le' ⊢
  generalize (((1 / 2 : ℝ) * Real.log T + 14) -
    ∑ ρ ∈ xiZeroSetSymm U,
      (analyticOrderNatAt riemannXi ρ : ℝ) *
        ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) / Real.log x = A_ld0_rhs at hld0_div h14_div
  generalize (∑ ρ ∈ xiZeroSetSymm U,
    (analyticOrderNatAt riemannXi ρ : ℝ) *
      ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) / Real.log x = A_Zdiv at h14_div hzero_comb
  generalize (Real.exp (-1 : ℝ) - 1) * (1 / Real.log x) *
    (∑ ρ ∈ xiZeroSetSymm U,
      (analyticOrderNatAt riemannXi ρ : ℝ) *
        ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) = A_Zfin at hzero_comb ⊢
  generalize (1 / 2 : ℝ) * (Real.log T / Real.log x) = A_LT at h14_div ⊢
  clear * - hint_div hD_int_le' hlog4 hld4_div h10_div hld0_div h14_div hzero_comb
  linarith

/-- **Soundararajan's Log-Derivative Inputs (`soundararajan_deriv_inputs_thm`)**:
Proves unconditionally under `RiemannZetaZerosOnLine` both Eq. (3.5) (`C_had = 50`) and Lemma 1 /
Eq. (3.7) (`C_lem1 = 150`) for every dyadic zero index `idx ∈ [N(T), N(2T))` and `2 ≤ x ≤ T^2`. -/
theorem soundararajan_deriv_inputs_thm (h_rh : RiemannZetaZerosOnLine) :
    ∀ T : ℝ, Real.exp 2000 ≤ T →
    ∀ idx ∈ Finset.Ico (zetaCountUpTo T) (zetaCountUpTo (2 * T)),
    ∀ x : ℝ, 2 ≤ x → x ≤ T ^ (2 : ℕ) →
      ∃ F_tilde : ℝ, 0 ≤ F_tilde ∧
        (∀ (_ : deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * ((zetaZeroAt idx).im : ℂ)) ≠ 0),
          Real.log ‖deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * ((zetaZeroAt idx).im : ℂ))‖ ≤
            Real.log ‖riemannZeta (((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + Complex.I * ((zetaZeroAt idx).im : ℂ))‖ +
            Real.log (Real.log x) - (1 / 2 : ℝ) * (Real.log x)⁻¹ * F_tilde +
            (1 / 2 : ℝ) * (Real.log T / Real.log x) + 50) ∧
        (∀ (_ : deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * ((zetaZeroAt idx).im : ℂ)) ≠ 0),
          Real.log ‖riemannZeta (((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + Complex.I * ((zetaZeroAt idx).im : ℂ))‖ ≤
            (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
              ((ArithmeticFunction.vonMangoldt n : ℝ) /
                (((n : ℝ) ^ ((1 / 2 : ℝ) + (Real.log x)⁻¹)) * Real.log (n : ℝ))) *
                (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos ((zetaZeroAt idx).im * Real.log (n : ℝ))) +
            (Real.exp (-1 : ℝ) - 1) * (F_tilde / Real.log x) +
            (1 / 2 : ℝ) * (Real.log T / Real.log x) + 150) := by
  intro T hT idx hidx x hx2 hxT2
  have he2000 : (2000 : ℝ) < Real.exp 2000 := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hT_pos : 0 < T := by linarith
  have hU₀_ge15 : (15 : ℝ) ≤ T ^ (12 : ℕ) := by
    have : (2 : ℝ) ^ (12 : ℕ) ≤ T ^ (12 : ℕ) := pow_le_pow_left₀ zero_le_two (by linarith) 12
    linarith [show (15 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) by norm_num]
  obtain ⟨U, hU_icc, hnz_U, hhor_U, _⟩ := exists_good_ordinate_in_Icc hU₀_ge15
  let γ : ℝ := (zetaZeroAt idx).im
  obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hidx
  have hγ_gt : T < γ := by
    by_contra hle
    exact absurd ((zetaCountUpTo_iff T hT_pos idx).mpr (le_of_not_gt hle)) (not_lt_of_ge hge)
  have hγ_le : γ ≤ 2 * T := (zetaCountUpTo_iff (2 * T) (by positivity) idx).mp hlt
  have hnt_idx := (zetaZeroAt_spec idx).1
  have hre_idx := h_rh (zetaZeroAt idx) hnt_idx.1 hnt_idx.2.1 hnt_idx.2.2
  have hz_eq : (1 / 2 : ℂ) + Complex.I * (γ : ℂ) = zetaZeroAt idx := by
    apply Complex.ext <;> simp [γ, hre_idx]
  have hnt_γ : IsNontrivialZetaZero ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) := hz_eq.symm ▸ hnt_idx
  refine ⟨hadamardSumAt U γ x, hadamardSumAt_nonneg (U := U) (γ := γ) (by linarith : 1 < x), ?_, ?_⟩
  · intro hderiv_nz
    exact soundararajan_eq35 h_rh hT hγ_gt hγ_le hnt_γ hx2 hxT2 hU_icc.1 hU_icc.2 hnz_U hhor_U hderiv_nz
  · intro _
    let σ₀ : ℝ := (1 / 2 : ℝ) + (Real.log x)⁻¹
    have hσ₀_def : σ₀ = (1 / 2 : ℝ) + (Real.log x)⁻¹ := rfl
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hinv_le2 : (Real.log x)⁻¹ ≤ 2 := by
      have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := div_one_add_le_log_one_add (u := 1) zero_le_one
        norm_num at h; exact h
      have hl : (1 / 2 : ℝ) ≤ Real.log x := le_trans h2 (Real.log_le_log zero_lt_two hx2)
      have hd := one_div_le_one_div_of_le (by norm_num) hl
      norm_num at hd; exact hd
    have hm := master_log_norm_zeta_le h_rh hT hx2 hxT2 (le_rfl : 1 / 2 + (Real.log x)⁻¹ ≤ σ₀)
      (by rw [hσ₀_def]; linarith : σ₀ ≤ 3)
      (by linarith : T - 1 ≤ γ) (by linarith : γ ≤ 2 * T + 1)
      hU_icc.1 hU_icc.2 hnz_U hhor_U
    have hI_comm : ((σ₀ : ℂ) + Complex.I * (γ : ℂ)) = ((σ₀ : ℂ) + (γ : ℂ) * Complex.I) := by ring
    rw [hI_comm]
    have hsub_sum : hadamardSumAt U γ x ≤ ∑ ρ ∈ xiZeroSetSymm U,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ))) := by
      unfold hadamardSumAt
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
        mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (by linarith [inv_pos.mpr hlogx_pos])
            (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hem1_neg : Real.exp (-1 : ℝ) - 1 ≤ 0 := by
      have : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have hcoef_np : (Real.exp (-1 : ℝ) - 1) * (1 / Real.log x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hem1_neg (by positivity)
    have hdamp_le : (Real.exp (-1 : ℝ) - 1) * (1 / Real.log x) *
        (∑ ρ ∈ xiZeroSetSymm U,
          (analyticOrderNatAt riemannXi ρ : ℝ) *
            ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (γ - ρ.im) ^ (2 : ℕ)))) ≤
        (Real.exp (-1 : ℝ) - 1) * (hadamardSumAt U γ x / Real.log x) := by
      have hm1 := mul_le_mul_of_nonpos_left hsub_sum hcoef_np
      have hid : (Real.exp (-1 : ℝ) - 1) * (1 / Real.log x) * hadamardSumAt U γ x =
          (Real.exp (-1 : ℝ) - 1) * (hadamardSumAt U γ x / Real.log x) := by ring
      exact hm1.trans_eq hid
    dsimp only [σ₀, γ] at hm hdamp_le
    exact le_trans hm (add_le_add (add_le_add (add_le_add le_rfl hdamp_le) le_rfl) le_rfl)

/-- **Harper's Shifted Log-Zeta Input (`harper_shifted_inputs_thm`)**:
Proves unconditionally under `RiemannZetaZerosOnLine` Harper's shifted `log ‖ζ(1/2 + iγ + α)‖`
upper bound (`C_harper = 200`, `0 ≤ α.re`, `‖α‖ ≤ (log T)⁻¹`) for Section 7 of Kirila (2020). -/
theorem harper_shifted_inputs_thm (h_rh : RiemannZetaZerosOnLine) :
    ∀ T : ℝ, Real.exp 2000 ≤ T →
    ∀ idx ∈ Finset.Ico (zetaCountUpTo T) (zetaCountUpTo (2 * T)),
    ∀ x : ℝ, 2 ≤ x → x ≤ T ^ (2 : ℕ) →
    ∀ α : ℂ, 0 ≤ α.re → ‖α‖ ≤ (Real.log T)⁻¹ →
      ∀ (_ : riemannZeta (((1 / 2 : ℂ) + Complex.I * ((zetaZeroAt idx).im : ℂ)) + α) ≠ 0),
        Real.log ‖riemannZeta (((1 / 2 : ℂ) + Complex.I * ((zetaZeroAt idx).im : ℂ)) + α)‖ ≤
          (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
            ((ArithmeticFunction.vonMangoldt n : ℝ) /
              (((n : ℝ) ^ ((1 / 2 : ℝ) + (Real.log x)⁻¹ + α.re)) * Real.log (n : ℝ))) *
              (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (((zetaZeroAt idx).im + α.im) * Real.log (n : ℝ))) +
          (Real.log T / Real.log x) + 200 := by
  intro T hT idx hidx x hx2 hxT2 α hα_re hα_norm hzeta_shift_nz
  have he2000 : (2000 : ℝ) < Real.exp 2000 := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hT_pos : 0 < T := by linarith
  have hlogT_ge2000 : 2000 ≤ Real.log T := by
    have hl := Real.log_le_log (Real.exp_pos 2000) hT
    rwa [Real.log_exp] at hl
  have hα_le_half : ‖α‖ ≤ 1 / 2 :=
    le_trans hα_norm ((one_div_le_one_div_of_le two_pos (by linarith)).trans' (by rw [one_div]))
  have hα_re_le : α.re ≤ 1 / 2 := le_trans (Complex.re_le_norm α) hα_le_half
  have hα_im_abs : |α.im| ≤ 1 / 2 := le_trans (Complex.abs_im_le_norm α) hα_le_half
  obtain ⟨hα_im_lo, hα_im_hi⟩ := abs_le.mp hα_im_abs
  have hU₀_ge15 : (15 : ℝ) ≤ T ^ (12 : ℕ) := by
    have : (2 : ℝ) ^ (12 : ℕ) ≤ T ^ (12 : ℕ) := pow_le_pow_left₀ zero_le_two (by linarith) 12
    linarith [show (15 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) by norm_num]
  obtain ⟨U, hU_icc, hnz_U, hhor_U, _⟩ := exists_good_ordinate_in_Icc hU₀_ge15
  let γ : ℝ := (zetaZeroAt idx).im
  obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hidx
  have hγ_gt : T < γ := by
    by_contra hle
    exact absurd ((zetaCountUpTo_iff T hT_pos idx).mpr (le_of_not_gt hle)) (not_lt_of_ge hge)
  have hγ_le : γ ≤ 2 * T := (zetaCountUpTo_iff (2 * T) (by positivity) idx).mp hlt
  let t : ℝ := γ + α.im
  have ht_lo : T - 1 ≤ t := by dsimp only [t]; linarith
  have ht_hi : t ≤ 2 * T + 1 := by dsimp only [t]; linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hinv_le2 : (Real.log x)⁻¹ ≤ 2 := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := div_one_add_le_log_one_add (u := 1) zero_le_one
      norm_num at h; exact h
    have hl : (1 / 2 : ℝ) ≤ Real.log x := le_trans h2 (Real.log_le_log zero_lt_two hx2)
    have hd := one_div_le_one_div_of_le (by norm_num) hl
    norm_num at hd; exact hd
  let σ_a : ℝ := (1 / 2 : ℝ) + α.re
  let σ₀ : ℝ := (1 / 2 : ℝ) + (Real.log x)⁻¹ + α.re
  have hσ₀_hi : σ₀ ≤ 3 := by dsimp only [σ₀]; linarith
  have hshift_eq : (((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) + α) = (σ_a : ℂ) + (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [σ_a, t]
  -- Step A: Integrate `-(logDeriv riemannZeta (σ + i t)).re ≤ (1/2) * log T + 14` on `[σ_a + ε, σ₀]` and let `ε → 0⁺`
  have hstepA : Real.log ‖riemannZeta ((σ_a : ℂ) + (t : ℂ) * Complex.I)‖ -
      Real.log ‖riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (1 / 2 : ℝ) * (Real.log T / Real.log x) + 28 := by
    have hzeta_nz_gt : ∀ σ : ℝ, 1 / 2 < σ → riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro σ hσ h0
      have hs1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
        intro h1; have := congrArg Complex.im h1; simp at this; linarith
      have htriv : ¬∃ n : ℕ, (σ : ℂ) + (t : ℂ) * Complex.I = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩; have := congrArg Complex.im hn; simp at this; linarith
      have hre := h_rh _ h0 htriv hs1
      simp at hre; linarith
    have hint_eps : ∀ ε : ℝ, 0 < ε → ε < (Real.log x)⁻¹ →
        Real.log ‖riemannZeta (((σ_a + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ -
          Real.log ‖riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ((1 / 2 : ℝ) * Real.log T + 14) * (Real.log x)⁻¹ := by
      intro ε hε_pos hε_lt
      let a_ε : ℝ := σ_a + ε
      have ha_le : a_ε ≤ σ₀ := by dsimp only [a_ε, σ_a, σ₀]; linarith
      have hcont_ld : ContinuousOn
          (fun σ : ℝ => -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re)
          (Set.Icc a_ε σ₀) := by
        refine ContinuousOn.neg fun σ hσ => ?_
        let seg : ℝ → ℂ := fun u => (u : ℂ) + (t : ℂ) * Complex.I
        have hs1 : seg σ ≠ 1 := by intro h; have := congrArg Complex.im h; simp [seg] at this; linarith
        have hgt : 1 / 2 < σ := by
          have : a_ε ≤ σ := hσ.1
          dsimp only [a_ε, σ_a] at this; linarith
        have han := analyticOn_riemannZeta (seg σ) hs1
        have hc_seg : Continuous seg := Complex.continuous_ofReal.add continuous_const
        have h1 := han.deriv.continuousAt.comp hc_seg.continuousAt (x := σ)
        have h2 := (han.continuousAt.comp hc_seg.continuousAt (x := σ)).inv₀ (hzeta_nz_gt σ hgt)
        have hc_at : ContinuousAt (fun u : ℝ => logDeriv riemannZeta (seg u)) σ := by
          simpa only [logDeriv_apply, div_eq_mul_inv, Pi.mul_def, Pi.inv_def, Function.comp_def] using h1.mul h2
        exact (Complex.continuous_re.continuousAt.comp hc_at).continuousWithinAt
      have hftc : (∫ σ : ℝ in a_ε..σ₀, -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re) =
          Real.log ‖riemannZeta ((a_ε : ℂ) + (t : ℂ) * Complex.I)‖ -
            Real.log ‖riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ := by
        have hd : ∀ σ ∈ Set.uIcc a_ε σ₀,
            HasDerivAt (fun u : ℝ => -Real.log ‖riemannZeta ((u : ℂ) + (t : ℂ) * Complex.I)‖)
              (-(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re) σ := by
          intro σ hσ
          rw [Set.uIcc_of_le ha_le] at hσ
          have hgt : 1 / 2 < σ := by
            have : a_ε ≤ σ := hσ.1
            dsimp only [a_ε, σ_a] at this; linarith
          have hs1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
            intro h; have := congrArg Complex.im h; simp at this; linarith
          exact (hasDerivAt_log_norm_horiz (differentiableAt_riemannZeta hs1) (hzeta_nz_gt σ hgt)).neg
        have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_ld.intervalIntegrable_of_Icc ha_le)
        linarith
      have hpt_bd : ∀ σ ∈ Set.Icc a_ε σ₀,
          -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤ (1 / 2 : ℝ) * Real.log T + 14 := by
        intro σ hσ
        have hgt : 1 / 2 < σ := by
          have : a_ε ≤ σ := hσ.1
          dsimp only [a_ε, σ_a] at this; linarith
        have hle4 : σ ≤ 4 := le_trans hσ.2 (by linarith)
        have hp := re_neg_logDeriv_zeta_pt_le h_rh hT hgt hle4 ht_lo ht_hi hU_icc.1 hU_icc.2 hnz_U hhor_U
        have hsum_nn : 0 ≤ ∑ ρ ∈ xiZeroSetSymm U,
            (analyticOrderNatAt riemannXi ρ : ℝ) *
              ((σ - 1 / 2) / ((σ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ))) :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
            (div_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        linarith
      have hm := intervalIntegral.integral_mono_on ha_le
        (hcont_ld.intervalIntegrable_of_Icc (μ := volume) ha_le)
        (continuous_const.intervalIntegrable (μ := volume) a_ε σ₀) hpt_bd
      rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hm
      have hlen_le : σ₀ - a_ε ≤ (Real.log x)⁻¹ := by dsimp only [a_ε, σ_a, σ₀]; linarith
      have hconst_nn : 0 ≤ (1 / 2 : ℝ) * Real.log T + 14 := by linarith
      rw [mul_comm (σ₀ - a_ε)] at hm
      exact le_trans hm (mul_le_mul_of_nonneg_left hlen_le hconst_nn)
    have htend : Filter.Tendsto
        (fun ε : ℝ => Real.log ‖riemannZeta (((σ_a + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ -
          Real.log ‖riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.log ‖riemannZeta ((σ_a : ℂ) + (t : ℂ) * Complex.I)‖ -
          Real.log ‖riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)) := by
      refine Filter.Tendsto.sub ?_ tendsto_const_nhds
      let ray : ℝ → ℂ := fun ε => ((σ_a + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
      have hray0 : ray 0 = (σ_a : ℂ) + (t : ℂ) * Complex.I := by dsimp only [ray]; simp
      have hc_ray : Continuous ray :=
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).add continuous_const
      have hs_ne1 : ray 0 ≠ 1 := by
        rw [hray0]; intro h; have := congrArg Complex.im h; simp at this; linarith
      have hnz0 : riemannZeta (ray 0) ≠ 0 := by rwa [hray0, ← hshift_eq]
      have hc_zeta : ContinuousAt (fun ε : ℝ => riemannZeta (ray ε)) 0 :=
        ContinuousAt.comp (g := riemannZeta) (f := ray)
          (analyticOn_riemannZeta (ray 0) hs_ne1).continuousAt hc_ray.continuousAt
      have hc_norm : ContinuousAt (fun ε : ℝ => ‖riemannZeta (ray ε)‖) 0 := hc_zeta.norm
      have hc_at : ContinuousAt (fun ε : ℝ => Real.log ‖riemannZeta (ray ε)‖) 0 :=
        ContinuousAt.comp (g := Real.log) (f := fun ε : ℝ => ‖riemannZeta (ray ε)‖)
          (Real.continuousAt_log (norm_ne_zero_iff.mpr hnz0)) hc_norm
      have ht0 := hc_at.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [hray0] at ht0
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        Real.log ‖riemannZeta (((σ_a + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ -
          Real.log ‖riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ((1 / 2 : ℝ) * Real.log T + 14) * (Real.log x)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (inv_pos.mpr hlogx_pos))] with ε h1 h2
      exact hint_eps ε h1 h2
    have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hlim := le_of_tendsto htend hev
    have h28 : ((1 / 2 : ℝ) * Real.log T + 14) * (Real.log x)⁻¹ ≤
        (1 / 2 : ℝ) * (Real.log T / Real.log x) + 28 := by
      have hid28 : ((1 / 2 : ℝ) * Real.log T + 14) * (Real.log x)⁻¹ =
          (1 / 2 : ℝ) * (Real.log T / Real.log x) + 14 * (Real.log x)⁻¹ := by
        rw [div_eq_mul_inv]; ring
      rw [hid28]
      linarith [mul_le_mul_of_nonneg_left hinv_le2 (by norm_num : (0 : ℝ) ≤ 14)]
    exact le_trans hlim h28
  -- Step B: Apply `master_log_norm_zeta_le` at `(σ₀, t)` and drop the nonpositive Hadamard zero sum!
  have hσ₀_def : σ₀ = (1 / 2 : ℝ) + (Real.log x)⁻¹ + α.re := rfl
  have hm := master_log_norm_zeta_le h_rh hT hx2 hxT2
    (by rw [hσ₀_def]; linarith : 1 / 2 + (Real.log x)⁻¹ ≤ σ₀) hσ₀_hi
    ht_lo ht_hi hU_icc.1 hU_icc.2 hnz_U hhor_U
  have hdamp_np : (Real.exp (-1 : ℝ) - 1) * (1 / Real.log x) *
      (∑ ρ ∈ xiZeroSetSymm U,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ)))) ≤ 0 := by
    have hem1 : Real.exp (-1 : ℝ) - 1 ≤ 0 := by
      have : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have hsum_nn : 0 ≤ ∑ ρ ∈ xiZeroSetSymm U,
        (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((σ₀ - 1 / 2) / ((σ₀ - 1 / 2) ^ (2 : ℕ) + (t - ρ.im) ^ (2 : ℕ))) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (by rw [hσ₀_def]; linarith [inv_pos.mpr hlogx_pos])
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hem1 (by positivity)) hsum_nn
  rw [hshift_eq]
  dsimp only [σ_a, σ₀, t, γ] at hstepA hm hdamp_np ⊢
  generalize Real.log ‖riemannZeta ((((1 / 2 + α.re : ℝ) : ℂ) + (((zetaZeroAt idx).im + α.im : ℝ) : ℂ) * Complex.I))‖ = L_a at hstepA ⊢
  generalize Real.log ‖riemannZeta ((((1 / 2 + (Real.log x)⁻¹ + α.re : ℝ) : ℂ) + (((zetaZeroAt idx).im + α.im : ℝ) : ℂ) * Complex.I))‖ = L_0 at hstepA hm
  generalize (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
    ((ArithmeticFunction.vonMangoldt n : ℝ) /
      (((n : ℝ) ^ ((1 / 2 : ℝ) + (Real.log x)⁻¹ + α.re)) * Real.log (n : ℝ))) *
      (Real.log (x / (n : ℝ)) / Real.log x) * Real.cos (((zetaZeroAt idx).im + α.im) * Real.log (n : ℝ))) = S_D at hm ⊢
  generalize (Real.exp (-1 : ℝ) - 1) * (1 / Real.log x) *
    (∑ ρ ∈ xiZeroSetSymm U,
      (analyticOrderNatAt riemannXi ρ : ℝ) *
        (((1 / 2 : ℝ) + (Real.log x)⁻¹ + α.re - 1 / 2) /
          (((1 / 2 : ℝ) + (Real.log x)⁻¹ + α.re - 1 / 2) ^ (2 : ℕ) +
            ((zetaZeroAt idx).im + α.im - ρ.im) ^ (2 : ℕ)))) = S_Z at hm hdamp_np
  generalize Real.log T / Real.log x = R_lx at hstepA hm ⊢
  clear * - hstepA hm hdamp_np
  linarith

end Kirila2020DiscreteMoments
