/-
Copyright (c) 2026 Scott Kirila. All rights reserved.
Released under Apache 2.0 license.
Authors: Scott Kirila

# Complete Assumption-Free Lean 4 Formalization of Discrete Moments of ζ'(ρ) (Mathematika, 2020)

This root module imports and exposes the complete, assumption-free (`0 sorry`, `0` custom axioms)
Lean `v4.36.0` + Mathlib formalization of:

  Scott Kirila, "An upper bound for discrete moments of the derivative of the Riemann
  zeta-function," *Mathematika*, Vol. 66, Issue 2 (2020), pp. 475–497 (arXiv:1804.08826).

## Module Architecture (`Kirila2020.*`)

1. `Kirila2020.DiscreteMomentsCore` — Sections 1–7 internal proof architecture of *Mathematika*
   (2020): Cauchy–Hölder circle averages (Corollary 1.3 from Theorem 1.2), Proposition 3.1 &
   Hadamard zero-interaction damping, geometric multiscale partition (`𝒯`, `S(j)`, `S(0)`),
   iterated Steinhaus torus orthogonality (`steinhausExp`), Multiscale Maclaurin Lemma 5.2
   (`exp(4 e^2 + 1)`), Lemmas 5.3–5.5 unrolled squares, coupled `X_p / X_p^2` double-angle
   cancellation, internal `2R`-th moment + Mertens prime-square tail control, Proposition 4.1,
   Section 7 shifted dyadic moments, and dyadic shell promotion.
2. `Kirila2020.Mertens` — Chebyshev `ϑ(x) ≤ (2 log 2) x`, von Mangoldt second-moment bound,
   Mertens' first theorem, and Mertens' second theorem
   `|∑_{p ≤ x} 1/p - (log log x + M₀)| ≤ C_M / log x`.
3. `Kirila2020.ZetaZeroEnum` — Analytic continuation of `(s - 1) ζ(s)`, explicit horizontal strip
   free of nontrivial zeros (`|Im(ρ)| > 3/2`), local isolation, and ordinate-ordered multiplicity
   enumeration (`zetaCountUpTo`, `zetaZeroMult`).
4. `Kirila2020.FunctionalEqChi` — Gauss's partial-fraction digamma series `ψ(z)` on `{Re(z) > 0}`,
   vertical-strip logarithmic derivative bounds for `Γ(s/2)`, and functional-equation `χ`-factor
   reflection `‖ζ(1/2 + iγ + α)‖ ≤ exp 18 · ‖ζ(1/2 + iγ - conj α)‖` for `Re(α) < 0`.
5. `Kirila2020.ZetaPartialFraction` — Carathéodory / Borel–Carathéodory disc lemmas, Blaschke
   product Jensen bound `N_strip(T) = O(log T)`, and Landau's partial-fraction expansion for
   `ζ'/ζ(s)` over nearby nontrivial zeros.
6. `Kirila2020.ZeroCountingRvM` — Unconditional zero-free horizontal ordinate selection, weighted
   rectangle argument principle (`rectBoundaryIntegral`), Stirling argument asymptotics for
   `Gammaℝ`, Riemann–von Mangoldt asymptotic `N(T) = (T / 2π) log(T / 2πe) + O(log T)`, and
   unconditional zero enumeration (`zetaZeroAt`, `zetaCountUpTo`).
7. `Kirila2020.GonekLandau` — Explicit Perron-rectangle contour integration of `(ζ'/ζ)(s) x^s`
   establishing Gonek–Landau Lemma 5.1 on `(T, 2T]` under `RiemannHypothesis`.
8. `Kirila2020.SoundararajanHarper` — Completed zeta `ξ(s)` Hadamard logarithmic derivative
   identity, Fejér–Perron kernel, Gaussian contour residue identity, Soundararajan (2009)
   Eq. (3.5) + Lemma 1 (`soundararajan_deriv_inputs_thm`), and Harper (2013) shifted `log ‖ζ‖`
   bound (`harper_shifted_inputs_thm`).
9. `Kirila2020.MilinovichFromSoundararajan` — Soundararajan's level-set integration method on
   dyadic zero windows eliminating the external Milinovich (2010) positive-integer moment inputs
   (`milinovich_deriv_from_soundararajan`, `milinovich_shifted_from_harper`).
10. `Kirila2020.Main` — Unconditional construction `kirila2020CitedLiteratureImpl` and top-level
    theorems `theorem_1_1_of_rh`, `theorem_1_2_of_rh`, `corollary_1_3_of_rh`, and
    `kirila2020_of_riemannHypothesis` parameterized **solely** over Mathlib's `RiemannHypothesis`.
-/
import Kirila2020.Main
