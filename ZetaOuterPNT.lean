import ZetaSeriesBounds
import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaConvexity

/-! External dependency: PNT+ (Alex Kontorovich and contributors), Apache-2.0.
The Abel-continuation and norm estimates used here are by Matteo Cipollina.
See https://github.com/AlexKontorovich/PrimeNumberTheoremAnd .
This file is an original adapter, not a copy of the upstream proof.
The upstream revision must be compatible with the selected Mathlib. -/

namespace LindelofDisks
noncomputable section

/-- Linear growth on the full outer disk, obtained from the existing
PNT+ Abel continuation estimate (valid on Re(s)>1/10 away from 1). -/
theorem zeta_outer_linear_pnt : OuterLinear := by
  refine ⟨10, 4, by norm_num, by norm_num, ?_⟩
  intro t ht w hw
  let s := center t + w
  have hre : (1/4 : ℝ) ≤ s.re := outer_re_lower t hw
  have ht0 : 0 ≤ t := by linarith
  have hne : s ≠ 1 := outer_ne_pole (by linarith) hw
  have him : s.im = t + w.im := by simp [s, center, Complex.add_im, Complex.mul_im]
  have hwim := (abs_le.mp (Complex.abs_im_le_norm w)).1
  have hdist : (1 : ℝ) ≤ ‖s-1‖ := by
    have hh := Complex.abs_im_le_norm (s-1)
    rw [Complex.sub_im, Complex.one_im, sub_zero, him] at hh
    linarith [(le_abs_self (t+w.im)).trans hh]
  have hnorm : ‖s‖ ≤ 2*t := by
    calc
      ‖s‖ ≤ ‖center t‖ + ‖w‖ := norm_add_le _ _
      _ ≤ (2+t)+7/4 := by
        apply add_le_add _ hw
        calc
          ‖center t‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ)*Complex.I‖ := norm_add_le _ _
          _ = 2+t := by simp [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      _ ≤ 2*t := by linarith
  have hdom : s ∈ zetaAbelContinuationDomain := by
    apply mem_zetaAbelContinuationDomain_of_re hne
    change (1/10 : ℝ) < s.re
    linarith
  have hinv : ‖1/(s-1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact (div_le_iff₀ (by linarith : 0 < ‖s-1‖)).2 (by linarith)
  have hquot : ‖s‖ / s.re ≤ 8*t := by
    apply (div_le_iff₀ (by linarith : 0 < s.re)).2
    have h := mul_nonneg (show 0 ≤ 8*t by positivity) (sub_nonneg.mpr hre)
    nlinarith
  change ‖riemannZeta s‖ ≤ 10*t^(1 : ℝ)
  rw [Real.rpow_one]
  have hz := norm_riemannZeta_le s hdom
  linarith

/-- No analytic hypotheses other than RH in the theorem statement.
This is a candidate, not yet a compiled proof. -/
theorem lindelof_of_riemann_hypothesis :
    RiemannHypothesis → CriticalLineLindelof :=
  lindelof_from_RH_and_zeta_bounds zeta_center_bounds zeta_inner_bound zeta_outer_linear_pnt

#print axioms zeta_outer_linear_pnt
#print lindelof_of_riemann_hypothesis
#print axioms lindelof_of_riemann_hypothesis
end
end LindelofDisks
