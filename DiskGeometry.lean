import Mathlib.Tactic.FunProp
import LindelofCore

namespace LindelofDisks
noncomputable section

 def center (t : ℝ) : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
 def zetaDisk (t : ℝ) (w : ℂ) : ℂ := riemannZeta (center t + w)

/-- The enlarged disk stays in the right half-plane. -/
theorem outer_re_lower (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ (7/4 : ℝ)) :
    (1/4 : ℝ) ≤ (center t + w).re := by
  have h := (abs_le.mp (Complex.abs_re_le_norm w)).1
  have he : (center t + w).re = 2 + w.re := by
    simp [center, Complex.add_re, Complex.mul_re]
  rw [he]
  linarith

/-- The outer disk avoids the pole at 1, independently of RH. -/
theorem outer_ne_pole {t : ℝ} (ht : 2 ≤ t) {w : ℂ}
    (hw : ‖w‖ ≤ (7/4 : ℝ)) : center t + w ≠ 1 := by
  intro heq
  have h := (abs_le.mp (Complex.abs_im_le_norm w)).1
  have hi := congrArg Complex.im heq
  simp [center, Complex.add_im, Complex.mul_im] at hi
  linarith

/-- Holomorphy on the closed outer disk, via Mathlib's zeta theorem. -/
theorem outer_differentiableOn {t : ℝ} (ht : 2 ≤ t) :
    DifferentiableOn ℂ (zetaDisk t) (Metric.closedBall 0 (7/4 : ℝ)) := by
  intro w hw
  have hn : ‖w‖ ≤ (7/4 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hz := differentiableAt_riemannZeta (outer_ne_pole ht hn)
  have ha : DifferentiableAt ℂ (fun u : ℂ => center t + u) w :=
    by fun_prop
  exact (hz.comp w ha).differentiableWithinAt

/-- All the radii in the two-stage argument are strictly ordered. -/
theorem radii_order {δ : ℝ} (hd : 0 < δ) (hsmall : δ < 1/4) :
    (0 : ℝ) < 1/2 ∧ (1/2 : ℝ) < 3/2-2*δ ∧
      3/2-2*δ < 3/2-δ ∧ 3/2-δ < 3/2-δ/2 ∧
      3/2-δ/2 < 3/2 ∧ (3/2 : ℝ) < 7/4 := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))) <;> linarith

end
end LindelofDisks
