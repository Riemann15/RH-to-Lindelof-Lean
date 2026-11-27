import DiskGeometry
import Mathlib.Analysis.Complex.BorelCaratheodory

namespace LindelofDisks
noncomputable section

/-- A normalized analytic logarithm of the zeta ratio; existence is a
separate analytic obligation, not an axiom. -/
def NormalizedLog (t : ℝ) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (Metric.ball 0 (3/2 : ℝ)) ∧ g 0 = 0 ∧
  ∀ w : ℂ, ‖w‖ < (3/2 : ℝ) →
    Complex.exp (g w) = zetaDisk t w / zetaDisk t 0

/-- Apply the actual Mathlib Borel-Carathéodory theorem, then bound the
radial factor uniformly on a smaller closed disk. -/
theorem bc_uniform {g : ℂ → ℂ} {M r R : ℝ}
    (hM : 0 < M) (hr : 0 ≤ r) (hrr : r < R)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (hzero : g 0 = 0)
    (hre : ∀ w : ℂ, ‖w‖ < R → (g w).re ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖g w‖ ≤ 2*M*r/(R-r) := by
  have hR : 0 < R := lt_of_le_of_lt hr hrr
  have hmem : w ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_eq_norm] using (lt_of_le_of_lt hw hrr)
  have hm : Set.MapsTo g (Metric.ball 0 R) {z : ℂ | z.re ≤ M} := by
    intro z hz
    exact hre z (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  have hb := Complex.borelCaratheodory_zero hM hg hm hR hmem hzero
  have hd1 : 0 < R - ‖w‖ := by linarith
  have hd2 : 0 < R - r := sub_pos.mpr hrr
  apply hb.trans
  apply (div_le_div_iff₀ hd1 hd2).2
  have hmul := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*M*R by positivity)
  nlinarith only [hmul]

/-- The exponential identity gives a bound for zeta, without choosing a
principal logarithm on a disk that might cross its branch cut. -/
theorem zeta_bound_of_log {t : ℝ} {g : ℂ → ℂ} (hg : NormalizedLog t g)
    (hc : zetaDisk t 0 ≠ 0) {w : ℂ} (hw : ‖w‖ < (3/2 : ℝ)) :
    ‖zetaDisk t w‖ ≤ ‖zetaDisk t 0‖ * Real.exp ‖g w‖ := by
  have he := hg.2.2 w hw
  have hprod : Complex.exp (g w) * zetaDisk t 0 = zetaDisk t w := by
    rw [he, div_mul_cancel₀ _ hc]
  calc
    ‖zetaDisk t w‖ = Real.exp (g w).re * ‖zetaDisk t 0‖ := by
      rw [← hprod, norm_mul, Complex.norm_exp]
    _ ≤ Real.exp ‖g w‖ * ‖zetaDisk t 0‖ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        ((abs_le.mp (Complex.abs_re_le_norm (g w))).2)) (norm_nonneg _)
    _ = _ := mul_comm _ _

end
end LindelofDisks
