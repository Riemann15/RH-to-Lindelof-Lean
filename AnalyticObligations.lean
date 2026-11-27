import LogBounds
import Interpolation

namespace LindelofDisks
noncomputable section

/-- The explicit output of the first interpolation and the sublog limit.
No claim of a proof of this proposition is made. -/
def SublogFromRH : Prop := RiemannHypothesis →
  ∀ r : ℝ, 0 < r → r < 3/2 → ∀ η : ℝ, 0 < η →
    ∃ T : ℝ, 2 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      ∃ g : ℂ → ℂ, NormalizedLog t g ∧
        ∀ w : ℂ, ‖w‖ ≤ r → ‖g w‖ ≤ η * Real.log t

/-- Only the upper bound is needed in exponentiation. A positive lower
bound on the same value is needed earlier for the logarithm. -/
def CenterBounds : Prop := ∀ t : ℝ, 2 ≤ t →
  (1/4 : ℝ) ≤ ‖zetaDisk t 0‖ ∧ ‖zetaDisk t 0‖ ≤ 2

/-- Convert sublog growth into a uniform subpower zeta bound. -/
theorem interior_of_sublog (hRH : RiemannHypothesis)
    (hLog : SublogFromRH) (hCenter : CenterBounds) : InteriorSubpower := by
  intro r hr hrs η hη
  obtain ⟨T, hT, hlog⟩ := hLog hRH r hr hrs η hη
  refine ⟨2, T, by norm_num, by linarith, ?_⟩
  intro t ht w hw
  have ht2 : 2 ≤ t := le_trans hT ht
  have ht0 : 0 < t := by linarith
  obtain ⟨g, hg, hb⟩ := hlog t ht
  have hc := hCenter t ht2
  have hn : zetaDisk t 0 ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hc
    linarith [hc.1]
  calc
    ‖zetaDisk t w‖ ≤ ‖zetaDisk t 0‖ * Real.exp ‖g w‖ :=
      zeta_bound_of_log hg hn (lt_of_le_of_lt hw hrs)
    _ ≤ 2 * Real.exp (η * Real.log t) :=
      mul_le_mul hc.2 (Real.exp_le_exp.mpr (hb w hw)) (Real.exp_nonneg _) (by norm_num)
    _ = 2*t^η := by
      rw [Real.rpow_def_of_pos ht0, mul_comm (Real.log t) η]

/-- Revised modular interface; each mathematical premise must be discharged
before an unconditional corollary can be reported. -/
theorem rh_to_disk_from_components (hLog : SublogFromRH)
    (hCenter : CenterBounds) (hOuter : OuterLinear) (hCircles : ThreeCircles) :
    RiemannHypothesis → CriticalDiskEstimate := by
  intro hRH
  exact disk_of_interior (interior_of_sublog hRH hLog hCenter) hOuter hCircles

 def RHtoDiskAnalyticGoal : Prop := RiemannHypothesis → CriticalDiskEstimate
 def RHtoLindelofGoal : Prop := RiemannHypothesis → CriticalLineLindelof

 theorem rh_to_lindelof_from_components (hLog : SublogFromRH)
    (hCenter : CenterBounds) (hOuter : OuterLinear) (hCircles : ThreeCircles) :
    RHtoLindelofGoal := by
  intro hRH
  exact lindelof_of_disk_estimate (rh_to_disk_from_components hLog hCenter hOuter hCircles hRH)

end
end LindelofDisks
