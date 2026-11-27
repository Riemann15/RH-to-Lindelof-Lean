import FirstInterpolation

namespace LindelofDisks
noncomputable section

/-- Small log bound by Borel--Carathéodory inside absolute convergence.
This avoids the need to formalize a logarithmic Euler product. -/
theorem small_log_of_zeta (hC : CenterBounds) (hI : InnerZetaBound) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 2 ≤ t → ∀ g : ℂ → ℂ,
      NormalizedLog t g → ∀ w : ℂ, ‖w‖ ≤ (1/4 : ℝ) → ‖g w‖ ≤ A := by
  obtain ⟨D, hD, hDb⟩ := hI
  let M := Real.log (4*D)
  have hM : 0 < M := Real.log_pos (by linarith)
  refine ⟨2*M, by positivity, ?_⟩
  intro t ht g hg w hw
  have hd : DifferentiableOn ℂ g (Metric.ball 0 (1/2 : ℝ)) := by
    apply hg.1.mono
    exact Metric.ball_subset_ball (by norm_num)
  have hRe (z : ℂ) (hz : ‖z‖ < (1/2 : ℝ)) : (g z).re ≤ M :=
    log_re_le hg (hC t ht).1 (by linarith) (by linarith) (hDb t ht z hz.le)
  have h := bc_uniform hM (by norm_num : (0 : ℝ) ≤ 1/4)
    (by norm_num : (1/4 : ℝ) < 1/2) hd hg.2.1 hRe hw
  convert h using 1 <;> ring

/-- Large log bound from the ordinary linear zeta growth bound. -/
theorem large_log_of_zeta (hC : CenterBounds) (hO : OuterLinear) :
    ∀ R : ℝ, 0 < R → R < 3/2 → ∃ B T : ℝ, 0 < B ∧ 2 ≤ T ∧
      ∀ t : ℝ, T ≤ t → ∀ g : ℂ → ℂ, NormalizedLog t g →
      ∀ w : ℂ, ‖w‖ ≤ R → ‖g w‖ ≤ B*Real.log t := by
  intro R hR hRmax
  obtain ⟨D, U, hD, hU, hDb⟩ := hO
  let E := max 1 D
  have hE : 1 ≤ E := le_max_left _ _
  let S := (R+3/2)/2
  have hRS : R < S := by dsimp [S]; linarith
  have hS : S < 3/2 := by dsimp [S]; linarith
  let L := Real.log (4*E)
  have hL : 0 < L := Real.log_pos (by linarith)
  let B := 2*(L+1)*R/(S-R)
  have hB : 0 < B := by
    dsimp [B]
    exact div_pos (by positivity) (sub_pos.mpr hRS)
  refine ⟨B, max 2 (max U (Real.exp 1)), hB, le_max_left _ _, ?_⟩
  intro t ht g hg w hw
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have htU : U ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hte : Real.exp 1 ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have ht0 : 0 < t := by linarith
  have hlog : 1 ≤ Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hte
  have hlog0 : 0 < Real.log t := by linarith
  let M := (L+1)*Real.log t
  have hM : 0 < M := by dsimp [M]; positivity
  have hd : DifferentiableOn ℂ g (Metric.ball 0 S) :=
    hg.1.mono (Metric.ball_subset_ball hS.le)
  have hRe (z : ℂ) (hz : ‖z‖ < S) : (g z).re ≤ M := by
    have hbound : ‖zetaDisk t z‖ ≤ E*t := by
      have hb := hDb t htU z (by linarith)
      rw [Real.rpow_one] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht0.le)
    calc
      _ ≤ Real.log (4*(E*t)) := log_re_le hg (hC t ht2).1 (hz.trans hS)
        (by positivity) hbound
      _ = L + Real.log t := by
        rw [← mul_assoc, Real.log_mul (by positivity : 4*E ≠ 0) ht0.ne']
      _ ≤ M := by
        dsimp [M]
        nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hlog)]
  have h := bc_uniform hM hR.le hRS hd hg.2.1 hRe hw
  calc
    _ ≤ 2*M*R/(S-R) := h
    _ = B*Real.log t := by dsimp [M, B]; ring

/-- All complex-analytic steps are now supplied as proof drafts. Only
three concrete zeta estimates remain inputs. This is NOT a theorem
from RH alone until those inputs have their own kernel-checked proofs. -/
theorem lindelof_from_RH_and_zeta_bounds
    (hC : CenterBounds) (hI : InnerZetaBound) (hO : OuterLinear) :
    RiemannHypothesis → CriticalLineLindelof := by
  have hL : RiemannHypothesis → ∀ t : ℝ, 2 ≤ t →
      ∃ g : ℂ → ℂ, NormalizedLog t g := by
    intro hRH t ht
    exact normalizedLog_of_RH hRH ht critical_ball_simplyConnected
  have hS := sublog_of_log_bounds threeCircles_proof hL
    (small_log_of_zeta hC hI) (large_log_of_zeta hC hO)
  exact rh_to_lindelof_from_components hS hC hO threeCircles_proof

end
end LindelofDisks
