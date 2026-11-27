import AnalyticObligations
import ThreeCirclesProof
import LogBranch

namespace LindelofDisks
open Filter Set
open scoped Topology
noncomputable section

/-- Fixed-radius bound in the absolutely convergent Dirichlet series region.
This is still an explicit numerical-analytic obligation. -/
def InnerZetaBound : Prop := ∃ D : ℝ, 1 ≤ D ∧
  ∀ t : ℝ, 2 ≤ t → ∀ w : ℂ, ‖w‖ ≤ (1/2 : ℝ) → ‖zetaDisk t w‖ ≤ D

/-- Recover an upper bound for the real part of a logarithm from an upper
bound for zeta and a positive lower bound at the center. -/
theorem log_re_le {t : ℝ} {g : ℂ → ℂ} (hg : NormalizedLog t g)
    (hc : (1/4 : ℝ) ≤ ‖zetaDisk t 0‖) {w : ℂ} (hw : ‖w‖ < (3/2 : ℝ))
    {D : ℝ} (hD : 0 < D) (hb : ‖zetaDisk t w‖ ≤ D) :
    (g w).re ≤ Real.log (4*D) := by
  have hcpos : 0 < ‖zetaDisk t 0‖ := by linarith
  have he := congrArg norm (hg.2.2 w hw)
  rw [Complex.norm_exp, norm_div] at he
  apply Real.exp_le_exp.mp
  rw [Real.exp_log (by positivity : 0 < 4*D), he]
  apply (div_le_iff₀ hcpos).2
  nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hc)]

/-- Power of a logarithm is eventually bounded by any positive multiple
of that logarithm; use a concrete threshold, avoiding filter uniformity
issues. -/
theorem sublog_eventually {K θ η : ℝ} (hK : 0 < K) (hθ : θ < 1)
    (hη : 0 < η) : ∃ T : ℝ, 2 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      K*(Real.log t)^θ ≤ η*Real.log t := by
  let d : ℝ := 1-θ
  have hd : 0 < d := by dsimp [d]; linarith
  let Q : ℝ := (K/η)^(1/d)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨max 2 (Real.exp Q), le_max_left _ _, ?_⟩
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) ht)
  have hq : Q ≤ Real.log t := by
    rw [← Real.log_exp Q]
    exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) ht)
  have hx : 0 < Real.log t := hQ.trans_le hq
  have hpow := Real.rpow_le_rpow hQ.le hq hd.le
  have hQpow : Q^d = K/η := by
    dsimp [Q]
    rw [← Real.rpow_mul (by positivity : 0 ≤ K/η)]
    rw [one_div, inv_mul_cancel₀ hd.ne', Real.rpow_one]
  rw [hQpow] at hpow
  have hmul : K ≤ η*(Real.log t)^d := by
    have h := (div_le_iff₀ hη).1 hpow
    linarith
  calc
    _ ≤ (η*(Real.log t)^d)*(Real.log t)^θ :=
      mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hx.le _)
    _ = η*((Real.log t)^d*(Real.log t)^θ) := by ring
    _ = η*Real.log t := by
      rw [← Real.rpow_add hx, show d+θ = 1 by dsimp [d]; ring, Real.rpow_one]

/-- First interpolation from two uniform log estimates. The hypotheses
are ordinary radius-dependent bounds, not a subpower estimate in disguise. -/
theorem sublog_of_log_bounds (hCircles : ThreeCircles)
    (hLog : RiemannHypothesis → ∀ t : ℝ, 2 ≤ t → ∃ g : ℂ → ℂ,
      NormalizedLog t g)
    (hSmall : ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 2 ≤ t → ∀ g : ℂ → ℂ,
      NormalizedLog t g → ∀ w : ℂ, ‖w‖ ≤ (1/4 : ℝ) → ‖g w‖ ≤ A)
    (hLarge : ∀ R : ℝ, 0 < R → R < 3/2 → ∃ B T : ℝ, 0 < B ∧ 2 ≤ T ∧
      ∀ t : ℝ, T ≤ t → ∀ g : ℂ → ℂ, NormalizedLog t g →
      ∀ w : ℂ, ‖w‖ ≤ R → ‖g w‖ ≤ B*Real.log t) : SublogFromRH := by
  intro hRH r hr hrs η hη
  let s : ℝ := max r 1
  let R : ℝ := (s+3/2)/2
  have hrs' : r ≤ s := le_max_left _ _
  have hs1 : 1 ≤ s := le_max_right _ _
  have hs : s < 3/2 := max_lt hrs (by norm_num)
  have hsr : s < R := by dsimp [R]; linarith
  have hR : R < 3/2 := by dsimp [R]; linarith
  have hR0 : 0 < R := by linarith
  have hsmall : (1/4 : ℝ) < s := by linarith
  let θ := circleWeight (1/4) s R
  have hθ0 : 0 < θ := by
    unfold θ circleWeight
    apply div_pos <;> apply Real.log_pos <;> linarith
  have hθ1 : θ < 1 := by
    unfold θ circleWeight
    have hd : 0 < Real.log (R/(1/4 : ℝ)) := Real.log_pos (by linarith)
    apply (div_lt_iff₀ hd).2
    rw [one_mul]
    apply Real.log_lt_log <;> linarith
  obtain ⟨A, hA, hAb⟩ := hSmall
  obtain ⟨B, T, hB, hT, hBb⟩ := hLarge R hR0 hR
  let K := A^(1-θ)*B^θ
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨U, hU, hUb⟩ := sublog_eventually hK hθ1 hη
  refine ⟨max T U, le_trans hT (le_max_left _ _), ?_⟩
  intro t ht
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have htU : U ≤ t := le_trans (le_max_right _ _) ht
  have ht2 : 2 ≤ t := hT.trans htT
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  obtain ⟨g, hg⟩ := hLog hRH t ht2
  have hd : DifferentiableOn ℂ g (Metric.closedBall 0 R) := by
    apply hg.1.mono
    intro w hw
    have hw' : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw'.trans_lt hR
  refine ⟨g, hg, ?_⟩
  intro w hw
  have hi := hCircles g (1/4) s R A (B*Real.log t) (by norm_num)
    hsmall hsr hA (by positivity) hd (hAb t ht2 g hg) (hBb t htT g hg)
    w (hw.trans hrs')
  change ‖g w‖ ≤ A^(1-θ)*(B*Real.log t)^θ at hi
  rw [Real.mul_rpow hB.le hlog.le] at hi
  calc
    ‖g w‖ ≤ A^(1-θ)*(B^θ*(Real.log t)^θ) := hi
    _ = K*(Real.log t)^θ := by dsimp [K]; ring
    _ ≤ η*Real.log t := hUb t htU

end
end LindelofDisks
