import Mathlib.Tactic.FunProp
import LogBounds
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace LindelofDisks
open Filter Set
open scoped Topology
noncomputable section

/-- Promote a continuous exponential lift to a holomorphic lift. Locally
subtract its value at the base point before taking the principal log.
The shifted argument is near 1, so no global branch-cut claim is needed. -/
theorem differentiableOn_of_exp_lift {U : Set ℂ} (hU : IsOpen U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hg : ContinuousOn g U) (he : EqOn (Complex.exp ∘ g) f U) :
    DifferentiableOn ℂ g U := by
  intro x hx
  have hgc : ContinuousAt g x := (hg x hx).continuousAt (hU.mem_nhds hx)
  have hfd : DifferentiableAt ℂ f x := (hf x hx).differentiableAt (hU.mem_nhds hx)
  have hfx : f x ≠ 0 := by
    rw [← he hx]
    exact Complex.exp_ne_zero _
  let q : ℂ → ℂ := fun y => f y / f x
  have hq : DifferentiableAt ℂ q x := hfd.div_const _
  have hqx : q x = 1 := div_self hfx
  have hslit : q x ∈ Complex.slitPlane := by
    rw [hqx]
    exact Complex.one_mem_slitPlane
  have hd : DifferentiableAt ℂ (fun y => g x + Complex.log (q y)) x := by
    have hcst : DifferentiableAt ℂ (fun _ : ℂ => g x) x := by fun_prop
    exact hcst.add ((Complex.differentiableAt_log hslit).comp x hq)
  have hc : ContinuousAt (fun y => (g y - g x).im) x :=
    Complex.continuous_im.continuousAt.comp (hgc.sub continuousAt_const)
  have hnear : ∀ᶠ y in 𝓝 x, (g y - g x).im ∈ Ioo (-Real.pi) Real.pi := by
    apply hc.preimage_mem_nhds
    apply Ioo_mem_nhds <;> simp [Real.pi_pos]
  have heq : (fun y => g x + Complex.log (q y)) =ᶠ[𝓝 x] g := by
    filter_upwards [hnear, hU.mem_nhds hx] with y hy hyU
    have hratio : q y = Complex.exp (g y - g x) := by
      dsimp [q]
      rw [← he hyU, ← he hx, Complex.exp_sub] <;> rfl
    rw [hratio, Complex.log_exp hy.1 hy.2.le]
    abel
  exact (hd.congr_of_eventuallyEq heq.symm).differentiableWithinAt

/-- The open zero-free disk admits a normalized holomorphic logarithm.
The simply-connectedness witness is explicit, separated from analytic work
so the API can be independently tested. -/
theorem normalizedLog_of_RH (hRH : RiemannHypothesis) {t : ℝ} (ht : 2 ≤ t)
    (hsc : IsSimplyConnected (Metric.ball (0 : ℂ) (3/2 : ℝ))) :
    ∃ g : ℂ → ℂ, NormalizedLog t g := by
  let U := Metric.ball (0 : ℂ) (3/2 : ℝ)
  have hU : IsOpen U := Metric.isOpen_ball
  have h0 : (0 : ℂ) ∈ U := by simp [U]
  have hnorm (w : ℂ) (hw : w ∈ U) : ‖w‖ < (3/2 : ℝ) := by
    simpa [U, Metric.mem_ball, dist_eq_norm] using hw
  have hne (w : ℂ) (hw : w ∈ U) : zetaDisk t w ≠ 0 :=
    zeta_ne_zero_on_open_disk hRH t (hnorm w hw)
  have hd : DifferentiableOn ℂ (zetaDisk t) U := by
    apply (outer_differentiableOn ht).mono
    intro w hw
    have hn := hnorm w hw
    have hh : ‖w‖ ≤ (7/4 : ℝ) := by linarith
    simpa [Metric.mem_closedBall, dist_eq_norm] using hh
  have hn : (0 : ℂ) ∉ zetaDisk t '' U := by
    rintro ⟨w, hw, he⟩
    exact hne w hw he
  obtain ⟨g, hg, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hU hd.continuousOn hn
  have hgd := differentiableOn_of_exp_lift hU hd hg he
  refine ⟨fun w => g w - g 0, hgd.sub_const _, by simp, ?_⟩
  intro w hw
  have hwU : w ∈ U := by simpa [U, Metric.mem_ball, dist_eq_norm] using hw
  rw [Complex.exp_sub]
  exact congrArg₂ (· / ·) (he hwU) (he h0)

/-- Contractibility of a nonempty convex disk supplies simple connectedness. -/
theorem critical_ball_simplyConnected : IsSimplyConnected (Metric.ball (0 : ℂ) (3/2 : ℝ)) := by
  have hne : (Metric.ball (0 : ℂ) (3/2 : ℝ)).Nonempty := ⟨0, by simp⟩
  letI : ContractibleSpace (Metric.ball (0 : ℂ) (3/2 : ℝ)) :=
    (convex_ball (0 : ℂ) (3/2 : ℝ)).contractibleSpace hne
  exact SimplyConnectedSpace.ofContractible _

end
end LindelofDisks
