import Interpolation
import Mathlib.Analysis.Complex.Hadamard

namespace LindelofDisks
open Set Complex.HadamardThreeLines
noncomputable section

/-- Disk version of three circles. For each target w, scale the entire
strip into the disk with φ(z) = w * exp(z - log s). This avoids using
maximizers, compactness of circles or monotonicity of the interpolant.
Source draft: requires Lean compilation against the pinned Mathlib. -/
theorem threeCircles_proof : ThreeCircles := by
  intro f r s R A B hr hrs hsR hA hB hf ha hb w hw
  have hs : 0 < s := hr.trans hrs
  have hR : 0 < R := hs.trans hsR
  let l := Real.log r
  let u := Real.log R
  let m := Real.log s
  have hlm : l < m := Real.log_lt_log hr hrs
  have hmu : m < u := Real.log_lt_log hs hsR
  have hlu : l < u := hlm.trans hmu
  let φ : ℂ → ℂ := fun z => w * Complex.exp (z - (m : ℂ))
  let F : ℂ → ℂ := f ∘ φ
  have hφ : Differentiable ℂ φ := by
    unfold φ
    fun_prop
  have hnorm (z : ℂ) : ‖φ z‖ = ‖w‖ * Real.exp (z.re - m) := by
    simp [φ, norm_mul, Complex.norm_exp, Complex.sub_re]
  have hscale (z : ℂ) (q : ℝ) (hq : 0 < q) (hz : z.re ≤ Real.log q) :
      ‖φ z‖ ≤ q := by
    rw [hnorm]
    calc
      _ ≤ s * Real.exp (Real.log q - m) :=
        mul_le_mul hw (Real.exp_le_exp.mpr (sub_le_sub_right hz m))
          (Real.exp_nonneg _) hs.le
      _ = q := by
        dsimp [m]
        rw [Real.exp_sub, Real.exp_log hq, Real.exp_log hs]
        field_simp
  have hclosed : IsClosed (verticalClosedStrip l u) := by
    unfold verticalClosedStrip
    exact isClosed_Icc.preimage Complex.continuous_re
  have hsub : verticalStrip l u ⊆ verticalClosedStrip l u := by
    intro z hz
    exact ⟨hz.1.le, hz.2.le⟩
  have hcl : closure (verticalStrip l u) ⊆ verticalClosedStrip l u := by
    rw [← hclosed.closure_eq]
    exact closure_mono hsub
  have hmap : Set.MapsTo φ (closure (verticalStrip l u)) (Metric.closedBall 0 R) := by
    intro z hz
    have hz' := hcl hz
    have h := hscale z R hR hz'.2
    simpa [Metric.mem_closedBall, dist_eq_norm] using h
  have hd : DiffContOnCl ℂ F (verticalStrip l u) :=
    (hf.comp hφ.differentiableOn hmap).diffContOnCl
  have hbounded : BddAbove (norm ∘ F '' verticalClosedStrip l u) := by
    refine ⟨B, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact hb (φ z) (hscale z R hR hz.2)
  have hleft : ∀ z ∈ Complex.re ⁻¹' {l}, ‖F z‖ ≤ A := by
    intro z hz
    have he : z.re = l := hz
    exact ha (φ z) (hscale z r hr he.le)
  have hright : ∀ z ∈ Complex.re ⁻¹' {u}, ‖F z‖ ≤ B := by
    intro z hz
    have he : z.re = u := hz
    exact hb (φ z) (hscale z R hR he.le)
  have hm : (m : ℂ) ∈ verticalClosedStrip l u := by
    change l ≤ (m : ℂ).re ∧ (m : ℂ).re ≤ u
    simpa using And.intro hlm.le hmu.le
  have h := norm_le_interp_of_mem_verticalClosedStrip' hlu hm hd hbounded hleft hright
  have hwgt : (m-l)/(u-l) = circleWeight r s R := by
    unfold circleWeight
    dsimp [l, u, m]
    rw [Real.log_div hs.ne' hr.ne', Real.log_div hR.ne' hr.ne']
  simpa [F, φ, hwgt] using h

end
end LindelofDisks
