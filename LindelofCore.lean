import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# RH to Lindelof: explicit formalization boundary

Author: Rafik Zeraoulia

STATUS: UNCOMPILED Lean draft.  This file contains no `sorry` and declares no
axioms.  This foundational module alone does not prove RH implies Lindelof:
`CriticalDiskEstimate` is an outstanding analytic proof obligation.
The lemmas below establish elementary consequences or a conditional reduction.
-/

namespace LindelofDisks

noncomputable section

/-- The usual positive-height formulation of the Lindelof hypothesis. -/
def CriticalLineLindelof : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C T : ℝ, 0 < C ∧ 1 ≤ T ∧
      ∀ t : ℝ, T ≤ t →
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * t ^ ε

/-- Stronger disk estimate that the two Hadamard interpolations must establish
from RH.  Later modules attempt to derive this statement. -/
def CriticalDiskEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C T : ℝ, 0 < C ∧ 1 ≤ T ∧
      ∀ t : ℝ, T ≤ t →
        ∀ w : ℂ, ‖w‖ ≤ (3 / 2 : ℝ) →
          ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I + w)‖ ≤ C * t ^ ε

/-- The contact point `w = -3/2` on the larger closed disk is on the
critical line.  This proves the final specialization once the analytic disk
estimate is available. -/
theorem lindelof_of_disk_estimate
    (hDisk : CriticalDiskEstimate) : CriticalLineLindelof := by
  intro ε hε
  obtain ⟨C, T, hC, hT, hBound⟩ := hDisk ε hε
  refine ⟨C, T, hC, hT, ?_⟩
  intro t ht
  have hpoint :
      ((2 : ℂ) + (t : ℂ) * Complex.I + (-(3 / 2 : ℂ))) =
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    ring
  have hnorm : ‖(-(3 / 2 : ℂ))‖ ≤ (3 / 2 : ℝ) := by
    norm_num
  simpa only [hpoint] using hBound t ht (-(3 / 2 : ℂ)) hnorm

/-- Elementary exponent budget used for the second interpolation: if the
outer interpolation weight is small, the final exponent is at most epsilon.
This is purely real algebra; it does not implement Hadamard's theorem. -/
theorem exponent_budget {ε weight : ℝ} (hε : 0 < ε)
    (hweight : 0 ≤ weight) (hsmall : 2 * weight ≤ ε / 2) :
    (ε / 2) * (1 - weight) + 2 * weight ≤ ε := by
  have hnonneg : 0 ≤ (ε / 2) * weight :=
    mul_nonneg (le_of_lt (half_pos hε)) hweight
  nlinarith

/-- A genuine RH consequence: zero-freeness strictly to the right of the
critical line.  It is used before constructing a holomorphic logarithm on
the radius-3/2 disk. -/
theorem zeta_ne_zero_of_half_lt_re
    (hRH : RiemannHypothesis) {s : ℂ}
    (hs : (1 / 2 : ℝ) < s.re) : riemannZeta s ≠ 0 := by
  intro hz
  by_cases htriv : ∃ n : ℕ, s = -2 * (n + 1)
  · rcases htriv with ⟨n, rfl⟩
    have hneg : ((-2 * ((n : ℂ) + 1) : ℂ).re) < 0 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
      simp [Complex.mul_re, Complex.add_re] <;> linarith
    linarith
  · have hone : s ≠ 1 := by
      intro heq
      subst s
      exact riemannZeta_one_ne_zero hz
    have hline := hRH s hz htriv hone
    linarith

/-- Under RH, zeta has no zeros in the open disk of radius 3/2
around `2 + it`.  This is a zero statement only; to obtain a holomorphic
logarithm, one must also exclude the pole at `1` (e.g. by `t ≥ 2`). -/
theorem zeta_ne_zero_on_open_disk
    (hRH : RiemannHypothesis) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ < (3 / 2 : ℝ)) :
    riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I + w) ≠ 0 := by
  apply zeta_ne_zero_of_half_lt_re hRH
  have hreal := Complex.abs_re_le_norm w
  have hlow : -(3 / 2 : ℝ) < w.re := by
    have hleft := (abs_le.mp hreal).1
    linarith
  have hhalf : (1 / 2 : ℝ) < 2 + w.re := by
    linarith
  simpa [Complex.add_re, Complex.mul_re] using hhalf

end

end LindelofDisks
