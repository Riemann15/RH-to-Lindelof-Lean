import ZetaAssembly
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

set_option maxHeartbeats 2000000

namespace LindelofDisks
noncomputable section

/-- Norm of an individual Dirichlet series term. -/
theorem dirichlet_term_norm (n : ℕ) (s : ℂ) :
    ‖1 / ((n : ℂ) + 1)^s‖ = 1 / ((n : ℝ) + 1)^s.re := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  rw [norm_div, norm_one]
  congr 1
  simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
    (Complex.norm_cpow_eq_rpow_re_of_pos hp s)

/-- Basel's sum after removing its zero and unit terms. -/
theorem basel_tail : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2)^2)
    (Real.pi^2/6 - 1) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n : ℝ)^2)
    (g := Real.pi^2/6) 2).2 hasSum_zeta_two
  simpa [Finset.sum_range_succ, Nat.cast_add] using h

/-- Absolute convergence at real part 2 gives a uniform center estimate,
using the already formalized Basel evaluation instead of a new tail lemma. -/
theorem zeta_center_bounds : CenterBounds := by
  intro t ht
  let s := center t
  have hre : s.re = 2 := by simp [s, center, Complex.add_re, Complex.mul_re]
  let a : ℕ → ℂ := fun n => 1 / ((n : ℂ)+1)^s
  have hsum : Summable a := by
    have h : Summable (fun n : ℕ => 1 / (n : ℂ)^s) :=
      Complex.summable_one_div_nat_cpow.mpr (by linarith)
    simpa only [a, Nat.cast_add, Nat.cast_one] using ((summable_nat_add_iff 1).2 h)
  have hz : riemannZeta s = 1 + ∑' n : ℕ, a (n+1) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith : 1 < s.re)]
    change (∑' n, a n) = _
    rw [hsum.tsum_eq_zero_add]
    simp [a]
  have hn : ‖∑' n : ℕ, a (n+1)‖ ≤ Real.pi^2/6 - 1 := by
    apply tsum_of_norm_bounded basel_tail
    intro n
    dsimp [a]
    rw [dirichlet_term_norm, hre]
    push_cast
    rw [show (n : ℝ)+1+1 = (n : ℝ)+2 by ring]
    rw [Real.rpow_two]
  have hp : Real.pi^2/6 - 1 ≤ (3/4 : ℝ) := by
    have hπ : Real.pi ≤ (3.2 : ℝ) := by linarith [Real.pi_lt_d2]
    nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr hπ) (show 0 ≤ 3.2 + Real.pi by positivity)]
  have hdiff : ‖riemannZeta s - 1‖ ≤ (3/4 : ℝ) := by
    rw [hz, add_sub_cancel_left]
    exact hn.trans hp
  have hlow := norm_sub_norm_le (1 : ℂ) (riemannZeta s)
  rw [norm_sub_rev, norm_one] at hlow
  have hu := norm_add_le (riemannZeta s - 1) (1 : ℂ)
  rw [sub_add_cancel, norm_one] at hu
  have hl : (1/4 : ℝ) ≤ ‖riemannZeta s‖ := by linarith
  have hh : ‖riemannZeta s‖ ≤ 2 := by linarith
  simpa [zetaDisk, s] using And.intro hl hh

/-- A finite positive p-series majorant suffices; no explicit evaluation
at 3/2 is needed by the existing logarithm argument. -/
theorem zeta_inner_bound : InnerZetaBound := by
  let b : ℕ → ℝ := fun n => 1 / ((n : ℝ)+1)^(3/2 : ℝ)
  have hb : Summable b := by
    have h := (Real.summable_one_div_nat_add_rpow 1 (3/2)).2 (by norm_num)
    convert h using 1
    funext n
    dsimp [b]
    rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
  refine ⟨max 1 (∑' n, b n), le_max_left _ _, ?_⟩
  intro t ht w hw
  let s := center t + w
  have hre : (3/2 : ℝ) ≤ s.re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm w)).1
    have he : s.re = 2 + w.re := by simp [s, center, Complex.add_re, Complex.mul_re]
    rw [he]
    linarith
  change ‖riemannZeta s‖ ≤ _
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith : 1 < s.re)]
  apply le_trans _ (le_max_right _ _)
  apply tsum_of_norm_bounded hb.hasSum
  intro n
  rw [dirichlet_term_norm]
  dsimp [b]
  have hx : (1 : ℝ) ≤ (n : ℝ)+1 := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    linarith
  apply one_div_le_one_div_of_le (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le hx hre

#print axioms zeta_center_bounds
#print axioms zeta_inner_bound
end
end LindelofDisks
