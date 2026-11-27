import DiskGeometry

namespace LindelofDisks
noncomputable section

/-- Uniform disk bounds with real exponents, with a single threshold per
radius and exponent, independent of the point in the disk. -/
def DiskPowerBound (r p : ℝ) : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ t →
    ∀ w : ℂ, ‖w‖ ≤ r → ‖zetaDisk t w‖ ≤ C * t ^ p

 def InteriorSubpower : Prop :=
  ∀ r : ℝ, 0 < r → r < 3/2 → ∀ p : ℝ, 0 < p → DiskPowerBound r p

 def OuterLinear : Prop := DiskPowerBound (7/4) 1

 def circleWeight (r s R : ℝ) : ℝ := Real.log (s/r) / Real.log (R/r)

/-- The still-unproved generic disk form of Hadamard interpolation.
It is intentionally a proposition, not a declared theorem. -/
def ThreeCircles : Prop :=
  ∀ (f : ℂ → ℂ) (r s R A B : ℝ), 0 < r → r < s → s < R →
    0 < A → 0 < B → DifferentiableOn ℂ f (Metric.closedBall 0 R) →
    (∀ w : ℂ, ‖w‖ ≤ r → ‖f w‖ ≤ A) →
    (∀ w : ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ B) →
    ∀ w : ℂ, ‖w‖ ≤ s →
      ‖f w‖ ≤ A ^ (1-circleWeight r s R) * B ^ circleWeight r s R

/-- An explicit epsilon-dependent radius replaces the original informal
limit argument. This proof is an uncompiled Lean draft. -/
theorem choose_outer_radius {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 3/2 ∧
      0 ≤ circleWeight r (3/2) (7/4) ∧
      circleWeight r (3/2) (7/4) ≤ ε/4 := by
  let L : ℝ := Real.log (7/6)
  have hL : 0 < L := Real.log_pos (by norm_num)
  let d : ℝ := min (1/8) (ε*L/8)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd1 : d ≤ 1/8 := min_le_left _ _
  have hd2 : d ≤ ε*L/8 := min_le_right _ _
  let r : ℝ := 3/2 - 2*d
  have hr : 0 < r := by dsimp [r]; linarith
  have hr1 : 1 ≤ r := by dsimp [r]; linarith
  have hrs : r < 3/2 := by dsimp [r]; linarith
  have ha : 1 < (3/2 : ℝ)/r := (lt_div_iff₀ hr).2 (by linarith)
  have hb : (7/6 : ℝ) ≤ (7/4 : ℝ)/r := (le_div_iff₀ hr).2 (by linarith)
  have hden : L ≤ Real.log ((7/4 : ℝ)/r) :=
    Real.log_le_log (by norm_num) hb
  have hdenpos : 0 < Real.log ((7/4 : ℝ)/r) := lt_of_lt_of_le hL hden
  have hnum : 0 ≤ Real.log ((3/2 : ℝ)/r) := le_of_lt (Real.log_pos ha)
  have hnum2 : Real.log ((3/2 : ℝ)/r) ≤ 2*d := by
    apply (Real.log_le_sub_one_of_pos (by positivity : 0 < (3/2 : ℝ)/r)).trans
    have haux : (3/2 : ℝ)/r ≤ 1+2*d := (div_le_iff₀ hr).2 (by
      have hm := mul_nonneg (le_of_lt hd) (sub_nonneg.mpr hr1)
      dsimp [r] at *
      nlinarith)
    linarith
  refine ⟨r, hr, hrs, div_nonneg hnum (le_of_lt hdenpos), ?_⟩
  unfold circleWeight
  apply (div_le_iff₀ hdenpos).2
  have hm := mul_le_mul_of_nonneg_left hden (show 0 ≤ ε/4 by positivity)
  linarith

/-- Elementary real-power assembly for the linear outer bound. -/
theorem interpolate_power {A B t p weight : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ht : 1 ≤ t) :
    (A*t^p)^(1-weight) * (B*t)^weight =
      (A^(1-weight)*B^weight) * t^(p*(1-weight)+weight) := by
  have ht0 : 0 < t := by linarith
  rw [Real.mul_rpow (le_of_lt hA) (Real.rpow_nonneg (le_of_lt ht0) _),
      Real.mul_rpow (le_of_lt hB) (le_of_lt ht0), ← Real.rpow_mul (le_of_lt ht0) p (1-weight)]
  calc
    _ = (A^(1-weight)*B^weight) * (t^(p*(1-weight))*t^weight) := by ring
    _ = _ := by rw [← Real.rpow_add ht0]

/-- Second interpolation: no RH assumption is needed here once the
interior subpower bound and outer growth bound are provided. -/
theorem disk_of_interior (hI : InteriorSubpower) (hO : OuterLinear)
    (hC : ThreeCircles) : CriticalDiskEstimate := by
  intro ε hε
  obtain ⟨r, hr, hrs, hweight, hweightsmall⟩ := choose_outer_radius hε
  let weight := circleWeight r (3/2) (7/4)
  change 0 ≤ weight at hweight
  change weight ≤ ε/4 at hweightsmall
  obtain ⟨A, U, hA, hU, hinner⟩ := hI r hr hrs (ε/2) (by positivity)
  obtain ⟨B, V, hB, hV, houter⟩ := hO
  refine ⟨A^(1-weight)*B^weight, max 2 (max U V), by positivity, by
    exact le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro t ht w hw
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : 1 ≤ t := by linarith
  have htU : U ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htV : V ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have ht0 : 0 < t := by linarith
  have hstep := hC (zetaDisk t) r (3/2) (7/4) (A*t^(ε/2)) (B*t)
    hr hrs (by norm_num) (by positivity) (by positivity)
    (outer_differentiableOn ht2) (hinner t htU) (by
      intro z hz
      have h := houter t htV z hz
      simpa only [Real.rpow_one] using h) w hw
  change ‖zetaDisk t w‖ ≤ (A*t^(ε/2))^(1-weight)*(B*t)^weight at hstep
  have hp : (ε/2)*(1-weight)+weight ≤ ε := by
    have hm := mul_nonneg (show 0 ≤ ε/2 by positivity) hweight
    nlinarith
  change ‖zetaDisk t w‖ ≤ (A^(1-weight)*B^weight)*t^ε
  calc
    _ ≤ (A*t^(ε/2))^(1-weight)*(B*t)^weight := hstep
    _ = (A^(1-weight)*B^weight)*t^((ε/2)*(1-weight)+weight) := interpolate_power hA hB ht1
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hp) (by positivity)

end
end LindelofDisks
