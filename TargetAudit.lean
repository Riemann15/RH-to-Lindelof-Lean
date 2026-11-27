import ZetaOuterPNT

open LindelofDisks

-- A transparent statement-level check; this cannot be discharged merely by
-- producing a theorem with a weaker, similarly named conclusion.
example : RiemannHypothesis → ∀ ε : ℝ, 0 < ε →
    ∃ C T : ℝ, 0 < C ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * t ^ ε :=
  lindelof_of_riemann_hypothesis

#print axioms LindelofDisks.lindelof_of_riemann_hypothesis
