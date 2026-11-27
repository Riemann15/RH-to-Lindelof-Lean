import ZetaSeriesBounds

open LindelofDisks

theorem LindelofDisks.lindelof_of_rh_and_outer :
    RiemannHypothesis → OuterLinear → CriticalLineLindelof := by
  intro hRH hO
  exact lindelof_from_RH_and_zeta_bounds zeta_center_bounds zeta_inner_bound hO hRH

#print axioms LindelofDisks.zeta_center_bounds
#print axioms LindelofDisks.zeta_inner_bound
#print axioms LindelofDisks.lindelof_from_RH_and_zeta_bounds

#print LindelofDisks.lindelof_of_rh_and_outer
#print axioms LindelofDisks.lindelof_of_rh_and_outer
