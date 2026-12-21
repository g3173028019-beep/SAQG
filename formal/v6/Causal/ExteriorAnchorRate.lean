import Causal.RegisteredExterior

/-! If the exterior normalization is allowed to *move* with the pole
coordinate, its only new pole datum is the weighted rate of the chosen
endpoint rapidity shifts. For a fixed anchor this vanishes exactly. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology BigOperators
noncomputable section

theorem variable_registered_anchor_pole_work (charge : ℝ) (d : NorthLengthVariation)
    (shift : ℝ→RegisteredOpenHinge→ℝ) (speed : RegisteredOpenHinge→ℝ)
    (D : ∀ h, HasDerivAt (fun t => shift t h) (speed h) 0) :
    HasDerivAt (fun t => registeredAnchorShift charge (shift t) (northLine d northPoleImpulse t))
      (charge*∑ h : RegisteredOpenHinge, registeredExteriorArea d h*speed h) 0 := by
  have H := (HasDerivAt.fun_sum (u:=Finset.univ) (fun (h : RegisteredOpenHinge) _ =>
    (D h).const_mul (registeredExteriorArea d h))).const_mul charge
  simpa only [registeredAnchorShift,actual_open_area_is_constant_in_pole_direction] using H

#print axioms variable_registered_anchor_pole_work
end
end SAQG.Causal.FacetTransport
