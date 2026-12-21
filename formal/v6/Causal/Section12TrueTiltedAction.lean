import Causal.Section12TiltedActionRows
import Causal.Section12TiltedAreaForce
import Causal.Section12TiltedGoodStep
/-! The exact joined all-length action Hessian, with no model Hessian,
for the two-step common physical-and-gauge deformation. -/
namespace SAQG.Causal.FacetTransport
open Filter Matrix
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 550000
theorem true_tilted_junction {D E : TiltStep} (shared : sidesShare D E) (d : TiltRegular D) (f : TiltRegular E)
    (c : ℝ) (α β : RegisteredOpenHinge→ℝ)
    (A : ∀ e,∀ᶠ t in 𝓝 (0:ℝ), middleFlatRegisteredTurn (D.sq t) α (.new e)+
      middleFlatRegisteredTurn (E.sq t) β (.old e)=0)
    (p q : NorthLengthVariation) (P : oppositeCapFixedProbe true p) (R : oppositeCapFixedProbe false q)
    (K : ∀ i,northLengthChange p .new (.shell i)=northLengthChange q .old (.shell i)) :
    actualHeightHessian c α D.table D.variation p+actualHeightHessian c β E.table E.variation q=0 := by
  have J₁ := D.actual_anchored_probe_row_along_frozen d.closed d.exterior p c α
  have J₂ := E.actual_anchored_probe_row_along_frozen f.closed f.exterior q c β
  have K₁ := D.actual_area_probe_row_near_frozen d.closed d.exterior p c α true P
  have K₂ := E.actual_area_probe_row_near_frozen f.closed f.exterior q c β false R
  have C₁ := D.closed_probe_row_zero_jet d.closed d.exterior d.flat d.polar d.equator p
  have C₂ := E.closed_probe_row_zero_jet f.closed f.exterior f.flat f.polar f.equator q
  have M' : HasDerivAt (fun t => capAreaProbeRow α (D.frozen t) p true+
      capAreaProbeRow β (E.frozen t) q false) 0 0 := by
    unfold capAreaProbeRow middleWardCap
    simp only [Bool.false_eq_true,↓reduceIte, ← Finset.sum_add_distrib]
    have M := HasDerivAt.fun_sum (u:=Finset.univ) (fun (e : ShellEdge) _ =>
      matching_cap_area_force shared d.exterior f.exterior p q K e α β (A e))
    simpa only [Finset.sum_const_zero] using M
  have G : HasDerivAt (fun t => c*((closedAreaProbeRow (D.frozen t) p+closedAreaProbeRow (E.frozen t) q)+
        (capAreaProbeRow α (D.frozen t) p true+capAreaProbeRow β (E.frozen t) q false))) 0 0 := by
    let k := fun t => closedAreaProbeRow (D.frozen t) p
    let l := fun t => closedAreaProbeRow (E.frozen t) q
    let m := fun t => capAreaProbeRow α (D.frozen t) p true+capAreaProbeRow β (E.frozen t) q false
    change HasDerivAt (fun t => c*((k+l)+m) t) 0 0
    simpa only [add_zero,mul_zero] using (((C₁.add C₂).add M').const_mul c)
  have F : (fun t => lengthDirectional (actualRegisteredTotal c α) (D.frozen t) p+
      lengthDirectional (actualRegisteredTotal c β) (E.frozen t) q)=ᶠ[𝓝 0]
    (fun t => c*((closedAreaProbeRow (D.frozen t) p+closedAreaProbeRow (E.frozen t) q)+
        (capAreaProbeRow α (D.frozen t) p true+capAreaProbeRow β (E.frozen t) q false))) := by
    filter_upwards [K₁,K₂] with t K₁ K₂
    rw [K₁,K₂]
    ring
  exact (J₁.add J₂).unique (G.congr_of_eventuallyEq F)

#print axioms true_tilted_junction
end
end SAQG.Causal.FacetTransport
