import Gravity.Section08HingeScaleReadback
import Gravity.Section08SharedGeodesic

/-! The common rescaled family is not a different independent energy
observable. At the actual hinge scale its endpoints match the actual
registered incidence edges, and fixed-endpoint uniqueness for the same
metric and connection gives the literal readback. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar GeodesicRescaled
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem original_commonHingeCircuit_readback_from_same_BVP {P : Type}
    (U : UniformChart (ℝ×(P×ℝ)) Coord) (G : PhysicalGeodesicHistory R)
    (m : ∀ n (h : H n),Fin ((R.registry n).walk h).length→CommonWedgeControls P)
    (n : ℕ) (h : H n) (t : ℝ)
    (reg : ∀ i j k, let p := (m n h i).1 j k; let S := ((R.registry n).indexedIncidence h i).after
      let a := (R.registry n).localHingeScale h
      U.scale (a,(p,t))=a ∧ U.origin (a,(p,t))=S.vertex j ∧
      U.scale (a,(p,t)) • U.direction (a,(p,t))=S.vertex k-S.vertex j ∧
      (∀ x,U.g ((a,(p,t)),x)=G.g (t,x)) ∧ (∀ x,U.Γ ((a,(p,t)),x)=G.Γ (t,x))) :
    commonHingeCircuit U G m n h ((R.registry n).localHingeScale h) t=
      G.taylorActualLengths n h t := by
  funext i j k
  let D := R.registry n
  let a := D.localHingeScale h
  let p := (m n h i).1 j k
  let q := R.incidentCell n h i
  let W := G.edge n q j k
  let S := (D.indexedIncidence h i).after
  have he : (R.cell n q).S=S := R.incidentCell_matches n h i
  obtain ⟨uScale,uStart,uDir,uMetric,uConn⟩ := reg i j k
  have vStart : W.origin t=S.vertex j := (G.start n q j k t).trans
    (congrArg (fun s : AffineCell=>s.vertex j) he)
  have vDir : W.scale t • W.direction t=S.vertex k-S.vertex j :=
    (G.direction n q j k t).trans
      (congrArg (fun s : AffineCell=>s.vertex k-s.vertex j) he)
  have vΓ (x : Coord) : W.Γ (t,x)=G.Γ (t,x) :=
    congrFun (G.connection n q j k) (t,x)
  have vG (x : Coord) : W.g (t,x)=G.g (t,x) :=
    congrFun (G.metric n q j k) (t,x)
  have same : U.physicalEnergy (a,(p,t))=W.physicalEnergy t :=
    U.same_edge_physical_energy W (a,(p,t)) t (uStart.trans vStart.symm)
      (by rw [uStart,vStart,uDir,vDir])
      (fun x=>(uConn x).trans (vΓ x).symm) (fun x=>(uMetric x).trans (vG x).symm)
  have na : a≠0 := (D.localHingeScale_pos h).ne'
  change U.normalizedEnergy (a,(p,t))=(a^2)⁻¹*W.physicalEnergy t
  rw [←same,U.physicalEnergy_eq_scaled,uScale,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ na),one_mul]

#print axioms original_commonHingeCircuit_readback_from_same_BVP
end
end SAQG.Sections.Gravity.ReggeInterpolation
