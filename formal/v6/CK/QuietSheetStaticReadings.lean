import CK.QuietSheetMetric
/-! Polarize the actual native quiet metric to obtain its full induced
bilinear spatial tensor; this is the source static product, not merely
a comparison of selected basis lengths. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open Filter Set Matrix
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

theorem actual_quiet_sheet_native_static_bilinear
    (p : ChartParameters) (t x z y R : ℝ) (v w : QuietMaterialReference.Tangent)
    (hκ : 0<p.κ) (hd : p.d≠0) (ha : p.a≠0) (haC : p.a^2=p.κ*p.k^2*(1+Real.cos p.θ))
    (hdC : p.d^2=3*p.κ/2) (hab : p.a^2+p.b^2=1)
    (hR : 0<R) (hx : x∈Ioo (-R) R) (hTube : ∀ u∈Ioo (-R) R,0<S p.S0 u^2-p.d^2)
    (hRad : 0≤1-(B₁ p.S0 p.d x)^2-(f₁ p.S0 p.d x)^2)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) ((t,x,z,y),0)) :
    inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p)
      (nativeQuietDirection v.t v.z v.x v.y) (nativeQuietDirection w.t w.z w.x w.y) ((t,x,z,y),0) =
      -v.t*w.t+v.z*w.z+v.x*w.x+(S p.S0 x)^2*v.y*w.y := by
  let q : MovingInput:=((t,x,z,y),0)
  let F:=movingLaboratory p
  let U:=movingU p
  let C:=movingInv p
  let a:=nativeQuietDirection v.t v.z v.x v.y
  let b:=nativeQuietDirection w.t w.z w.x w.y
  let vw : QuietMaterialReference.Tangent := ⟨v.t+w.t,v.z+w.z,v.x+w.x,v.y+w.y⟩
  have G (u : QuietMaterialReference.Tangent) :=
    actual_quiet_sheet_native_static_metric p t x z y R u hκ hd ha haC hdC hab hR hx hTube hRad hF
  have A := G v
  have B := G w
  have P := G vw
  change targetPair p.κ (targetVelocity F U C a q) (targetVelocity F U C a q)=_ at A
  change targetPair p.κ (targetVelocity F U C b q) (targetVelocity F U C b q)=_ at B
  have e : nativeQuietDirection vw.t vw.z vw.x vw.y=a+b:=by simp [vw,a,b,nativeQuietDirection,Prod.add_def]
  rw [e] at P
  unfold inducedGram at P
  have V := targetVelocity_add F U C a b q
  change targetPair p.κ (targetVelocity F U C (a+b) q) (targetVelocity F U C (a+b) q)=_ at P
  rw [V] at P
  let u := targetVelocity F U C a q
  let w' := targetVelocity F U C b q
  change targetPair p.κ (u+w') (u+w')=_ at P
  have R := targetPair_add_left p.κ u w' (u+w')
  rw [R,targetPair_add_right p.κ u u w',targetPair_add_right p.κ w' u w'] at P
  change targetPair p.κ u u=_ at A
  change targetPair p.κ w' w'=_ at B
  rw [A,B,targetPair_symm p.κ w' u] at P
  simp only [vw] at P
  change targetPair p.κ u w'=_
  linear_combination P/2

def quietStaticSpatialComponent (p : ChartParameters) (i j : Fin 3) (q : Spacetime) : ℝ :=
  if i=j then if i=2 then (S p.S0 q.2.1)^2 else 1 else 0

def quietSpatialDirection (i : Fin 3) : MovingInput :=
  ![nativeQuietDirection 0 1 0 0,nativeQuietDirection 0 0 1 0,nativeQuietDirection 0 0 0 1] i

theorem actual_quiet_sheet_static_spatial_components
    (p : ChartParameters) (t x z y R : ℝ) (i j : Fin 3)
    (hκ : 0<p.κ) (hd : p.d≠0) (ha : p.a≠0) (haC : p.a^2=p.κ*p.k^2*(1+Real.cos p.θ))
    (hdC : p.d^2=3*p.κ/2) (hab : p.a^2+p.b^2=1)
    (hR : 0<R) (hx : x∈Ioo (-R) R) (hTube : ∀ u∈Ioo (-R) R,0<S p.S0 u^2-p.d^2)
    (hRad : 0≤1-(B₁ p.S0 p.d x)^2-(f₁ p.S0 p.d x)^2)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) ((t,x,z,y),0)) :
    inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p)
      (quietSpatialDirection i) (quietSpatialDirection j) ((t,x,z,y),0)=quietStaticSpatialComponent p i j (t,x,z,y) := by
  let v : Fin 3→QuietMaterialReference.Tangent := ![⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
  have B := actual_quiet_sheet_native_static_bilinear p t x z y R (v i) (v j) hκ hd ha haC hdC hab hR hx hTube hRad hF
  fin_cases i <;> fin_cases j <;>
    simpa [v,quietSpatialDirection,quietStaticSpatialComponent] using B

#print axioms actual_quiet_sheet_native_static_bilinear
#print axioms actual_quiet_sheet_static_spatial_components
end
end SAQG.Sections.Gravity.MaterialGramConnection
