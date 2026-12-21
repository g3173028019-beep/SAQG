import Gravity.MaterialActualNativeAxialCancellation

/-! The literal registered P/Q row and true two-axis coefficient
produce the native axial coordinate displacement used by the actual
pullback theorem. No independent mark-testing direction is chosen. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder

def actualNativeCoordinateAxial (p : ChartParameters) (d : Fin 4→MovingInput)
    (dy : MovingInput) (it iz : Fin 4) (w : MovingInput→ℝ) (q : MovingInput) (i : Fin 4) : ℝ :=
  if i=it then actualTameNativeAxialT p (fun x=>(x,dy)) dy (fun _=>d it) (fun _=>d iz) q*w q else
  if i=iz then actualTameNativeAxialZ p (fun x=>(x,dy)) dy (fun _=>d it) (fun _=>d iz) q*w q else 0

theorem original_actual_native_axial_matches_coordinate_vector
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (dy : MovingInput) (it iz : Fin 4) (distinct : it≠iz) (w : MovingInput→ℝ) (q : MovingInput) :
    materialAxialVelocity d (actualNativeCoordinateAxial p d dy it iz w) q =
      actualTameNativeAxialCorrection p (fun x=>(x,dy)) dy (fun _=>d it) (fun _=>d iz) w q := by
  unfold materialAxialVelocity actualNativeCoordinateAxial actualTameNativeAxialCorrection
  have E (i : Fin 4) :
      (if i=it then actualTameNativeAxialT p (fun x=>(x,dy)) dy (fun _=>d it) (fun _=>d iz) q*w q
        else if i=iz then actualTameNativeAxialZ p (fun x=>(x,dy)) dy (fun _=>d it) (fun _=>d iz) q*w q
          else 0) • d i =
      (if i=it then (actualTameNativeAxialT p (fun x=>(x,dy)) dy (fun _=>d it) (fun _=>d iz) q*w q) • d i else 0)+
      (if i=iz then (actualTameNativeAxialZ p (fun x=>(x,dy)) dy (fun _=>d it) (fun _=>d iz) q*w q) • d i else 0) := by
    by_cases a : i=it
    · simp [a,distinct]
    · by_cases b : i=iz <;> simp [a,b,Ne.symm distinct]
  simp only [E,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem actual_axial_pq
    (P Q : MovingInput→L[ℝ]ℝ) (X Z : MovingInput) (w : ℝ)
    (hn : P X*Q Z-P Z*Q X≠0) :
    let V := (-P Z/(P X*Q Z-P Z*Q X)*w) • X+(P X/(P X*Q Z-P Z*Q X)*w) • Z
    P V=0 ∧ Q V=w := by
  intro V
  constructor <;> dsimp [V] <;> simp only [map_add,map_smul,smul_eq_mul] <;> field_simp <;> ring

private theorem native_mark_response_add
    (p : ChartParameters) (dy : MovingInput) {V W : MovingInput→MovingInput}
    {q : MovingInput} (hV : DifferentiableAt ℝ V q) (hW : DifferentiableAt ℝ W q) :
    nativeMaterialMarkResponse p dy (fun x=>V x+W x) q =
      nativeMaterialMarkResponse p dy V q+nativeMaterialMarkResponse p dy W q := by
  unfold nativeMaterialMarkResponse
  rw [(hV.hasFDerivAt.fun_add hW.hasFDerivAt).fderiv]
  simp only [map_add,add_apply]
  ring

theorem original_actual_native_axial_mark_response
    (p : ChartParameters) (d : Fin 4→MovingInput) (dy : MovingInput)
    (it iz : Fin 4) (distinct : it≠iz) (w : MovingInput→ℝ) (q : MovingInput)
    (hP : DifferentiableAt ℝ (fun x=>covectorP (movingActualMark p) (x,dy)) q)
    (rank : ∀ᶠ x in 𝓝 q,actualTameNativeAxialDet p (fun y=>(y,dy)) dy
      (fun _=>d it) (fun _=>d iz) x≠0)
    (hW : DifferentiableAt ℝ (materialAxialVelocity d (actualNativeCoordinateAxial p d dy it iz w)) q) :
    nativeMaterialMarkResponse p dy (materialAxialVelocity d (actualNativeCoordinateAxial p d dy it iz w)) q=w q := by
  let P := fun x=>covectorP (movingActualMark p) (x,dy)
  let S := fun x=>covectorS (movingActualMark p) (x,dy)
  let Q := fun x=>actualTameNativeAngularQ p (fun y=>(y,dy)) dy x
  let V := materialAxialVelocity d (actualNativeCoordinateAxial p d dy it iz w)
  have rows (x : MovingInput) (hx : actualTameNativeAxialDet p (fun y=>(y,dy)) dy
      (fun _=>d it) (fun _=>d iz) x≠0) : P x (V x)=0 ∧ Q x (V x)=w x := by
    change P x (materialAxialVelocity d (actualNativeCoordinateAxial p d dy it iz w) x)=0 ∧
      Q x (materialAxialVelocity d (actualNativeCoordinateAxial p d dy it iz w) x)=w x
    rw [original_actual_native_axial_matches_coordinate_vector p d dy it iz distinct]
    exact actual_axial_pq (P x) (Q x) (d it) (d iz) (w x) hx
  have eq : (fun x=>P x (V x)) =ᶠ[𝓝 q](fun _=>0) := rank.mono (fun x hx=>(rows x hx).1)
  have Z := congrArg (fun L : MovingInput→L[ℝ]ℝ=>L dy) eq.fderiv_eq
  have D := congrArg (fun L : MovingInput→L[ℝ]ℝ=>L dy) (hP.hasFDerivAt.clm_apply hW.hasFDerivAt).fderiv
  have d0 : fderiv ℝ (fun x=>P x (V x)) q dy=0 := by simpa using Z
  have sum0 : fderiv ℝ P q dy (V q)+P q (fderiv ℝ V q dy)=0 := by
    have E : fderiv ℝ (fun x=>P x (V x)) q dy =
        (fderiv ℝ P q dy) (V q)+P q (fderiv ℝ V q dy) := by
      simpa only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_comm] using D
    rwa [E] at d0
  have H := (rows q rank.self_of_nhds).2
  change (S q-fderiv ℝ P q dy) (V q)=w q at H
  change S q (V q)+P q (fderiv ℝ V q dy)=w q
  change S q (V q)-(fderiv ℝ P q dy) (V q)=w q at H
  linarith only [H,sum0]

theorem original_actual_native_joint_mark_residual
    (p : ChartParameters) (d : Fin 4→MovingInput) (dy : MovingInput)
    (it iz : Fin 4) (distinct : it≠iz) (V₀ : MovingInput→MovingInput) (m : MovingInput→ℝ) (q : MovingInput)
    (hP : DifferentiableAt ℝ (fun x=>covectorP (movingActualMark p) (x,dy)) q)
    (rank : ∀ᶠ x in 𝓝 q,actualTameNativeAxialDet p (fun y=>(y,dy)) dy
      (fun _=>d it) (fun _=>d iz) x≠0)
    (hV : DifferentiableAt ℝ V₀ q) :
    let w := fun x=>m x-nativeMaterialMarkResponse p dy V₀ x
    let ξ := actualNativeCoordinateAxial p d dy it iz w
    let W := fun x=>V₀ x+materialAxialVelocity d ξ x
    DifferentiableAt ℝ (materialAxialVelocity d ξ) q →
      nativeMaterialMarkResponse p dy W q=m q := by
  intro w ξ W ha
  change nativeMaterialMarkResponse p dy (fun x=>V₀ x+materialAxialVelocity d ξ x) q=m q
  rw [native_mark_response_add p dy hV ha,original_actual_native_axial_mark_response p d dy it iz distinct w q hP rank ha]
  change nativeMaterialMarkResponse p dy V₀ q+(m q-nativeMaterialMarkResponse p dy V₀ q)=m q
  ring

theorem original_actual_native_joint_ambient_split
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (V₀ : MovingInput→MovingInput) (ξ : MovingInput→Fin 4→ℝ) (q : MovingInput) :
    nativeMaterialAmbientDirection p (fun x=>V₀ x+materialAxialVelocity d ξ x) q =
      nativeMaterialAmbientDirection p V₀ q+
        actualMaterialTangentField (movingLaboratory p) (movingU p) (movingInv p) d ξ q := by
  unfold nativeMaterialAmbientDirection
  rw [targetVelocity_add]
  unfold materialAxialVelocity actualMaterialTangentField
  let G : MovingInput→ₗ[ℝ]Tangent :=
    { toFun := fun u=>targetVelocity (movingLaboratory p) (movingU p) (movingInv p) u q
      map_add' := fun u v=>targetVelocity_add _ _ _ u v q
      map_smul' := by
        intro a u
        apply Prod.ext
        · funext i
          exact map_smul (fderiv ℝ (fun r=>movingLaboratory p r i) q) a u
        · change movingInv p q*(fderiv ℝ (movingU p) q (a • u))=
            a • (movingInv p q*(fderiv ℝ (movingU p) q u))
          rw [map_smul,Matrix.mul_smul] }
  exact congrArg (fun X : Tangent=>targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (V₀ q) q+X)
    ((map_sum G (fun j : Fin 4=>ξ q j • d j) Finset.univ).trans (Finset.sum_congr rfl (fun j _=>G.map_smul (ξ q j) (d j))))

#print axioms original_actual_native_axial_matches_coordinate_vector
#print axioms original_actual_native_axial_mark_response
#print axioms original_actual_native_joint_mark_residual
#print axioms original_actual_native_joint_ambient_split
end SAQG.Sections.Gravity.MaterialGramConnection
