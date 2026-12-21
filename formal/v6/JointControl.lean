import LocalCloudSameRing9
import CK.TemporalJointPhysicalRawRows
/-! Apply the local compact test to the same actual jointly analytic
physical visiting map. Both matrices are defined by that map and
unchanged carried probes. Their continuity is proved before invoking
the shared selection theorem; no continuous surrogate readout is used. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder SAQG.Sections.Gravity.MaterialExterior.ParameterCircle
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialExterior SAQG.Sections.Gravity.MaterialCurl
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialGramProjection
open Set Filter Matrix Metric ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator BigOperators
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 3200
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark
  secondForm actualMaterialNormalTensor actualLocalRingVisitBlock actualLocalRingVisitComputed

def jointVisitingControlParameter (τ : RingControls) : PreparationParameters :=
  (0,0,τ 0,τ 1)

def actual_joint_visiting_cut_stage (w : RingControls×ℝ) : TX StageSpace :=
  (0,angularCenter tOriginalOrder w.2)

def actual_joint_visiting_point (w : RingControls×ℝ) : TX JointTransverse :=
  fixedParameter (jointVisitingControlParameter w.1) (actual_joint_visiting_cut_stage w)

theorem original_joint_visiting_parameters_analytic (w : RingControls×ℝ) :
    AnalyticAt ℝ actual_joint_visiting_point w := by
  change AnalyticAt ℝ (fun z : RingControls×ℝ => ((0:ℝ),(0,0,z.2),0,0,z.1 0,z.1 1)) w
  have coord (i : Fin 2) : AnalyticAt ℝ (fun z : RingControls×ℝ=>z.1 i) w :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2=>ℝ) i).analyticAt _).comp analyticAt_fst
  exact analyticAt_const.prod ((analyticAt_const.prod (analyticAt_const.prod analyticAt_snd)).prod
    (analyticAt_const.prod (analyticAt_const.prod ((coord 0).prod (coord 1)))))

private def visitReadoutF (p : ChartParameters) (X : TX JointTransverse→MovingInput)
    (N : TX StageSpace→Fin 9→Tangent) (w : RingControls×ℝ) (i j : Fin 4) (I : Fin 9) : ℝ :=
  let Y:=parameterFibre X (jointVisitingControlParameter w.1)
  let q:=actual_joint_visiting_cut_stage w
  actualMaterialNormalTensor p.κ (movingLaboratory p ∘ Y) (movingU p ∘ Y) (movingInv p ∘ Y)
    q physicalTemporalAxis (N q I) i j

private theorem actual_joint_control_probe_entry_analytic
    (p : ChartParameters) (X : TX JointTransverse→MovingInput) (N : TX StageSpace→Fin 9→Tangent)
    (y : ℝ) (i j : Fin 4) (I : Fin 9)
    (A : AnalyticAt ℝ X (actual_joint_visiting_point (0,y)))
    (F : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X (actual_joint_visiting_point (0,y))))
    (AN : AnalyticTangent (fun q=>N q I) (actual_joint_visiting_cut_stage (0,y))) :
    AnalyticAt ℝ (fun w=>visitReadoutF p X N w i j I) (0,y) := by
  let q:=actual_joint_visiting_point
  let q0:=actual_joint_visiting_cut_stage
  let B := secondForm (movingLaboratory p ∘ X) (movingU p ∘ X) (movingInv p ∘ X)
      (fixedParameterLinear (K:=PreparationParameters) (physicalTemporalAxis i))
      (fixedParameterLinear (K:=PreparationParameters) (physicalTemporalAxis j))
  have H := analytic_material_field_pulled_back A F
  have BA := secondForm_analytic H.lab H.compact H.inverse
    (fixedParameterLinear (K:=PreparationParameters) (physicalTemporalAxis i))
    (fixedParameterLinear (K:=PreparationParameters) (physicalTemporalAxis j))
  have Q := original_joint_visiting_parameters_analytic (0,y)
  have Q0 : AnalyticAt ℝ q0 (0,y) := by
    change AnalyticAt ℝ (fun z : RingControls×ℝ=>((0:ℝ),0,0,z.2)) (0,y)
    exact analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_snd))
  have NJ : AnalyticTangent (fun z=>N (q0 z) I) (0,y) :=
    ⟨fun a=>AnalyticAt.comp (f:=q0) (g:=fun z=>(N z I).1 a) (AN.1 a) Q0,
      AnalyticAt.comp (f:=q0) (g:=fun z=>(N z I).2) AN.2 Q0⟩
  have BJ : AnalyticTangent (B ∘ q) (0,y) :=
    ⟨fun a=>AnalyticAt.comp (f:=q) (BA.1 a) Q,AnalyticAt.comp (f:=q) BA.2 Q⟩
  have C := targetPair_analytic p.κ NJ BJ
  refine ((analyticAt_const : AnalyticAt ℝ (fun _ : RingControls×ℝ=>(-2:ℝ)) (0,y)).mul C).congr ?_
  filter_upwards [Q.continuousAt.tendsto.eventually A.eventually_analyticAt,
    (AnalyticAt.comp (f:=q) A Q).continuousAt.tendsto.eventually F.eventually] with z az fz
  change -2*targetPair p.κ (N (q0 z) I) (B (q z))=
    visitReadoutF p X N z i j I
  unfold visitReadoutF actualMaterialNormalTensor
  rw [Matrix.of_apply,original_physical_second_form_commutes_with_frozen_preparation p X
    (jointVisitingControlParameter z.1) (q0 z) _ _ az fz]
  rfl

theorem actual_cloud_visiting_basis_matches_local_ring :
    physicalTemporalAxis = fourthBasis temporalStages := by
  funext i
  fin_cases i <;> rfl

private def visitFields (p : ChartParameters) (X : TX JointTransverse→MovingInput)
    (N : TX StageSpace→Fin 9→Tangent) (τ : RingControls) :=
  fourthNativeFields p (parameterFibre X (jointVisitingControlParameter τ)) N

private def visitM (p : ChartParameters) (X : TX JointTransverse→MovingInput)
    (N : TX StageSpace→Fin 9→Tangent) (w : RingControls×ℝ) : M9 :=
  (visitFields p X N w.1).normalM p.κ physicalTemporalAxis (actual_joint_visiting_cut_stage w)

private def visitC (p : ChartParameters) (X : TX JointTransverse→MovingInput)
    (N : TX StageSpace→Fin 9→Tangent) (w : RingControls×ℝ) : Mat4 :=
  (visitFields p X N w.1).C p.κ physicalTemporalAxis (actual_joint_visiting_cut_stage w)

private theorem visitM_entry (p : ChartParameters) (X : TX JointTransverse→MovingInput)
    (N : TX StageSpace→Fin 9→Tangent) (w : RingControls×ℝ) (i j : Fin 9) :
    visitM p X N w i j=visitReadoutF p X N w
      (materialNineMetricPair i).1 (materialNineMetricPair i).2 j := by
  unfold visitM visitFields MaterialFourthHistoryFields.normalM actualMaterialNineNormalMatrix
    visitReadoutF actualMaterialNormalTensor
  simp only [Matrix.of_apply]
  rfl

private theorem visitC_eq_lifted (p : ChartParameters) (X : TX JointTransverse→MovingInput)
    (N : TX StageSpace→Fin 9→Tangent) (w : RingControls×ℝ) :
    visitC p X N w = liftedC (visitM p X N w) (fun j=>visitReadoutF p X N w 0 0 j) := by
  unfold visitC visitM MaterialFourthHistoryFields.C MaterialFourthHistoryFields.normalM
    actualMaterialMissingArray actualMaterialMissingWeights liftedC visitFields visitReadoutF
  rfl

private theorem actual_visitM_readback (Q : PhysicalFourthRing) (angle : Q.angle=angularCenter tOriginalOrder)
    {τ : RingControls} (V : PhysicalFourthRingVisit Q τ)
    (X : TX JointTransverse→MovingInput) (hx : V.Y=parameterFibre X (jointVisitingControlParameter τ))
    (hn : V.normals=Q.normalCarried) (y : ℝ) :
    visitM Q.p X Q.normalCarried (τ,y)=actualLocalRingVisitBlock V y := by
  unfold actualLocalRingVisitBlock
  rw [hx,hn,angle,←actual_cloud_visiting_basis_matches_local_ring]
  unfold visitM visitFields actual_joint_visiting_cut_stage
  rfl

private theorem actual_visitC_readback (Q : PhysicalFourthRing) (angle : Q.angle=angularCenter tOriginalOrder)
    {τ : RingControls} (V : PhysicalFourthRingVisit Q τ)
    (X : TX JointTransverse→MovingInput) (hx : V.Y=parameterFibre X (jointVisitingControlParameter τ))
    (hn : V.normals=Q.normalCarried) (y : ℝ) :
    visitC Q.p X Q.normalCarried (τ,y)=actualLocalRingVisitComputed V y := by
  unfold actualLocalRingVisitComputed
  rw [hx,hn,angle,←actual_cloud_visiting_basis_matches_local_ring]
  unfold visitC visitFields actual_joint_visiting_cut_stage
  rfl

attribute [local irreducible] visitReadoutF visitM visitC liftedC

private theorem combine_two {X Y Z I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {l : Filter I} {x : I → X} {y : I → Y} {a : X} {b : Y}
    (f : X → Y → Z) (hf : Continuous (fun z : X × Y => f z.1 z.2))
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => f (x i) (y i)) l (𝓝 (f a b)) :=
  (hf.tendsto (a,b)).comp (hx.prodMk_nhds hy)

private theorem continuous_read {I : Type*} {l : Filter I} {M : I → M9} {b : I → Fin 9 → ℝ}
    {B : M9} {v : Fin 9 → ℝ} (hm : Tendsto M l (𝓝 B)) (hb : Tendsto b l (𝓝 v))
    (d : B.det ≠ 0) :
    (∀ᶠ w in l, (M w).det ≠ 0) ∧
    Tendsto (fun w => liftedC (M w) (b w)) l (𝓝 (liftedC B v)) := by
  obtain ⟨ev,inv⟩ := matrix_at hm d
  have ch : Continuous (fun x : (Fin 9 → ℝ) × M9 =>
      materialNineSymmetricCoefficients (-(x.1 ᵥ* x.2))) :=
    pack_continuous.comp ((continuous_fst.matrix_vecMul continuous_snd).neg)
  unfold liftedC
  exact ⟨ev, combine_two (fun r D => materialNineSymmetricCoefficients (-(r ᵥ* D))) ch hb inv⟩

private theorem finite_lifted_C_continuous
    {H : Type*} [TopologicalSpace H] (x : H)
    (M : H→M9) (b : H→Fin 9→ℝ) (MC : ContinuousAt M x)
    (BP : ContinuousAt b x) (nd : (M x).det≠0) :
    ContinuousAt (fun w=>liftedC (M w) (b w)) x := by
  exact (continuous_read MC.tendsto BP.tendsto nd).2

private theorem actual_joint_control_probe_entries_analytic
    (Q : PhysicalFourthRing) (angle : Q.angle=angularCenter tOriginalOrder)
    (reg : PhysicalFourthRingRegular Q) (X : TX JointTransverse→MovingInput)
    (y : ℝ) (hy : y∈angularRing)
    (AX : AnalyticAt ℝ X (actual_joint_visiting_point (0,y)))
    (PF : AnalyticFieldAt (movingLaboratory Q.p) (movingU Q.p) (movingInv Q.p)
      (X (actual_joint_visiting_point (0,y)))) (i j : Fin 4) (I : Fin 9) :
    AnalyticAt ℝ (fun w=>visitReadoutF Q.p X Q.normalCarried w i j I) (0,y) := by
  have F := reg.FN I (0,Q.angle y) ⟨reg.I₀,reg.angleMem y hy⟩
  rw [angle] at F
  exact actual_joint_control_probe_entry_analytic Q.p X Q.normalCarried y i j I AX PF F

private theorem actual_joint_control_matrix_pair_continuous
    (Q : PhysicalFourthRing) (angle : Q.angle=angularCenter tOriginalOrder)
    (reg : PhysicalFourthRingRegular Q) (X : TX JointTransverse→MovingInput)
    (y : ℝ) (hy : y∈angularRing)
    (AX : AnalyticAt ℝ X (actual_joint_visiting_point (0,y)))
    (PF : AnalyticFieldAt (movingLaboratory Q.p) (movingU Q.p) (movingInv Q.p)
      (X (actual_joint_visiting_point (0,y))))
    (nd : (visitM Q.p X Q.normalCarried (0,y)).det≠0) :
    ContinuousAt (visitM Q.p X Q.normalCarried) (0,y) ∧
      ContinuousAt (visitC Q.p X Q.normalCarried) (0,y) := by
  let B : RingControls×ℝ→Fin 9→ℝ := fun w j=>visitReadoutF Q.p X Q.normalCarried w 0 0 j
  let M:=visitM Q.p X Q.normalCarried
  have R := actual_joint_control_probe_entries_analytic Q angle reg X y hy AX PF
  have MC : ContinuousAt M (0,y) := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    have h : (fun w=>M w i j) = fun w=>visitReadoutF Q.p X Q.normalCarried w
        (materialNineMetricPair i).1 (materialNineMetricPair i).2 j :=
      funext fun w=>visitM_entry Q.p X Q.normalCarried w i j
    rw [h]
    exact (R (materialNineMetricPair i).1 (materialNineMetricPair i).2 j).continuousAt
  have BP : ContinuousAt B (0,y) :=
    continuousAt_pi.mpr (fun j=>(R 0 0 j).continuousAt)
  have E : (visitC Q.p X Q.normalCarried) = fun w=>liftedC (M w) (B w) :=
    funext fun w=>visitC_eq_lifted Q.p X Q.normalCarried w
  refine ⟨MC,?_⟩
  rw [E]
  exact finite_lifted_C_continuous (0,y) M B MC BP nd

theorem original_same_joint_cloud_controlled_ring_strictness_and_curl
    (Q : PhysicalFourthRing) (reg : PhysicalFourthRingRegular Q)
    (angle : Q.angle=angularCenter tOriginalOrder)
    (r : ℝ) (r0 : 0<r)
    (V : ∀ τ : RingControls,‖τ‖<r→PhysicalFourthRingVisit Q τ)
    (X : TX JointTransverse→MovingInput)
    (same : ∀ τ (ht : ‖τ‖<r),
      (V τ ht).Y=parameterFibre X (jointVisitingControlParameter τ) ∧ (V τ ht).normals=Q.normalCarried)
    (AX : ∀ y∈angularRing,AnalyticAt ℝ X (actual_joint_visiting_point (0,y)))
    (PF : ∀ y∈angularRing, AnalyticFieldAt (movingLaboratory Q.p) (movingU Q.p) (movingInv Q.p)
      (X (actual_joint_visiting_point (0,y))))
    (base : ∀ y∈angularRing,
      (actualLocalRingVisitBlock (V 0 (by simpa using r0)) y).det≠0 ∧
      0<(actualLocalRingVisitComputed (V 0 (by simpa using r0)) y).det ∧
      intervalSq Q.p.S0 (actualLocalRingVisitComputed (V 0 (by simpa using r0)) y)<0) :
    ∃ τ : RingControls, ∃ ht : ‖τ‖<r, ∃ m>0,∀ y∈angularRing,
      (actualLocalRingVisitBlock (V τ ht) y).det≠0 ∧
      0<(actualLocalRingVisitComputed (V τ ht) y).det ∧
      intervalSq Q.p.S0 (actualLocalRingVisitComputed (V τ ht) y)<0 ∧
      m≤∑ i,((V τ ht).curl y i)^2 := by
  let M:=visitM Q.p X Q.normalCarried
  let C:=visitC Q.p X Q.normalCarried
  have Mactual (τ : RingControls) (ht : ‖τ‖<r) (y : ℝ) (_ : y∈angularRing) :
      M (τ,y)=actualLocalRingVisitBlock (V τ ht) y :=
    actual_visitM_readback Q angle (V τ ht) X (same τ ht).1 (same τ ht).2 y
  have Cactual (τ : RingControls) (ht : ‖τ‖<r) (y : ℝ) (_ : y∈angularRing) :
      C (τ,y)=actualLocalRingVisitComputed (V τ ht) y :=
    actual_visitC_readback Q angle (V τ ht) X (same τ ht).1 (same τ ht).2 y
  have b : ∀ y∈angularRing,(M (0,y)).det≠0 ∧ 0<(C (0,y)).det ∧ intervalSq Q.p.S0 (C (0,y))<0 := by
    intro y hy
    have hz : ‖(0:RingControls)‖<r := by simpa using r0
    rw [Mactual 0 hz y hy,Cactual 0 hz y hy]
    exact base y hy
  refine original_one_actual_ring_visit_strict_and_curl Q reg r r0 V M C Mactual Cactual ?_ b
  apply original_actual_ring_continuous_matrix_readbacks
  exact fun y hy=>actual_joint_control_matrix_pair_continuous Q angle reg X y hy
    (AX y hy) (PF y hy) (b y hy).1

#print axioms actual_cloud_visiting_basis_matches_local_ring
#print axioms original_same_joint_cloud_controlled_ring_strictness_and_curl
end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9

