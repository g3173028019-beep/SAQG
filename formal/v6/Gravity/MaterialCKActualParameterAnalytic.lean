import Gravity.MaterialCKActualParameterStages
import CK.ActualPackedAnalytic
import Gravity.MaterialCKFreeData
/-! Actual §9 source RHS is analytic jointly in the four passive
launch/drive parameters and the genuine lower field slots. This uses
the same two spatial completions and temporal measured matrix. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1850000

abbrev JointArgs (I : Type*) := CKArguments JointTransverse MovingInput I

def jointZPacked (r : TX JointTransverse→LowerCKJet) (a : JointArgs Unit) : LowerCKJet :=
  packZCauchyKnown (r a.1) ⟨a.2.1,a.2.2.1,a.2.2.2.1 (),a.2.2.2.2.1 () (),
    a.2.2.2.2.2 (),a.2.2.2.2.2 ()⟩

def jointXPacked (r : TX JointTransverse→LowerCKJet) (a : JointArgs (Fin 2)) : LowerCKJet :=
  packXCauchyKnown (r a.1) ⟨a.2.1,a.2.2.2.1 0,a.2.2.1,a.2.2.2.1 1,
    a.2.2.2.2.1 0 0,a.2.2.2.2.1 0 1,a.2.2.2.2.1 1 0,a.2.2.2.2.1 1 1,
    a.2.2.2.2.2 0,a.2.2.2.2.2 0,a.2.2.2.2.2 1,a.2.2.2.2.2 1⟩

def jointSource {A : Type*} (f : PreparationParameters→TX StageSpace→A) (q : TX JointTransverse) : A :=
  f q.2.2 (passiveOriginalPoint q)

private theorem pFst {D A B : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : D→A×B} {x : D} (h : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun q=>(f q).1) x := ((ContinuousLinearMap.fst ℝ A B).analyticAt _).comp h
private theorem pSnd {D A B : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : D→A×B} {x : D} (h : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun q=>(f q).2) x := ((ContinuousLinearMap.snd ℝ A B).analyticAt _).comp h
private theorem pCoord {D A I : Type*} [Fintype I] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : D→I→A} {x : D} (h : AnalyticAt ℝ f x) (i : I) :
    AnalyticAt ℝ (fun q=>f q i) x := ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I=>A) i).analyticAt _).comp h

private theorem argument_analytic_reads {I : Type*} [Fintype I] (a : JointArgs I) :
    AnalyticAt ℝ (fun q : JointArgs I=>q.2.1) a ∧
    AnalyticAt ℝ (fun q : JointArgs I=>q.2.2.1) a ∧
    (∀ i,AnalyticAt ℝ (fun q : JointArgs I=>q.2.2.2.1 i) a) ∧
    (∀ i k,AnalyticAt ℝ (fun q : JointArgs I=>q.2.2.2.2.1 i k) a) ∧
    ∀ i,AnalyticAt ℝ (fun q : JointArgs I=>q.2.2.2.2.2 i) a := by
  have S := pSnd (analyticAt_id : AnalyticAt ℝ (id : JointArgs I→JointArgs I) a)
  have T := pSnd S
  have U := pSnd T
  have V := pSnd U
  exact ⟨pFst S,pFst T,fun i=>pCoord (pFst U) i,
    fun i k=>pCoord (pCoord (pFst V) i) k,fun i=>pCoord (pSnd V) i⟩

theorem actual_temporal_parameter_lower_jet_analytic (a : JointArgs (Fin 3)) :
    AnalyticCKJetAt (temporalArgsLower (P:=JointTransverse)) a := by
  obtain ⟨X,V,D,DD,DV⟩:=argument_analytic_reads a
  exact ⟨X,V,D,DD,DV⟩

theorem actual_z_parameter_lower_jet_analytic (r : TX JointTransverse→LowerCKJet)
    (a : JointArgs Unit) (H : AnalyticCKJetAt r a.1) : AnalyticCKJetAt (jointZPacked r) a := by
  obtain ⟨X,V,D,DD,DV⟩:=argument_analytic_reads a
  have P : AnalyticAt ℝ (fun q : JointArgs Unit=>q.1) a:=analyticAt_fst
  refine ⟨X,H.sRate.comp P,?_,?_,fun i=>(H.mixed i).comp P⟩
  · intro i;fin_cases i
    · exact V
    · exact (H.space 1).comp P
    · exact D ()
  · intro i k;fin_cases i <;> fin_cases k
    all_goals first | exact DD () () | exact DV () | exact (H.space2 _ _).comp P

theorem actual_x_parameter_lower_jet_analytic (r : TX JointTransverse→LowerCKJet)
    (a : JointArgs (Fin 2)) (H : AnalyticCKJetAt r a.1) : AnalyticCKJetAt (jointXPacked r) a := by
  obtain ⟨X,V,D,DD,DV⟩:=argument_analytic_reads a
  have P : AnalyticAt ℝ (fun q : JointArgs (Fin 2)=>q.1) a:=analyticAt_fst
  refine ⟨X,H.sRate.comp P,?_,?_,fun i=>(H.mixed i).comp P⟩
  · intro i;fin_cases i
    · exact D 0
    · exact V
    · exact D 1
  · intro i k;fin_cases i <;> fin_cases k
    all_goals first | exact DD _ _ | exact DV _ | exact (H.space2 1 1).comp P


theorem actual_axial_parameter_rhs_is_analytic (p : ChartParameters)
    (r : PreparationParameters → TX StageSpace → LowerCKJet)
    (g : PreparationParameters → TX StageSpace → SpatialStageForcing)
    (N : PreparationParameters → TX StageSpace → Tangent)
    (c : PreparationParameters → TX StageSpace → Fin 8 → ℝ) (a : JointArgs Unit)
    (H : let j := jointZPacked (jointSource r)
      AnalyticCKJetAt (jointSource r) a.1 ∧
      AnalyticTangent (fun q : JointArgs Unit=>jointSource N q.1) a ∧
      AnalyticSpatialForcingAt (fun q : JointArgs Unit=>jointSource g q.1) a ∧
      (∀ i,AnalyticAt ℝ (fun q : JointArgs Unit=>jointSource c q.1 i) a) ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j a).point ∧
      AnalyticAt ℝ (movingActualMark p) ((j a).point,(j a).spatialRate 2) ∧
      (offsetDecodedMatrix p (j a).point).det≠0 ∧ (analyticCKMatrix p (j a) (jointSource N a.1)).det≠0) :
    AnalyticAt ℝ (flatRhs (passiveRhs (axialParameterRhs p r g N c))) a := by
  obtain ⟨hJ,hN,hG,hC,hF,hM,hD,hR⟩ := H
  exact (original_CK_actual_spatial_solved_joint_analytic p
    (actual_z_parameter_lower_jet_analytic (jointSource r) a hJ) hN hG hC
    (cX:=fun _ _=>0) (fun _=>analyticAt_const) hF hM hD hR).1

theorem actual_meridional_parameter_rhs_is_analytic (p : ChartParameters)
    (r : PreparationParameters → TX StageSpace → LowerCKJet)
    (g : PreparationParameters → TX StageSpace → SpatialStageForcing)
    (N : PreparationParameters → TX StageSpace → Tangent)
    (c : PreparationParameters → TX StageSpace → Fin 5 → ℝ) (a : JointArgs (Fin 2))
    (H : let j := jointXPacked (jointSource r)
      AnalyticCKJetAt (jointSource r) a.1 ∧
      AnalyticTangent (fun q : JointArgs (Fin 2)=>jointSource N q.1) a ∧
      AnalyticSpatialForcingAt (fun q : JointArgs (Fin 2)=>jointSource g q.1) a ∧
      (∀ i,AnalyticAt ℝ (fun q : JointArgs (Fin 2)=>jointSource c q.1 i) a) ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j a).point ∧
      AnalyticAt ℝ (movingActualMark p) ((j a).point,(j a).spatialRate 2) ∧
      (offsetDecodedMatrix p (j a).point).det≠0 ∧ (analyticCKMatrix p (j a) (jointSource N a.1)).det≠0) :
    AnalyticAt ℝ (flatRhs (passiveRhs (meridionalParameterRhs p r g N c))) a := by
  obtain ⟨hJ,hN,hG,hC,hF,hM,hD,hR⟩ := H
  exact (original_CK_actual_spatial_solved_joint_analytic p
    (actual_x_parameter_lower_jet_analytic (jointSource r) a hJ) hN hG
    (cZ:=fun _ _=>0) (fun _=>analyticAt_const) hC hF hM hD hR).2

theorem actual_temporal_parameter_rhs_is_analytic (p : ChartParameters)
    (g : PreparationParameters → TX StageSpace → CKForcing)
    (N : PreparationParameters → TX StageSpace → Tangent) (a : JointArgs (Fin 3))
    (H : let j := temporalArgsLower (P:=JointTransverse)
      AnalyticTangent (fun q : JointArgs (Fin 3)=>jointSource N q.1) a ∧
      AnalyticCKForcingAt (fun q : JointArgs (Fin 3)=>jointSource g q.1) a ∧
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (j a).point ∧
      AnalyticAt ℝ (movingActualMark p) ((j a).point,(j a).spatialRate 2) ∧
      (offsetDecodedMatrix p (j a).point).det≠0 ∧ (analyticCKMatrix p (j a) (jointSource N a.1)).det≠0) :
    AnalyticAt ℝ (flatRhs (passiveRhs (temporalParameterRhs p g N))) a := by
  obtain ⟨hN,hG,hF,hM,hD,hR⟩ := H
  exact original_CK_actual_temporal_solved_joint_analytic p
    (actual_temporal_parameter_lower_jet_analytic a) hG hN hF hM hD hR

/-- The parameterized proof consumes the literal launch and acceleration
signals, which are jointly analytic in the independent physical
x,t,y and the four source amplitudes. -/
theorem actual_preparation_free_signals_jointly_analytic (n : ℕ) (α ζ w : ℝ)
    (q : PreparationParameters × ℝ × ℝ × ℝ) :
    AnalyticAt ℝ (fun u : PreparationParameters × ℝ × ℝ × ℝ => sourceZLaunch n u.1.1 u.2.2.2) q ∧
    AnalyticAt ℝ (fun u : PreparationParameters × ℝ × ℝ × ℝ => sourceTLaunch n u.1.2.1 α u.2.1 u.2.2.2) q ∧
    AnalyticAt ℝ (fun u : PreparationParameters × ℝ × ℝ × ℝ =>
      sourceTemporalPIncrement n u.1.2.1 ζ u.1.2.2.1 u.2.2.1 u.2.2.2) q ∧
    AnalyticAt ℝ (fun u : PreparationParameters × ℝ × ℝ × ℝ =>
      sourceTemporalCompletionIncrement w u.1.2.2.2 u.2.2.1) q := by
  have a : AnalyticAt ℝ (fun u : PreparationParameters × ℝ × ℝ × ℝ=>u.1) q := analyticAt_fst
  have b : AnalyticAt ℝ (fun u : PreparationParameters × ℝ × ℝ × ℝ=>u.2) q := analyticAt_snd
  exact original_actual_source_free_choices_jointly_analytic n (pFst a) (pFst (pSnd a))
    analyticAt_const (pFst b) analyticAt_const (pFst (pSnd (pSnd a))) (pSnd (pSnd (pSnd a)))
    (pFst (pSnd b)) (pSnd (pSnd b)) analyticAt_const

#print axioms actual_axial_parameter_rhs_is_analytic
#print axioms actual_meridional_parameter_rhs_is_analytic
#print axioms actual_temporal_parameter_rhs_is_analytic
#print axioms actual_preparation_free_signals_jointly_analytic
end
end SAQG.Sections.Gravity.MaterialExterior
