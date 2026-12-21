import CK.ActualStageSourceExistence
/-! The physical lower jets of all three Cauchy equations are analytic
readouts of the literal argument. For early stages only the true previously
specified reference slots need to be analytic as functions of chart point. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1800000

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

private theorem argument_analytic_reads {I : Type*} [Fintype I] (a : SourceArgs I) :
    AnalyticAt ℝ (fun q : SourceArgs I=>q.2.1) a ∧
    AnalyticAt ℝ (fun q : SourceArgs I=>q.2.2.1) a ∧
    (∀ i,AnalyticAt ℝ (fun q : SourceArgs I=>q.2.2.2.1 i) a) ∧
    (∀ i k,AnalyticAt ℝ (fun q : SourceArgs I=>q.2.2.2.2.1 i k) a) ∧
    ∀ i,AnalyticAt ℝ (fun q : SourceArgs I=>q.2.2.2.2.2 i) a := by
  have S := pSnd (analyticAt_id : AnalyticAt ℝ (id : SourceArgs I→SourceArgs I) a)
  have T := pSnd S
  have U := pSnd T
  have V := pSnd U
  exact ⟨pFst S,pFst T,fun i=>pCoord (pFst U) i,
    fun i k=>pCoord (pCoord (pFst V) i) k,fun i=>pCoord (pSnd V) i⟩

theorem actual_temporal_argument_lower_jet_is_analytic (a : SourceArgs (Fin 3)) :
    AnalyticCKJetAt (temporalArgsLower (P:=StageSpace)) a := by
  obtain ⟨X,V,D,DD,DV⟩:=argument_analytic_reads a
  exact ⟨X,V,D,DD,DV⟩

theorem actual_z_packed_argument_lower_jet_is_analytic (r : TX StageSpace→LowerCKJet)
    (a : SourceArgs Unit) (H : AnalyticCKJetAt r a.1) : AnalyticCKJetAt (zSourcePacked r) a := by
  obtain ⟨X,V,D,DD,DV⟩:=argument_analytic_reads a
  have P : AnalyticAt ℝ (fun q : SourceArgs Unit=>q.1) a:=analyticAt_fst
  refine ⟨X,H.sRate.comp P,?_,?_,fun i=>(H.mixed i).comp P⟩
  · intro i;fin_cases i
    · exact V
    · exact (H.space 1).comp P
    · exact D ()
  · intro i k;fin_cases i <;> fin_cases k
    all_goals first | exact DD () () | exact DV () | exact (H.space2 _ _).comp P

theorem actual_x_packed_argument_lower_jet_is_analytic (r : TX StageSpace→LowerCKJet)
    (a : SourceArgs (Fin 2)) (H : AnalyticCKJetAt r a.1) : AnalyticCKJetAt (xSourcePacked r) a := by
  obtain ⟨X,V,D,DD,DV⟩:=argument_analytic_reads a
  have P : AnalyticAt ℝ (fun q : SourceArgs (Fin 2)=>q.1) a:=analyticAt_fst
  refine ⟨X,H.sRate.comp P,?_,?_,fun i=>(H.mixed i).comp P⟩
  · intro i;fin_cases i
    · exact D 0
    · exact V
    · exact D 1
  · intro i k;fin_cases i <;> fin_cases k
    all_goals first | exact DD _ _ | exact DV _ | exact (H.space2 1 1).comp P

#print axioms actual_temporal_argument_lower_jet_is_analytic
#print axioms actual_z_packed_argument_lower_jet_is_analytic
#print axioms actual_x_packed_argument_lower_jet_is_analytic
end
end SAQG.Sections.Gravity.MaterialExterior
