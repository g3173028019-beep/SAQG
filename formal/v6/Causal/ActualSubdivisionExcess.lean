import Causal.ActualSubdivisionDefect

/-! Exact magnitude of the verified chronological defect on the actual
source clock. All three terms use the same measured shell parameters
and their independently certified stationary physical responses. -/
namespace SAQG.Causal.FacetTransport
noncomputable section

def actualChronologicalSource (s : ActualChronologicalSpan) (c : ℝ) (hc : 0<c) : StepGeometry ℝ :=
  match s with
  | .first => sourceReferenceStep c hc
  | .second => secondSourceStep c hc
  | .direct => directSourceStep c hc

def chronRawFactorRat (s : ActualChronologicalSpan) : ℚ :=
  let x := chronOld s
  let y := chronNew s
  let a := sourceReferenceARat
  let E := sourceReferenceEquatorRat
  let Z := sourceReferencePolesRat
  16*(y-x)*(2*E+Z+3*a*x*y)/(9*x*y*(E+a*x*y)^2)

private theorem chron_source_const (s : ActualChronologicalSpan) (c : ℝ) (hc : 0<c) :
    let W := actualChronologicalSource s c hc
    W.sqrtA=(sourceReferenceStep c hc).sqrtA ∧
    W.volume=(sourceReferenceStep c hc).volume ∧ W.equator=sourceReferenceEquatorRat ∧
    W.poles=sourceReferencePolesRat ∧ W.charge=c ∧ W.x=(chronOld s:ℝ) ∧ W.y=(chronNew s:ℝ) := by
  cases s <;> norm_num [actualChronologicalSource,sourceReferenceStep,secondSourceStep,directSourceStep,chronOld,chronNew]

theorem exact_actual_chronological_time_ratio (s : ActualChronologicalSpan) (c : ℝ) (hc : 0<c) :
    (actualChronologicalSource s c hc).tau =
      (√referenceCellVolumeSquare/c)*(chronRawFactorRat s:ℝ) := by
  let W := actualChronologicalSource s c hc
  obtain ⟨S,V,E,Z,C,X,Y⟩ := chron_source_const s c hc
  have M : W.a=(sourceReferenceARat:ℝ) := by
    unfold StepGeometry.a
    rw [S]
    exact actual_source_reference_a c hc
  have D : (sourceReferenceStep c hc).D=(sourceReferenceStep c hc).sqrtA := by
    change _*((2:ℝ)-1)=_
    norm_num
  have G : W.volume*W.sqrtA=√referenceCellVolumeSquare := by
    rw [V,S,← D,actual_source_reference_volume_times_d]
  have wx : W.x≠0 := W.x_pos.ne'
  have wy : W.y≠0 := (W.x_pos.trans W.ordered).ne'
  have hL : W.L≠0 := W.L_pos.ne'
  have H : (2*W.equator+W.poles+3*W.a*W.x*W.y)=W.H := rfl
  have L : (W.equator+W.a*W.x*W.y)=W.L := rfl
  change W.tau=_
  rw [W.tau_closed]
  have J : W.volume*W.D=√referenceCellVolumeSquare*(W.y-W.x) := by
    unfold StepGeometry.D
    rw [← mul_assoc,G]
  have J' : 16*W.volume*W.D=16*(W.volume*W.D) := by ring
  rw [J',J]
  have Q : (chronRawFactorRat s:ℝ)=16*(W.y-W.x)*W.H/(9*W.x*W.y*W.L^2) := by
    unfold chronRawFactorRat
    push_cast
    rw [← X,← Y,← E,← Z,← M,H,L]
  rw [Q,C]
  field_simp [hc.ne',wx,wy,hL]

theorem exact_actual_subdivision_excess (c : ℝ) (hc : 0<c) :
    (sourceReferenceStep c hc).tau+(secondSourceStep c hc).tau-(directSourceStep c hc).tau =
      (√referenceCellVolumeSquare/c)*
        (6403373963070555517713469808705700000000000000000 / 184705837647827175226289261226197852123288612467381609) := by
  change (actualChronologicalSource .first c hc).tau+(actualChronologicalSource .second c hc).tau-
    (actualChronologicalSource .direct c hc).tau = _
  simp only [exact_actual_chronological_time_ratio]
  rw [← mul_add,← mul_sub]
  have Q : chronRawFactorRat .first+chronRawFactorRat .second-chronRawFactorRat .direct =
      6403373963070555517713469808705700000000000000000/184705837647827175226289261226197852123288612467381609 := by
    decide +kernel
  have E := congrArg (fun q : ℚ => (q:ℝ)) Q
  push_cast at E
  rw [E]

#print axioms exact_actual_chronological_time_ratio
#print axioms exact_actual_subdivision_excess
end
end SAQG.Causal.FacetTransport
