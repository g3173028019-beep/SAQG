import Causal.Section12RawCapFacts
/-! Literal registered local turns with arbitrary distinct slopes on the two
sides of a common flat cut, and arbitrary four-direction probes of all three tips. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 520000
def scaleSix (U : SixRays) (w v : ℝ) : SixRays := ![U 0,U 1,w⁻¹•U 2,v⁻¹•U 3,U 4,U 5]
def rawSix (T : CapTriple) (e : ShellEdge) := sixCapData T.mid (T.old-T.mid) (T.new-T.mid) T.shell e
theorem cap_scale_six (U : SixRays) {w v : ℝ} (W : 0<w) (V : 0<v) :
    capCircuit (scaleSix U w v)=capCircuit U := by
  unfold capCircuit
  dsimp only [scaleSix]
  exact raw_cap_scale W V (U 0) (U 1) (U 2) (U 3) (U 4) (U 5)
theorem scaled_six_eq (T : CapTriple) (w v : ℝ) (e : ShellEdge) :
    normCapData T w v e=scaleSix (rawSix T e) w v := by funext i;fin_cases i <;> rfl
theorem norm_cap_circuit {T : CapTriple} {w v : ℝ} (W : 0<w) (V : 0<v) {e : ShellEdge}
    (S : capStrict (normCapData T w v e)) : capCircuit (rawSix T e)=0 := by
  have Z : capCircuit (normCapData T w v e)=0 := cap_glue_general (V:=normCapData T w v e) S
  rw [scaled_six_eq,cap_scale_six _ W V] at Z
  exact Z
theorem raw_circuit_sum (T : CapTriple) (e : ShellEdge) (α β : RegisteredOpenHinge→ℝ)
    (Z : capCircuit (rawSix T e)=0) :
    middleFlatRegisteredTurn (edgeTable (slicePoints T.old T.mid T.shell)) α (.new e)+
    middleFlatRegisteredTurn (edgeTable (slicePoints T.mid T.new T.shell)) β (.old e)=α (.new e)+β (.old e) := by
  let U:=rawSix T e
  let c:=middleAmbientTurn (U 0) (U 1) (U 2) (U 4)+middleAmbientTurn (U 0) (U 1) (U 2) (U 5)
  let d:=middleAmbientTurn (U 0) (U 1) (U 3) (U 4)+middleAmbientTurn (U 0) (U 1) (U 3) (U 5)
  have L : middleFlatRegisteredTurn (edgeTable (slicePoints T.old T.mid T.shell)) α (.new e)=α (.new e)+c := left_native_cap_read T e α
  have R : middleFlatRegisteredTurn (edgeTable (slicePoints T.mid T.new T.shell)) β (.old e)=β (.old e)+d := right_native_cap_read T e β
  have H : c+d=0 := Z
  exact (congrArg₂ (·+·) L R).trans (add_cap_terms _ _ c d H)
theorem cap_registered_native (T : CapTriple) {w v : ℝ} (W : 0<w) (V : 0<v) (e : ShellEdge)
    (S : capStrict (normCapData T w v e)) (α β : RegisteredOpenHinge→ℝ) :
    middleFlatRegisteredTurn (edgeTable (slicePoints T.old T.mid T.shell)) α (.new e)+
    middleFlatRegisteredTurn (edgeTable (slicePoints T.mid T.new T.shell)) β (.old e)=α (.new e)+β (.old e) :=
  raw_circuit_sum T e α β (norm_cap_circuit (T:=T) (e:=e) W V S)

abbrev CutSlopes := (ℝ×ℝ)×(ℝ×ℝ)
def nativeCapState (P : CutSlopes) (e : ShellEdge) :=
  sixCapData (lateralCut P.1.1 P.1.2) (-lineVel P.2.1) (lineVel P.2.2) actualShellVector e

theorem native_reference_cap (e : ShellEdge) : nativeCapState ((2,0),(0,0)) e=refRays e := by
  funext i
  fin_cases i <;> simp [nativeCapState,sixCapData,refRays,referenceCapStep,MiddleTurnPath.a,MiddleTurnPath.b,
    MiddleTurnPath.x,MiddleTurnPath.y,MiddleTurnPath.l,MiddleTurnPath.r,MiddleTurnPath.along,MiddleTurnPath.ahead,
    MiddleTurnPath.p,MiddleTurnPath.q,actualFlatMiddleStepPoint,flatWardTip,flatWardShell,lateralCut,lineVel,heightTangent] <;>
    norm_num

theorem native_all_slope_caps : ∀ᶠ P : CutSlopes in 𝓝 ((2,0),(0,0)),∀ e,capStrict (nativeCapState P e) := by
  apply (Filter.eventually_all).mpr
  intro e
  have C : Continuous (fun P=>nativeCapState P e) := by
    apply continuous_pi;intro i
    fin_cases i <;> dsimp [nativeCapState,sixCapData,lateralCut,lineVel] <;> fun_prop
  have R:=cap_strict_open (reference_cap_strict e)
  rw [←native_reference_cap e] at R
  exact C.continuousAt.eventually R

#print axioms cap_registered_native
#print axioms native_reference_cap
#print axioms native_all_slope_caps
end
end SAQG.Causal.FacetTransport
