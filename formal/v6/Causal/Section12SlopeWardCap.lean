import Causal.Section12MatchedCap
/-! The common Q, independently chosen tip displacements and arbitrary
unequal positive widths realize the native cap cancellation as an actual
locally constant function of the perturbation, not just its central value. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 550000
def tiltedTriple (P : CutSlopes) (w v Q : ℝ) (o m n : TipDirections) (t : ℝ) : CapTriple :=
  ⟨tiltedWardTip (P.1.1-w) (P.1.2-w*P.2.1) o t,tiltedWardTip P.1.1 P.1.2 m t,
    tiltedWardTip (P.1.1+v) (P.1.2+v*P.2.2) n t,flatWardShell Q t⟩

private theorem old_ray (p z w b : ℝ) (H : 0<w) :
    w⁻¹•(lateralCut (p-w) (z-w*b)-lateralCut p z)= -lineVel b := by
  have D : lateralCut (p-w) (z-w*b)-lateralCut p z=w•(-lineVel b) := by
    ext <;> dsimp [lateralCut,heightTangent,northAxis,lineVel] <;> ring
  rw [D,←mul_smul,inv_mul_cancel₀ H.ne',one_smul]

private theorem new_ray (p z v b : ℝ) (H : 0<v) :
    v⁻¹•(lateralCut (p+v) (z+v*b)-lateralCut p z)= lineVel b := by
  have D : lateralCut (p+v) (z+v*b)-lateralCut p z=v•lineVel b := by
    ext <;> dsimp [lateralCut,heightTangent,northAxis,lineVel] <;> ring
  rw [D,←mul_smul,inv_mul_cancel₀ H.ne',one_smul]

theorem perturbed_cap_zero (P : CutSlopes) {w v : ℝ} (W : 0<w) (V : 0<v) (Q : ℝ)
    (o m n : TipDirections) (e : ShellEdge) :
    normCapData (tiltedTriple P w v Q o m n 0) w v e=nativeCapState P e := by
  unfold normCapData tiltedTriple nativeCapState
  simp only [tiltedWardTip,flatWardShell,zero_smul,add_zero,old_ray _ _ _ _ W,new_ray _ _ _ _ V]
  rw [show flatWardShell Q 0=actualShellVector from funext (flat_ward_shell_at_zero Q)]

theorem actual_two_slope_ward_caps : ∀ᶠ P : CutSlopes in 𝓝 ((2,0),(0,0)),
    ∀ w v : ℝ,0<w→0<v→∀ Q : ℝ,∀ o m n : TipDirections,∀ α β : RegisteredOpenHinge→ℝ,
    ∀ᶠ t in 𝓝 (0:ℝ),∀ e : ShellEdge,
    let T:=tiltedTriple P w v Q o m n t
    middleFlatRegisteredTurn (edgeTable (slicePoints T.old T.mid T.shell)) α (.new e)+
    middleFlatRegisteredTurn (edgeTable (slicePoints T.mid T.new T.shell)) β (.old e)=α (.new e)+β (.old e) := by
  filter_upwards [native_all_slope_caps] with P C w v W V Q o m n α β
  apply (Filter.eventually_all).mpr
  intro e
  let T:=tiltedTriple P w v Q o m n
  have A : Continuous (fun t=>normCapData (T t) w v e) := by
    apply continuous_pi;intro i;fin_cases i <;>
      dsimp [normCapData,sixCapData,T,tiltedTriple,tiltedWardTip,flatWardShell] <;> fun_prop
  have R := cap_strict_open (C e)
  rw [←perturbed_cap_zero P W V Q o m n e] at R
  filter_upwards [A.continuousAt.eventually R] with t G
  exact cap_registered_native _ W V _ G _ _

#print axioms perturbed_cap_zero
#print axioms actual_two_slope_ward_caps
end
end SAQG.Causal.FacetTransport
