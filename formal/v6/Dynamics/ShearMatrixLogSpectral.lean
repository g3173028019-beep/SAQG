import Dynamics.ShearMatrixTraceVariation
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Order

/-! Identify the rigorously differentiated matrix integral with the true
positive Hermitian functional-calculus logarithm, by exact unitary
conjugation of the full integral. -/
namespace SAQG.Full.Dynamics
open Unitary
open MeasureTheory Set Filter Matrix
open scoped ComplexOrder Topology Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 600000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem shear_matrix_log_exact_conjugation (u : unitary (@ShearLogMat ι)) (A : @ShearLogMat ι) :
    shearIntegrableMatrixLog (conjStarAlgAut ℂ _ u A) =
      conjStarAlgAut ℂ _ u (shearIntegrableMatrixLog A) := by
  let C := conjStarAlgAut ℂ (@ShearLogMat ι) u
  let L := C.toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv
  change (∫ t in Ioi (0:ℝ),shearLogResolventIntegrand t (C A)) =
    L (∫ t in Ioi (0:ℝ),shearLogResolventIntegrand t A)
  rw [←L.integral_comp_comm]
  apply integral_congr_ae
  refine .of_forall fun t=>?_
  change shearLogResolventIntegrand t (C A)=C (shearLogResolventIntegrand t A)
  simp only [shearLogResolventIntegrand,map_sub,map_smul,map_one,map_add,map_ringInverse]

theorem actual_positive_hermitian_matrix_log [Nonempty ι] (A : @ShearLogMat ι)
    (H : A.PosDef) :
    shearIntegrableMatrixLog A=cfc Real.log A := by
  let HH := H.isHermitian
  let lam := HH.eigenvalues
  obtain ⟨i,_,I⟩ := Finset.exists_min_image Finset.univ lam Finset.univ_nonempty
  have D : 0<lam i := H.eigenvalues_pos i
  have G (j : ι) : lam i≤lam j := I j (Finset.mem_univ j)
  let u := HH.eigenvectorUnitary
  have E : A=conjStarAlgAut ℂ _ u (shearLoadedDiagonal lam) := HH.spectral_theorem
  calc
    _ = shearIntegrableMatrixLog (conjStarAlgAut ℂ _ u (shearLoadedDiagonal lam)) := congrArg _ E
    _ = conjStarAlgAut ℂ _ u (shearIntegrableMatrixLog (shearLoadedDiagonal lam)) :=
      shear_matrix_log_exact_conjugation u _
    _ = cfc Real.log A := by
      rw [shear_resolvent_integral_is_spectral_log lam (lam i) D G,HH.cfc_eq]
      rfl

#print axioms actual_positive_hermitian_matrix_log
end
end SAQG.Full.Dynamics
