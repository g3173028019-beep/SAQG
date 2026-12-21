import Dynamics.OrderedChiralVertex
import Dynamics.LoadedSqrtLocal

/-! The same loaded positive matrix whose spectrum made the three
responses also supplies the two-gap chiral actuator. -/
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_loaded_real_actuator_symmetric (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) :
    (loadedProperMassSlope S c hc)ᵀ = loadedProperMassSlope S c hc := by
  let B := loadedProperMassMatrix S c
  let A := loadedProperMassSlope S c hc
  let P := vecMulVec (spectralColumn S) (spectralColumn S)
  have hB := (loadedProperMass_posDef S c hc).isHermitian
  have hBt : Bᵀ=B := by rw [transpose_star_real]; exact hB
  have h : B*A+A*B=P := loadedProperMassSlope_sylvester S c hc
  have htr := congrArg Matrix.transpose h
  simp only [Matrix.transpose_add,Matrix.transpose_mul,hBt,P,transpose_vecMulVec] at htr
  let E := matrixSquareEquiv B (loadedProperMass_posDef S c hc)
  change Aᵀ=A
  apply E.injective
  change matrixSquareEquiv B _ Aᵀ = matrixSquareEquiv B _ A
  simp only [matrixSquareEquiv_apply]
  rw [h]
  simpa only [add_comm] using htr

private theorem real_symmetric_complex_selfadjoint (A : Matrix ι ι ℝ)
    (hA : Aᵀ=A) : star (A.map Complex.ofRealHom) = A.map Complex.ofRealHom := by
  ext i j
  change star (Complex.ofReal (A j i)) = Complex.ofReal (A i j)
  rw [Complex.star_def,Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrArg (fun M : Matrix ι ι ℝ => M i j) hA)

theorem actual_loaded_two_gap_vertex_derivatives (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) :
    let A := (loadedProperMassSlope S c hc).map Complex.ofRealHom
    let B := (loadedProperMassMatrix S c).map Complex.ofRealHom
    let P := (vecMulVec (spectralColumn S) (spectralColumn S)).map Complex.ofRealHom
    let X := Complex.I • A
    HasDerivAt (signedVertexMass X B) (Complex.I • P) 0 ∧
      HasDerivAt (fun t : ℝ => star (signedVertexMass X B t)*signedVertexMass X B t)
        (Complex.I • (B*P-P*B)) 0 := by
  intro A B P X
  have hA : star A=A := real_symmetric_complex_selfadjoint _ (actual_loaded_real_actuator_symmetric S c hc)
  have hBt : (loadedProperMassMatrix S c)ᵀ = loadedProperMassMatrix S c := by
    rw [transpose_star_real]
    exact (loadedProperMass_posDef S c hc).isHermitian
  have hB : star B=B := real_symmetric_complex_selfadjoint _ hBt
  have h := congrArg (fun M : Matrix ι ι ℝ => M.map Complex.ofRealHom)
    (loadedProperMassSlope_sylvester S c hc)
  rw [Matrix.map_add _ (map_add Complex.ofRealHom),Matrix.map_mul,Matrix.map_mul] at h
  change B*A+A*B=P at h
  exact two_gap_matrix_vertex_derivatives A B P hA hB (by rwa [add_comm])

#print axioms actual_loaded_real_actuator_symmetric
#print axioms actual_loaded_two_gap_vertex_derivatives
end
end SAQG.Full.Dynamics
