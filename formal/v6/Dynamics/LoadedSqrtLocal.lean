import Dynamics.MatrixSqrtLocal

/-! Apply the positive-cone square-root derivative to the actual
rank-one loading of the measured guide. The h≥0 endpoint is relative;
interior load derivatives are two-sided. This does not choose a law
that changes the load during a physical strain. -/
noncomputable section
open Filter Set Matrix SAQG.Quantum
open scoped Topology Matrix Matrix.Norms.L2Operator MatrixOrder
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

def loadedProperMassMatrix (S : SpectralPort ι) (c : ℝ) : Mat :=
  CFC.sqrt (loadedSquaredMass S c)

def loadedProperMassSlope (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) : Mat :=
  (matrixSquareEquiv (loadedProperMassMatrix S c)
    (matrixRoot_square_pos (loadedSquaredMass S c) (loaded_posDef S c hc))).symm
      (vecMulVec (spectralColumn S) (spectralColumn S))

theorem loadedProperMass_posDef (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) :
    (loadedProperMassMatrix S c).PosDef :=
  matrixRoot_square_pos (loadedSquaredMass S c) (loaded_posDef S c hc)

theorem loadedProperMass_square (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) :
    loadedProperMassMatrix S c*loadedProperMassMatrix S c = loadedSquaredMass S c := by
  rw [← pow_two,loadedProperMassMatrix,CFC.sq_sqrt (loadedSquaredMass S c)
    (loaded_posDef S c hc).posSemidef.nonneg]

theorem loadedProperMass_hasDerivWithinAt (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) :
    HasDerivWithinAt (loadedProperMassMatrix S) (loadedProperMassSlope S c hc) (Ici 0) c := by
  have hM : MapsTo (loadedSquaredMass S) (Ici 0) {D : Mat | 0 ≤ D} :=
    fun r hr => (loaded_posDef S r hr).posSemidef.nonneg
  have H := matrixRoot_hasFDerivWithinAt (loadedSquaredMass S c) (loaded_posDef S c hc)
  exact H.comp_hasDerivWithinAt c (loadedSquaredMass_hasDerivAt S c).hasDerivWithinAt hM

theorem loadedProperMass_hasDerivAt (S : SpectralPort ι) (c : ℝ) (hc : 0 < c) :
    HasDerivAt (loadedProperMassMatrix S) (loadedProperMassSlope S c hc.le) c :=
  (loadedProperMass_hasDerivWithinAt S c hc.le).hasDerivAt
    (mem_of_superset (Ioi_mem_nhds hc) Ioi_subset_Ici_self)

theorem loadedProperMassSlope_sylvester (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) :
    loadedProperMassMatrix S c*loadedProperMassSlope S c hc+
      loadedProperMassSlope S c hc*loadedProperMassMatrix S c =
      vecMulVec (spectralColumn S) (spectralColumn S) := by
  let E := matrixSquareEquiv (loadedProperMassMatrix S c) (loadedProperMass_posDef S c hc)
  rw [← matrixSquareEquiv_apply (loadedProperMassMatrix S c) (loadedProperMass_posDef S c hc)]
  exact E.apply_symm_apply _

/-- Exact, including off-diagonal entries, in the instantaneous
positive-root eigenframe. No differentiable moving frame is
introduced. -/
theorem loadedProperMassSlope_eigenentry (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i j : ι) :
    let B := loadedProperMassMatrix S c
    let hB := loadedProperMass_posDef S c hc
    let U : Mat := hB.isHermitian.eigenvectorUnitary
    let w := Uᵀ *ᵥ spectralColumn S
    let μ := hB.isHermitian.eigenvalues
    (Uᵀ*loadedProperMassSlope S c hc*U) i j = w i*w j/(μ i+μ j) := by
  intro B hB U w μ
  let X := loadedProperMassSlope S c hc
  let Y := Uᵀ*X*U
  have hUU : U*Uᵀ=1 := by
    rw [transpose_star_real]
    exact Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hD : Uᵀ*B*U = diagonal μ := support_orthonormal_diagonalization B hB
  have hd₁ : diagonal μ*Y = Uᵀ*(B*X)*U := by
    unfold Y
    rw [← hD]
    calc
      _ = Uᵀ*B*(U*Uᵀ)*X*U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU,Matrix.mul_one,Matrix.mul_assoc Uᵀ B X]
  have hd₂ : Y*diagonal μ = Uᵀ*(X*B)*U := by
    unfold Y
    rw [← hD]
    calc
      _ = Uᵀ*X*(U*Uᵀ)*B*U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU,Matrix.mul_one,Matrix.mul_assoc Uᵀ X B]
  have H : Y*diagonal μ+diagonal μ*Y = vecMulVec w w := by
    rw [hd₂,hd₁,← Matrix.add_mul,← Matrix.mul_add,add_comm (X*B)]
    rw [show B*X+X*B = vecMulVec (spectralColumn S) (spectralColumn S) from
      loadedProperMassSlope_sylvester S c hc]
    exact rank_one_in_frame U (spectralColumn S)
  exact positiveDiagonal_sylvester_entry μ w Y hB.eigenvalues_pos H i j

#print axioms loadedProperMass_hasDerivWithinAt
#print axioms loadedProperMass_hasDerivAt
#print axioms loadedProperMassSlope_eigenentry
end SAQG.Full.Dynamics
