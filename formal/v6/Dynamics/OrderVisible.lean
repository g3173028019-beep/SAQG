import Dynamics.LoadedPair

/-! A rank-one load does not turn a truly two-visible-gap port into
a one-visible-gap port. Strictness is tested on the measured column,
not on eigenvalues belonging to invisible excitations. -/
noncomputable section
open Matrix SAQG.Quantum
open scoped Matrix
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def baseVisibleSpread (S : SpectralPort ι) : Prop :=
  ∃ i j, 0 < S.w i ∧ 0 < S.w j ∧ S.mass i ^2 ≠ S.mass j ^2

def loadedVisibleSpread (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) : Prop :=
  let P := loadedPort S c hc
  ∃ i j, 0 < P.p i ∧ 0 < P.p j ∧ P.mass i ≠ P.mass j

theorem spectralColumn_loadProjector (S : SpectralPort ι) :
    vecMulVec (spectralColumn S) (spectralColumn S) *ᵥ spectralColumn S = spectralColumn S := by
  have hD : spectralColumn S ⬝ᵥ spectralColumn S=1 := by
    simpa only [dotProduct,pow_two] using spectralColumn_unit S
  rw [vecMulVec_mulVec,hD,op_smul_eq_smul,one_smul]

theorem loadedVisibleSpread_of_base (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c)
    (hs : baseVisibleSpread S) : loadedVisibleSpread S c hc := by
  classical
  let P := loadedPort S c hc
  let D := loadedSquaredMass S c
  let D₀ : Matrix ι ι ℝ := diagonal (fun i => S.mass i ^2)
  let hD := loaded_posDef S c hc
  let U : Matrix ι ι ℝ := hD.isHermitian.eigenvectorUnitary
  let v := spectralColumn S
  have hU : U*Uᵀ=1 := by
    rw [transpose_star_real]
    exact Unitary.coe_mul_star_self hD.isHermitian.eigenvectorUnitary
  have hU' : Uᵀ*U=1 := by
    rw [transpose_star_real]
    exact Unitary.coe_star_mul_self hD.isHermitian.eigenvectorUnitary
  have hDiag : Uᵀ*D*U=diagonal P.mass := support_orthonormal_diagonalization D hD
  have hCol : P.column=Uᵀ *ᵥ v := rfl
  have hOne : ∃ i, 0 < P.p i := by
    by_contra! H
    have hh (i : ι) : P.p i = 0 := le_antisymm (H i) (P.p_nonneg i)
    have hz := P.p_unit
    simp only [hh,Finset.sum_const_zero] at hz
    norm_num at hz
  obtain ⟨i₀,hp₀⟩ := hOne
  by_contra H
  have hConst (i : ι) (hi : 0 < P.p i) : P.mass i=P.mass i₀ := by
    by_contra hn
    exact H ⟨i,i₀,hi,hp₀,hn⟩
  have hDcol : diagonal P.mass *ᵥ P.column=P.mass i₀ • P.column := by
    funext i
    rw [Matrix.mulVec_diagonal]
    change P.mass i*P.column i=P.mass i₀*P.column i
    by_cases hi : P.column i=0
    · simp [hi]
    · have hp : 0 < P.p i := by unfold SpectralPort.p; positivity
      rw [hConst i hp]
  have hDv : D *ᵥ v=P.mass i₀ • v := by
    have hCouple : diagonal P.mass *ᵥ (Uᵀ *ᵥ v)=Uᵀ *ᵥ (D *ᵥ v) := by
      rw [← hDiag,Matrix.mulVec_mulVec,Matrix.mul_assoc (Uᵀ*D) U Uᵀ,hU,
        Matrix.mul_one,← Matrix.mulVec_mulVec]
    rw [hCol,hCouple] at hDcol
    have HH := congrArg (fun q : ι→ℝ => U *ᵥ q) hDcol
    rw [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec,Matrix.mulVec_smul,
      Matrix.mulVec_mulVec,hU,Matrix.one_mulVec] at HH
    exact HH
  have hD₀v : D₀ *ᵥ v=(P.mass i₀-c) • v := by
    have hX : (D₀+c • vecMulVec v v) *ᵥ v = P.mass i₀ • v := hDv
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,spectralColumn_loadProjector] at hX
    rw [sub_smul]
    exact eq_sub_of_add_eq hX
  have hM (i : ι) (hi : 0 < S.w i) : S.mass i ^2=P.mass i₀-c := by
    have h := congrFun hD₀v i
    unfold D₀ at h
    rw [Matrix.mulVec_diagonal] at h
    change S.mass i ^2*v i=(P.mass i₀-c)*v i at h
    have hv : v i≠0 := (Real.sqrt_pos.2 hi).ne'
    exact mul_right_cancel₀ hv h
  obtain ⟨i,j,hi,hj,hij⟩ := hs
  exact hij ((hM i hi).trans (hM j hj).symm)

#print axioms loadedVisibleSpread_of_base
end SAQG.Full.Dynamics
