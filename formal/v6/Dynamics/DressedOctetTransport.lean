import Dynamics.DressedFourCopies

/-! Inverse of the exact coordinate alignment of the original signed octet.
Internal use only: none of these coordinate transformations changes the port. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix Kronecker
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {α β δ a b c : Type*} [Fintype α] [Fintype β] [Fintype δ]
  [Fintype a] [Fintype b] [Fintype c]

def undoDressedCoordinates (e : α ≃ a) (f : β ≃ b)
    (L : Matrix α α ℝ) (R : Matrix β β ℝ)
    (A : Matrix a b ℝ) : Matrix α β ℝ :=
  L*A.submatrix e f*Rᵀ

theorem undoDressedCoordinates_mul [DecidableEq β] (e : α ≃ a) (f : β ≃ b) (g : δ ≃ c)
    (L : Matrix α α ℝ) (R : Matrix β β ℝ) (Q : Matrix δ δ ℝ)
    (hR : Rᵀ*R=1) (A : Matrix a b ℝ) (B : Matrix b c ℝ) :
    undoDressedCoordinates e g L Q (A*B)=
      undoDressedCoordinates e f L R A * undoDressedCoordinates f g R Q B := by
  unfold undoDressedCoordinates
  rw [←Matrix.submatrix_mul_equiv A B e f g]
  calc
    _ = L*A.submatrix e f*(Rᵀ*R)*B.submatrix f g*Qᵀ := by
      rw [hR,Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem undoDressedCoordinates_transpose (e : α ≃ a) (f : β ≃ b)
    (L : Matrix α α ℝ) (R : Matrix β β ℝ) (A : Matrix a b ℝ) :
    (undoDressedCoordinates e f L R A)ᵀ=undoDressedCoordinates f e R L Aᵀ := by
  simp only [undoDressedCoordinates,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.transpose_submatrix,Matrix.mul_assoc]

theorem undoDressedCoordinates_add (e : α ≃ a) (f : β ≃ b)
    (L : Matrix α α ℝ) (R : Matrix β β ℝ) (A B : Matrix a b ℝ) :
    undoDressedCoordinates e f L R (A+B)=
      undoDressedCoordinates e f L R A+undoDressedCoordinates e f L R B := by
  unfold undoDressedCoordinates
  have h : (A+B).submatrix e f=A.submatrix e f+B.submatrix e f := rfl
  rw [h,Matrix.mul_add,Matrix.add_mul]

theorem undoDressedCoordinates_smul (e : α ≃ a) (f : β ≃ b)
    (L : Matrix α α ℝ) (R : Matrix β β ℝ) (s : ℝ) (A : Matrix a b ℝ) :
    undoDressedCoordinates e f L R (s • A)=s • undoDressedCoordinates e f L R A := by
  unfold undoDressedCoordinates
  have h : (s • A).submatrix e f=s • A.submatrix e f := rfl
  rw [h,Matrix.mul_smul,Matrix.smul_mul]

theorem undoDressedCoordinates_one [DecidableEq α] [DecidableEq a] (e : α ≃ a)
    (L : Matrix α α ℝ) (hL : Lᵀ*L=1) :
    undoDressedCoordinates e e L L 1=1 := by
  rw [undoDressedCoordinates,Matrix.submatrix_one_equiv,Matrix.mul_one]
  exact mul_eq_one_comm.mp hL

theorem undoDressedCoordinates_after [DecidableEq α] [DecidableEq β]
    (e : α ≃ a) (f : β ≃ b) (L : Matrix α α ℝ) (R : Matrix β β ℝ)
    (hL : Lᵀ*L=1) (hR : Rᵀ*R=1) (A : Matrix α β ℝ) :
    undoDressedCoordinates e f L R ((Lᵀ*A*R).submatrix e.symm f.symm)=A := by
  unfold undoDressedCoordinates
  rw [Matrix.submatrix_submatrix]
  simp only [Equiv.symm_comp_self,Matrix.submatrix_id_id]
  calc
    _ = (L*Lᵀ)*A*(R*Rᵀ) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [mul_eq_one_comm.mp hL,mul_eq_one_comm.mp hR,Matrix.one_mul,Matrix.mul_one]

def dressedFourfold (A : Matrix a b ℝ) : Matrix (a×Half) (b×Half) ℝ :=
  A ⊗ₖ (1:Matrix Half Half ℝ)

theorem dressedFourfold_mul (A : Matrix a b ℝ) (B : Matrix b c ℝ) :
    dressedFourfold (A*B)=dressedFourfold A*dressedFourfold B := by
  simp only [dressedFourfold,←Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem dressedFourfold_transpose (A : Matrix a b ℝ) :
    (dressedFourfold A)ᵀ=dressedFourfold Aᵀ := by
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases h : u=v
  · subst v
    simp only [dressedFourfold,Matrix.transpose_apply,Matrix.kronecker_apply,
      Matrix.one_apply,ite_true,mul_one]
  · simp only [dressedFourfold,Matrix.transpose_apply,Matrix.kronecker_apply,
      Matrix.one_apply,if_neg h,if_neg (Ne.symm h),mul_zero]

theorem dressedFourfold_add (A B : Matrix a b ℝ) :
    dressedFourfold (A+B)=dressedFourfold A+dressedFourfold B := by
  exact Matrix.add_kronecker _ _ _

theorem dressedFourfold_smul (s : ℝ) (A : Matrix a b ℝ) :
    dressedFourfold (s • A)=s • dressedFourfold A := by
  exact Matrix.smul_kronecker _ _ _

theorem dressedFourfold_one [DecidableEq a] : dressedFourfold (1:Matrix a a ℝ)=1 :=
  Matrix.one_kronecker_one

theorem dressedFourfold_diagonal [DecidableEq a] (f : a→ℝ) :
    dressedFourfold (diagonal f)=diagonal (fun i => f i.1) := by
  rw [dressedFourfold,←Matrix.diagonal_one,Matrix.diagonal_kronecker_diagonal]
  simp only [Pi.one_apply,mul_one]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dressedBodyLift (x a b : ℝ) (A : Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ) :=
  undoDressedCoordinates (dressedAmbientSplit ι) (dressedAmbientSplit ι)
    (dressedAmbientGauge x a b) (dressedAmbientGauge x a b) (dressedFourfold A)

def dressedCopyLift (x a b : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :=
  undoDressedCoordinates dressedCopySplit dressedCopySplit
    (dressedCopyGauge x a b) (dressedCopyGauge x a b) (dressedFourfold A)

def dressedColumnLift (x a b : ℝ) (A : Matrix (SignedBlockIndex ι) (Fin 2) ℝ) :=
  undoDressedCoordinates (dressedAmbientSplit ι) dressedCopySplit
    (dressedAmbientGauge x a b) (dressedCopyGauge x a b) (dressedFourfold A)

theorem dressedBodyLift_actual (S : SpectralPort ι) (x a b : ℝ) :
    dressedBodyLift x a b (realSignedScalarBody S (dressedRadialLoad x a b))=
      tensorMass (diagonal S.mass) S.column x a b := by
  unfold dressedBodyLift dressedFourfold
  let W := dressedAmbientGauge (ι:=ι) x a b
  let D := tensorMass (diagonal S.mass) S.column x a b
  have hA : Wᵀ*D*W=tensorMass (diagonal S.mass) S.column (dressedRadialLoad x a b) 0 0 :=
    actual_dressed_octet_alignment (diagonal S.mass) S.column x a b
  rw [←actual_aligned_octet_is_four_signed_bodies S (dressedRadialLoad x a b),←hA]
  exact undoDressedCoordinates_after _ _ W W (dressed_ambient_gauge_orthogonal x a b)
    (dressed_ambient_gauge_orthogonal x a b) D

theorem dressedCopyLift_actual (x a b : ℝ) :
    dressedCopyLift x a b dressedScalarGrading=G0 := by
  let Q := dressedCopyGauge x a b
  let f := dressedCopySplit
  have hO : Qᵀ*Q=1 := dressed_copy_gauge_orthogonal x a b
  have hG : Qᵀ*G0*Q=G0 := dressed_copy_gauge_grading x a b
  have hSub : (Qᵀ*G0*Q).submatrix f.symm f.symm=dressedFourfold dressedScalarGrading :=
    (congrArg (fun A : Matrix Copy Copy ℝ => A.submatrix f.symm f.symm) hG).trans
      dressed_split_incident_grading
  change undoDressedCoordinates f f Q Q (dressedFourfold dressedScalarGrading)=G0
  calc
    _ = undoDressedCoordinates f f Q Q ((Qᵀ*G0*Q).submatrix f.symm f.symm) :=
      congrArg (undoDressedCoordinates f f Q Q) hSub.symm
    _ = _ := by
      let A : Matrix Copy Copy ℝ := G0
      let C : Matrix Copy Copy ℝ := Qᵀ*A*Q
      have hBack : (C.submatrix f.symm f.symm).submatrix f f=C := by
        ext i j
        simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply]
      have hRight : Q*Qᵀ=1 := mul_eq_one_comm.mp hO
      change Q*(C.submatrix f.symm f.symm).submatrix f f*Qᵀ=A
      rw [hBack]
      calc
        _ = (Q*Qᵀ)*A*(Q*Qᵀ) := by unfold C; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hRight,Matrix.one_mul,Matrix.mul_one]

theorem dressedColumnLift_actual (S : SpectralPort ι) (x a b : ℝ) :
    dressedColumnLift x a b (dressedScalarIncident S)=contactEmbed S.column := by
  let L := dressedAmbientGauge (ι:=ι) x a b
  let Q := dressedCopyGauge x a b
  let E : Matrix (ι×Copy) Copy ℝ := contactEmbed S.column
  let e := dressedAmbientSplit ι
  let f := dressedCopySplit
  have hLeft : Lᵀ*L=1 := dressed_ambient_gauge_orthogonal x a b
  have hRight : Qᵀ*Q=1 := dressed_copy_gauge_orthogonal x a b
  have hMount : L*E=E*Q := actual_dressed_octet_mounting_alignment S.column x a b
  have H : Lᵀ*E*Q=E := by
    rw [Matrix.mul_assoc,←hMount,←Matrix.mul_assoc,hLeft,Matrix.one_mul]
  have he : E.submatrix e.symm f.symm=dressedFourfold (dressedScalarIncident S) :=
    actual_aligned_octet_is_four_original_incidents S
  change undoDressedCoordinates e f L Q (dressedFourfold (dressedScalarIncident S))=E
  have hSub : (Lᵀ*E*Q).submatrix e.symm f.symm=dressedFourfold (dressedScalarIncident S) :=
    (congrArg (fun A : Matrix (ι×Copy) Copy ℝ => A.submatrix e.symm f.symm) H).trans he
  calc
    _ = undoDressedCoordinates e f L Q ((Lᵀ*E*Q).submatrix e.symm f.symm) :=
      congrArg (undoDressedCoordinates e f L Q) hSub.symm
    _ = _ := undoDressedCoordinates_after e f L Q hLeft hRight E

#print axioms dressedBodyLift_actual
#print axioms dressedCopyLift_actual
#print axioms dressedColumnLift_actual
end SAQG.Full.Dynamics
