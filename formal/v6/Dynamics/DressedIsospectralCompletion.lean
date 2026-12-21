import Dynamics.DressedOctetReadout
import Dynamics.OrderedChiralVertex
import Mathlib.Analysis.Matrix.PosDef

/-! The optional isospectral finite-strain completion in §18.07.
The positive Sylvester control solves the genuine finite comparison.
Its own Hermitian eigenvectors reduce positivity to a scalar quadratic form.
No new fitted actual port or independent frequency insertion is used. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum WithLp NormedSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1300000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

private theorem dressed_positive_square_posDef (B : M) (hB : B.PosDef) : (B^2).PosDef := by
  have h : Bᴴ=B := hB.isHermitian.eq
  have h' := (Matrix.PosDef.one : (1:M).PosDef).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit hB.isUnit)
  simpa only [h,Matrix.one_mul,Matrix.mul_one,pow_two] using h'

def dressedPositiveSylvester (B P : M) (hB : B.PosDef) : M :=
  (matrixSquareEquiv (CFC.sqrt (B^2))
    (matrixRoot_square_pos (B^2) (dressed_positive_square_posDef B hB))).symm P

theorem actual_sylvester_solution_positive_semidefinite (A B P : M)
    (hA : Aᵀ=A) (hB : B.PosDef) (hP : P.PosSemidef) (h : A*B+B*A=P) :
    A.PosSemidef := by
  have hAH : A.IsHermitian := by
    change star A=A
    rw [←transpose_star_real,hA]
  apply hAH.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let v : ι→ℝ := ⇑(hAH.eigenvectorBasis i)
  let lam := hAH.eigenvalues i
  have hv : v≠0 := (ofLp_eq_zero 2).ne.2 (hAH.eigenvectorBasis.orthonormal.ne_zero i)
  have he : A *ᵥ v=lam • v := hAH.mulVec_eigenvectorBasis i
  have hb : 0<v ⬝ᵥ (B *ᵥ v) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv
  have hp : 0≤v ⬝ᵥ (P *ᵥ v) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg v
  have h₁ : v ⬝ᵥ ((A*B) *ᵥ v)=lam*(v ⬝ᵥ (B *ᵥ v)) := by
    rw [←Matrix.mulVec_mulVec]
    calc
      _ = v ⬝ᵥ (Aᵀ *ᵥ (B *ᵥ v)) := by rw [hA]
      _ = (B *ᵥ v) ⬝ᵥ (A *ᵥ v) := Matrix.dotProduct_transpose_mulVec _ _ _
      _ = _ := by rw [he,dotProduct_smul,dotProduct_comm (B *ᵥ v) v]; rfl
  have h₂ : v ⬝ᵥ ((B*A) *ᵥ v)=lam*(v ⬝ᵥ (B *ᵥ v)) := by
    rw [←Matrix.mulVec_mulVec,he,Matrix.mulVec_smul,dotProduct_smul]
    rfl
  have hq : 0≤(2*lam)*(v ⬝ᵥ (B *ᵥ v)) := by
    rw [←h,Matrix.add_mulVec,dotProduct_add,h₁,h₂] at hp
    nlinarith only [hp]
  change 0≤lam
  by_contra! hn
  exact (not_lt_of_ge hq) (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hn) hb)

theorem dressed_positive_sylvester_control (B P : M) (hB : B.PosDef) (hP : P.PosSemidef) :
    let A := dressedPositiveSylvester B P hB
    A.PosSemidef ∧ A*B+B*A=P := by
  intro A
  let D := B^2
  let K := CFC.sqrt D
  have hD : D.PosDef := dressed_positive_square_posDef B hB
  have hK : K=B := CFC.sqrt_sq B hB.posSemidef.nonneg
  let L := matrixSquareEquiv K (matrixRoot_square_pos D hD)
  change (L.symm P).PosSemidef ∧ L.symm P*B+B*L.symm P=P
  have hL : L (L.symm P)=P := L.apply_symm_apply P
  have hKL : K*L.symm P+L.symm P*K=P := by
    rw [←matrixSquareEquiv_apply K (matrixRoot_square_pos D hD)]
    exact hL
  have hBA : B*L.symm P+L.symm P*B=P := by simpa only [hK] using hKL
  have hBtr : Bᵀ=B := by rw [transpose_star_real]; exact hB.isHermitian.eq
  have hPtr : Pᵀ=P := by rw [transpose_star_real]; exact hP.isHermitian.eq
  have hT := congrArg Matrix.transpose hBA
  simp only [Matrix.transpose_add,Matrix.transpose_mul,hBtr,hPtr] at hT
  have hA : (L.symm P)ᵀ=L.symm P := by
    apply matrixSquareSylvester_injective B hB
    rw [matrixSquareSylvester_apply,matrixSquareSylvester_apply,hBA,add_comm (B*(L.symm P)ᵀ)]
    exact hT
  have hAB : L.symm P*B+B*L.symm P=P := by rw [add_comm,hBA]
  exact ⟨actual_sylvester_solution_positive_semidefinite _ _ _ hA hB hP hAB,hAB⟩

private theorem realDressedHermitianComplex (A : M) (hA : Aᴴ=A) :
    star (A.map Complex.ofRealHom)=A.map Complex.ofRealHom := by
  ext i j
  have h := congrArg (fun X : M => X i j) hA
  simp only [Matrix.conjTranspose_apply,star_trivial] at h
  change star (Complex.ofReal (A j i))=Complex.ofReal (A i j)
  simpa only [Complex.star_def,Complex.conj_ofReal] using congrArg Complex.ofReal h

variable (S : SpectralPort ι)

def actualDressedIsospectralActuator (x a b : ℝ) : Matrix (ι×Copy) (ι×Copy) ℝ :=
  let B := actualDressedOctetMagnitude S x a b
  let V := actualDressedOctetPort S x a b
  dressedPositiveSylvester B (V*Vᵀ) (actual_dressed_octet_positive_controls S x a b).1

def actualDressedIsospectralMass (x a b ε : ℝ) : Matrix (ι×Copy) (ι×Copy) ℂ :=
  let Q := (actualDressedOctetSign S x a b).map Complex.ofRealHom
  let B := (actualDressedOctetMagnitude S x a b).map Complex.ofRealHom
  let A := (actualDressedIsospectralActuator S x a b).map Complex.ofRealHom
  Q*signedVertexMass (Complex.I • A) B ε

theorem actual_dressed_isospectral_same_insertion_and_squared_spectrum (x a b ε : ℝ) :
    let B := (actualDressedOctetMagnitude S x a b).map Complex.ofRealHom
    let V := (actualDressedOctetPort S x a b).map Complex.ofRealHom
    let P := bodyDressedProjection V
    let A₀ := actualDressedIsospectralActuator S x a b
    let X := Complex.I • A₀.map Complex.ofRealHom
    let U := exp (ε • X)
    let W := actualDressedIsospectralMass S x a b ε
    A₀.PosSemidef ∧
      HasDerivAt (signedVertexMass X B) (Complex.I • P) 0 ∧
      Wᴴ*W=Uᴴ*(B*B)*U := by
  intro B V P A₀ X U W
  let Br := actualDressedOctetMagnitude S x a b
  let Vr := actualDressedOctetPort S x a b
  let A := A₀.map Complex.ofRealHom
  let Q := (actualDressedOctetSign S x a b).map Complex.ofRealHom
  have hBpos : Br.PosDef := (actual_dressed_octet_positive_controls S x a b).1
  have hPpos : (Vr*Vrᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_apply] using (Matrix.posSemidef_self_mul_conjTranspose Vr)
  obtain ⟨hAp,hAr⟩ := dressed_positive_sylvester_control Br (Vr*Vrᵀ) hBpos hPpos
  change A₀.PosSemidef at hAp
  change A₀*Br+Br*A₀=Vr*Vrᵀ at hAr
  have hB : star B=B := realDressedHermitianComplex _ hBpos.isHermitian.eq
  have hA : star A=A := realDressedHermitianComplex _ hAp.isHermitian.eq
  have hP : A*B+B*A=P := by
    have hv : Vᴴ=Vrᵀ.map Complex.ofRealHom := by
      ext i j
      simp [V,Vr,Matrix.conjTranspose_apply,Matrix.transpose_apply,Matrix.map_apply,
        Complex.star_def,Complex.conj_ofReal]
    unfold P bodyDressedProjection
    rw [hv]
    simpa only [A,B,V,Br,Vr,Matrix.map_mul,Matrix.map_add _ (map_add Complex.ofRealHom)] using
      congrArg (fun Z : Matrix (ι×Copy) (ι×Copy) ℝ => Z.map Complex.ofRealHom) hAr
  have hQ : Qᴴ*Q=1 := by
    have he : Qᴴ=((actualDressedOctetSign S x a b)ᵀ).map Complex.ofRealHom := by
      ext i j
      simp [Q,Matrix.conjTranspose_apply,Matrix.transpose_apply,Matrix.map_apply,
        Complex.star_def,Complex.conj_ofReal]
    rw [he,actual_octet_dressed_sign_transpose]
    simpa [Q] using congrArg (fun Z : Matrix (ι×Copy) (ι×Copy) ℝ => Z.map Complex.ofRealHom)
      (actual_octet_dressed_sign_square S x a b)
  have hX : star X=-X := by
    change star (Complex.I • A)=-(Complex.I • A)
    simp only [X,star_smul,hA,Complex.star_def,Complex.conj_I,neg_smul]
  refine ⟨hAp,(two_gap_matrix_vertex_derivatives A B P hA hB hP).1,?_⟩
  change (Q*signedVertexMass X B ε)ᴴ*(Q*signedVertexMass X B ε)=_
  rw [Matrix.conjTranspose_mul,show
    (signedVertexMass X B ε)ᴴ*Qᴴ*(Q*signedVertexMass X B ε)=
      (signedVertexMass X B ε)ᴴ*(Qᴴ*Q)*signedVertexMass X B ε by simp only [Matrix.mul_assoc],
    hQ,Matrix.mul_one]
  exact signed_vertex_squared_mass_unitary_conjugation X B hX hB ε

#print axioms actual_sylvester_solution_positive_semidefinite
#print axioms dressed_positive_sylvester_control
#print axioms actual_dressed_isospectral_same_insertion_and_squared_spectrum
end SAQG.Full.Dynamics
