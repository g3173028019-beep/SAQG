import Dynamics.DressedOctetTransport
import Dynamics.DressedSpectralKinetic

/-! On the original load axes the receiving body is the positive square root
of the literal tensor-mass square. The lifted sign, ordered work Gram,
positive root and port satisfy the actual original-coordinate equations. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 1600000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "N" => SignedBlockIndex ι
local notation "M" => (ι×Copy)

theorem dressedBodyLift_mul (x a b : ℝ) (A B : Matrix N N ℝ) :
    dressedBodyLift x a b (A*B)=dressedBodyLift x a b A*dressedBodyLift x a b B := by
  unfold dressedBodyLift
  rw [dressedFourfold_mul,undoDressedCoordinates_mul _ (dressedAmbientSplit ι)]
  exact dressed_ambient_gauge_orthogonal x a b

theorem dressedBodyLift_transpose (x a b : ℝ) (A : Matrix N N ℝ) :
    (dressedBodyLift x a b A)ᵀ=dressedBodyLift x a b Aᵀ := by
  unfold dressedBodyLift
  rw [undoDressedCoordinates_transpose,dressedFourfold_transpose]

theorem dressedBodyLift_add (x a b : ℝ) (A B : Matrix N N ℝ) :
    dressedBodyLift x a b (A+B)=dressedBodyLift x a b A+dressedBodyLift x a b B := by
  unfold dressedBodyLift
  rw [dressedFourfold_add,undoDressedCoordinates_add]

theorem dressedBodyLift_smul (x a b t : ℝ) (A : Matrix N N ℝ) :
    dressedBodyLift x a b (t • A)=t • dressedBodyLift x a b A := by
  unfold dressedBodyLift
  rw [dressedFourfold_smul,undoDressedCoordinates_smul]

theorem dressedBodyLift_one (x a b : ℝ) :
    dressedBodyLift x a b (1:Matrix N N ℝ)=1 := by
  unfold dressedBodyLift
  rw [dressedFourfold_one,undoDressedCoordinates_one]
  exact dressed_ambient_gauge_orthogonal x a b

theorem dressedCopyLift_one (x a b : ℝ) : dressedCopyLift x a b 1=1 := by
  unfold dressedCopyLift
  rw [dressedFourfold_one,undoDressedCoordinates_one]
  exact dressed_copy_gauge_orthogonal x a b

theorem dressedCopyLift_smul (x a b t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    dressedCopyLift x a b (t • A)=t • dressedCopyLift x a b A := by
  unfold dressedCopyLift
  rw [dressedFourfold_smul,undoDressedCoordinates_smul]

theorem dressedColumnLift_add (x a b : ℝ) (A B : Matrix N (Fin 2) ℝ) :
    dressedColumnLift x a b (A+B)=dressedColumnLift x a b A+dressedColumnLift x a b B := by
  unfold dressedColumnLift
  rw [dressedFourfold_add,undoDressedCoordinates_add]

theorem dressedColumnLift_smul (x a b t : ℝ) (A : Matrix N (Fin 2) ℝ) :
    dressedColumnLift x a b (t • A)=t • dressedColumnLift x a b A := by
  unfold dressedColumnLift
  rw [dressedFourfold_smul,undoDressedCoordinates_smul]

theorem dressedBodyLift_mul_column (x a b : ℝ) (A : Matrix N N ℝ) (E : Matrix N (Fin 2) ℝ) :
    dressedColumnLift x a b (A*E)=dressedBodyLift x a b A*dressedColumnLift x a b E := by
  unfold dressedColumnLift dressedBodyLift
  rw [dressedFourfold_mul,undoDressedCoordinates_mul _ (dressedAmbientSplit ι)]
  exact dressed_ambient_gauge_orthogonal x a b

theorem dressedColumnLift_mul_copy (x a b : ℝ) (E : Matrix N (Fin 2) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    dressedColumnLift x a b (E*A)=dressedColumnLift x a b E*dressedCopyLift x a b A := by
  unfold dressedColumnLift dressedCopyLift
  rw [dressedFourfold_mul,undoDressedCoordinates_mul _ dressedCopySplit]
  exact dressed_copy_gauge_orthogonal x a b

theorem dressedColumnLift_dot (x a b : ℝ) (E F : Matrix N (Fin 2) ℝ) :
    (dressedColumnLift x a b E)ᵀ*dressedColumnLift x a b F=dressedCopyLift x a b (Eᵀ*F) := by
  unfold dressedColumnLift dressedCopyLift
  rw [undoDressedCoordinates_transpose,dressedFourfold_transpose,dressedFourfold_mul,
    undoDressedCoordinates_mul _ (dressedAmbientSplit ι)]
  exact dressed_ambient_gauge_orthogonal x a b

theorem dressedBodyLift_inv (x a b : ℝ) (A : Matrix N N ℝ) (hA : IsUnit A) :
    dressedBodyLift x a b A⁻¹=(dressedBodyLift x a b A)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [←dressedBodyLift_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    dressedBodyLift_one]

private theorem dressedBodyLift_sum {j : Type*} (s : Finset j) (x a b : ℝ)
    (A : j→Matrix N N ℝ) :
    dressedBodyLift x a b (∑ i∈s,A i)=∑ i∈s,dressedBodyLift x a b (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_smul] using dressedBodyLift_smul x a b 0 (1:Matrix N N ℝ)
  | @insert j s h ih => simp only [Finset.sum_insert h,dressedBodyLift_add,ih]

theorem dressedBodyLift_positive (x a b : ℝ) (A : Matrix N N ℝ)
    (hA : A.PosDef) : (dressedBodyLift x a b A).PosDef := by
  let e := dressedAmbientSplit ι
  let W := dressedAmbientGauge (ι:=ι) x a b
  have hW : Wᵀ*W=1 := dressed_ambient_gauge_orthogonal x a b
  have inj : Function.Injective Wᵀ.mulVec := by
    intro v w hvw
    have hx := congrArg (fun z => W *ᵥ z) hvw
    simpa only [Matrix.mulVec_mulVec,mul_eq_one_comm.mp hW,Matrix.one_mulVec] using hx
  have h4 : (dressedFourfold A).PosDef :=
    hA.kronecker (show (1:Matrix Half Half ℝ).PosDef from Matrix.PosDef.one)
  have hsub := h4.submatrix e.injective
  have hw : (Wᵀ)ᴴ=W := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  change (W*(dressedFourfold A).submatrix e e*Wᵀ).PosDef
  simpa only [hw] using hsub.conjTranspose_mul_mul_same inj

def actualDressedOctetMagnitude (S : SpectralPort ι) (x a b : ℝ) : Matrix M M ℝ :=
  dressedBodyLift x a b (dressedBodyMagnitude S (dressedRadialLoad x a b))

def actualDressedOctetSign (S : SpectralPort ι) (x a b : ℝ) : Matrix M M ℝ :=
  dressedBodyLift x a b (dressedBodySign S (dressedRadialLoad x a b))

def actualDressedOctetGramRoot (S : SpectralPort ι) (x a b : ℝ) : Matrix M M ℝ :=
  dressedBodyLift x a b (dressedBodyGramRoot S (dressedRadialLoad x a b))

def actualDressedOctetGram (S : SpectralPort ι) (B : Matrix M M ℝ) : Matrix M M ℝ :=
  (2:ℝ) • (B*(∑ i, S.p i • (B+S.mass i • (1:Matrix M M ℝ))⁻¹))

def actualDressedOctetPort (S : SpectralPort ι) (x a b : ℝ) : Matrix M Copy ℝ :=
  actualDressedOctetGramRoot S x a b *
    sameSignInput (actualDressedOctetSign S x a b) (contactEmbed S.column) G0

theorem actual_dressed_octet_positive_controls (S : SpectralPort ι) (x a b : ℝ) :
    let D := tensorMass (diagonal S.mass) S.column x a b
    let B := actualDressedOctetMagnitude S x a b
    let Q := actualDressedOctetSign S x a b
    let R := actualDressedOctetGramRoot S x a b
    B.PosDef ∧ B*B=D*D ∧ Q*B=D ∧ R.PosDef ∧ R*R=actualDressedOctetGram S B := by
  intro D B Q R
  let t := dressedRadialLoad x a b
  have hB : B.PosDef :=
    dressedBodyLift_positive x a b _ (actual_dressed_magnitude_positive S t)
  have hR : R.PosDef :=
    dressedBodyLift_positive x a b _ (actual_dressed_gram_root_positive S t)
  refine ⟨hB,?_,?_,hR,?_⟩
  · unfold B actualDressedOctetMagnitude
    rw [←dressedBodyLift_mul,actual_dressed_magnitude_square,dressedBodyLift_mul,
      dressedBodyLift_actual]
  · unfold Q B actualDressedOctetSign actualDressedOctetMagnitude
    rw [←dressedBodyLift_mul,actual_dressed_sign_magnitude,dressedBodyLift_actual]
  · unfold R actualDressedOctetGramRoot
    rw [←dressedBodyLift_mul,actual_dressed_kinetic_root_square,dressed_body_gram_actual_impedance,
      dressedBodyLift_smul,dressedBodyLift_mul]
    unfold actualPositiveBodyReturn actualDressedOctetGram
    rw [dressedBodyLift_sum]
    apply congrArg ((2:ℝ) • ·)
    apply congrArg (B * ·)
    apply Finset.sum_congr rfl
    intro i _
    have hT : (dressedBodyMagnitude S t+S.mass i • (1:Matrix N N ℝ)).PosDef :=
      (actual_dressed_magnitude_positive S t).add_posSemidef (Matrix.PosSemidef.one.smul (S.positive i).le)
    rw [dressedBodyLift_smul,dressedBodyLift_inv _ _ _ _ hT.isUnit,dressedBodyLift_add,
      dressedBodyLift_smul,dressedBodyLift_one]
    rfl

theorem actual_dressed_octet_port_is_original_lift (S : SpectralPort ι) (x a b : ℝ) :
    dressedColumnLift x a b (actualDressedScalarPort S (dressedRadialLoad x a b))=
      actualDressedOctetPort S x a b := by
  unfold actualDressedOctetPort actualDressedScalarPort sameSignInput
  rw [dressedBodyLift_mul_column,dressedColumnLift_smul,dressedColumnLift_add,
    dressedColumnLift_mul_copy,dressedBodyLift_mul_column,dressedColumnLift_actual,
    dressedCopyLift_actual]
  rfl

theorem actual_dressed_octet_magnitude_is_positive_root (S : SpectralPort ι) (x a b : ℝ) :
    let D := tensorMass (diagonal S.mass) S.column x a b
    actualDressedOctetMagnitude S x a b=CFC.sqrt (D^2) := by
  intro D
  obtain ⟨hp,hs,_,_,_⟩ := actual_dressed_octet_positive_controls S x a b
  rw [pow_two,←show (actualDressedOctetMagnitude S x a b)^2=D*D by simpa only [pow_two] using hs]
  exact (CFC.sqrt_sq _ hp.posSemidef.nonneg).symm

#print axioms actual_dressed_octet_positive_controls
#print axioms actual_dressed_octet_port_is_original_lift
#print axioms actual_dressed_octet_magnitude_is_positive_root
end SAQG.Full.Dynamics
