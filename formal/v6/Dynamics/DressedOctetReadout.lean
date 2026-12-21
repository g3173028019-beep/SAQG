import Dynamics.DressedOctetOperator
import Dynamics.DressedZeroLoadReadout
import Dynamics.DressedChiralBody

/-! Original full copy-space readout. Both the unloaded and loaded
results use the same fixed physical port for all resolvent arguments. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 1650000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "N" => SignedBlockIndex ι
local notation "M" => (ι×Copy)

theorem actual_octet_dressed_port_normalized (S : SpectralPort ι) (x a b : ℝ) :
    (actualDressedOctetPort S x a b)ᵀ*actualDressedOctetPort S x a b=1 := by
  rw [←actual_dressed_octet_port_is_original_lift,dressedColumnLift_dot,
    actual_dressed_scalar_port_normalized_all,dressedCopyLift_one]

theorem actual_octet_dressed_port_intertwines (S : SpectralPort ι) (x a b : ℝ) :
    actualDressedOctetSign S x a b*actualDressedOctetPort S x a b=
      actualDressedOctetPort S x a b*(G0:Matrix Copy Copy ℝ) := by
  rw [←actual_dressed_octet_port_is_original_lift,
    ←dressedCopyLift_actual x a b,actualDressedOctetSign,←dressedBodyLift_mul_column,
    ←dressedColumnLift_mul_copy,actual_dressed_scalar_port_intertwines]

theorem actual_octet_dressed_sign_transpose (S : SpectralPort ι) (x a b : ℝ) :
    (actualDressedOctetSign S x a b)ᵀ=actualDressedOctetSign S x a b := by
  rw [actualDressedOctetSign,dressedBodyLift_transpose,dressedBodySign,
    dressedSignedSpec_transpose]

theorem actual_octet_dressed_sign_square (S : SpectralPort ι) (x a b : ℝ) :
    actualDressedOctetSign S x a b*actualDressedOctetSign S x a b=1 := by
  rw [actualDressedOctetSign,←dressedBodyLift_mul,actual_dressed_sign_square,dressedBodyLift_one]

theorem actual_octet_dressed_port_resolvent (S : SpectralPort ι) (x a b lam : ℝ)
    (hlam : 0≤lam) :
    let D := tensorMass (diagonal S.mass) S.column x a b
    let V := actualDressedOctetPort S x a b
    Vᵀ*(D^2+lam • (1:Matrix M M ℝ))⁻¹*V=
      (S.T lam/(1+signedNormSq x a b*S.T lam)) • (1:Matrix Copy Copy ℝ) := by
  intro D V
  let t := dressedRadialLoad x a b
  let D0 := realSignedScalarBody S t
  let V0 := actualDressedScalarPort S t
  let A := D0^2+lam • (1:Matrix N N ℝ)
  have he : A=dressedSignedSpec S t (fun u => u^2+lam) := by
    unfold A D0
    rw [pow_two,←dressedSignedSpec_id S t,dressedSignedSpec_mul,
      ←dressedSignedSpec_const S t lam,dressedSignedSpec_add] <;> simp only [pow_two,id]
  have hA : A.PosDef := by
    rw [he]
    exact dressedSignedSpec_positive_of_all S t _ (fun i => add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero (actual_real_signed_body_eigen_ne S t i)) hlam)
  have hL : dressedBodyLift x a b A=D^2+lam • (1:Matrix M M ℝ) := by
    unfold A D0
    rw [pow_two,pow_two,dressedBodyLift_add,dressedBodyLift_mul,dressedBodyLift_smul,
      dressedBodyLift_actual,dressedBodyLift_one]
  have hV : dressedColumnLift x a b V0=V := actual_dressed_octet_port_is_original_lift S x a b
  have hs := actual_dressed_scalar_port_resolvent_all S t (Real.sqrt lam)
  dsimp only at hs
  rw [Real.sq_sqrt hlam] at hs
  change V0ᵀ*A⁻¹*V0=_ at hs
  rw [Matrix.mul_assoc,←hV,←hL,←dressedBodyLift_inv _ _ _ _ hA.isUnit,
    ←dressedBodyLift_mul_column,dressedColumnLift_dot,←Matrix.mul_assoc,hs,
    dressedRadialLoad_sq,dressedCopyLift_smul,dressedCopyLift_one]

theorem actual_octet_physical_body_projector (S : SpectralPort ι) (x a b : ℝ) :
    let V := actualDressedOctetPort S x a b
    let P := V*Vᵀ
    let Q := actualDressedOctetSign S x a b
    Pᵀ=P ∧ P*P=P ∧ Q*P=P*Q := by
  intro V P Q
  have hV : Vᵀ*V=1 := actual_octet_dressed_port_normalized S x a b
  have hQV : Q*V=V*(G0:Matrix Copy Copy ℝ) := actual_octet_dressed_port_intertwines S x a b
  have hQ : Qᵀ=Q := actual_octet_dressed_sign_transpose S x a b
  have hJ : (G0:Matrix Copy Copy ℝ)ᵀ=G0 := Matrix.diagonal_transpose _
  have hVQ : Vᵀ*Q=G0*Vᵀ := by
    simpa only [Matrix.transpose_mul,hQ,hJ] using congrArg Matrix.transpose hQV
  refine ⟨by simp only [P,Matrix.transpose_mul,Matrix.transpose_transpose],?_,?_⟩
  · calc
      P*P = V*(Vᵀ*V)*Vᵀ := by simp only [P,Matrix.mul_assoc]
      _ = P := by rw [hV,Matrix.mul_one] <;> rfl
  · calc
      Q*P = (Q*V)*Vᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = V*(G0*Vᵀ) := by rw [hQV,Matrix.mul_assoc]
      _ = P*Q := by rw [←hVQ,←Matrix.mul_assoc] <;> rfl

private theorem complexify_dressed_transpose {m n : Type*} (A : Matrix m n ℝ) :
    (A.map Complex.ofRealHom)ᴴ=Aᵀ.map Complex.ofRealHom := by
  ext i j
  simp [Matrix.conjTranspose_apply,Matrix.transpose_apply,Matrix.map_apply,
    Complex.star_def,Complex.conj_ofReal]

theorem actual_dressed_octet_chiral_restoring (S : SpectralPort ι) (x a b ε : ℝ) :
    let D := (tensorMass (diagonal S.mass) S.column x a b).map Complex.ofRealHom
    let B := (actualDressedOctetMagnitude S x a b).map Complex.ofRealHom
    let V := (actualDressedOctetPort S x a b).map Complex.ofRealHom
    let J := (G0:Matrix Copy Copy ℝ).map Complex.ofRealHom
    let P := bodyDressedProjection V
    let L := bodyDressedChiralTransfer D V J ε
    Lᴴ*L=B^2+(Complex.I*Complex.ofReal ε) • (B*P-P*B)+Complex.ofReal (ε^2) • P := by
  intro D B V J P L
  let Q := (actualDressedOctetSign S x a b).map Complex.ofRealHom
  obtain ⟨hBP,_,hQB,_,_⟩ := actual_dressed_octet_positive_controls S x a b
  have hD : D=Q*B := by
    simpa only [Matrix.map_mul,D,Q,B] using
      congrArg (fun A : Matrix M M ℝ => A.map Complex.ofRealHom) hQB.symm
  have hB : Bᴴ=B := by
    have hB0 : (actualDressedOctetMagnitude S x a b)ᵀ=actualDressedOctetMagnitude S x a b := by
      rw [transpose_star_real]
      exact hBP.isHermitian.eq
    simp only [B,complexify_dressed_transpose,hB0]
  have hQ : Qᴴ*Q=1 := by
    simpa [Q,complexify_dressed_transpose,actual_octet_dressed_sign_transpose] using
      congrArg (fun A : Matrix M M ℝ => A.map Complex.ofRealHom)
        (actual_octet_dressed_sign_square S x a b)
  have hV : Vᴴ*V=1 := by
    simpa [V,complexify_dressed_transpose] using
      congrArg (fun A : Matrix Copy Copy ℝ => A.map Complex.ofRealHom)
        (actual_octet_dressed_port_normalized S x a b)
  have hQV : Q*V=V*J := by
    simpa only [Q,V,J,Matrix.map_mul] using
      congrArg (fun A : Matrix M Copy ℝ => A.map Complex.ofRealHom)
        (actual_octet_dressed_port_intertwines S x a b)
  exact actual_dressed_chiral_scalar_restoring_form D B Q V J ε hD hB hQ hQV hV

#print axioms actual_octet_dressed_port_normalized
#print axioms actual_octet_dressed_port_intertwines
#print axioms actual_octet_dressed_port_resolvent
#print axioms actual_octet_physical_body_projector
#print axioms actual_dressed_octet_chiral_restoring
end SAQG.Full.Dynamics
