import Dynamics.DressedSpectralKinetic
import Dynamics.DressedMountedWeights

/-! §18.05 exact nonzero signed-loading spectrum of the original
dressed scalar block. The source waves are the two actual mounting
signs. No pole simplicity is required. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1850000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "N" => SignedBlockIndex ι

private theorem quarterturn_incident_anticommutes_grading :
    signedCopyQuarterTurn*dressedScalarGrading=-(dressedScalarGrading*signedCopyQuarterTurn) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [signedCopyQuarterTurn,dressedScalarGrading,Matrix.diagonal_mul,Matrix.mul_diagonal]

theorem actual_dressed_scalar_port_quarterturn (S : SpectralPort ι) (r : ℝ) :
    signedBodyQuarterTurn ι*actualDressedScalarPort S r=
      actualDressedScalarPort S r*signedCopyQuarterTurn := by
  let J := signedBodyQuarterTurn ι
  let K := signedCopyQuarterTurn
  let R := dressedBodyGramRoot S r
  let Q := dressedBodySign S r
  let E := dressedScalarIncident S
  let W := sameSignInput Q E dressedScalarGrading
  have hJJ : J*Jᵀ=1 := mul_eq_one_comm.mp signedBodyQuarterTurn_orthogonal
  have hr₀ : Jᵀ*R*J=R := signedPairConjugate_actual_Gram_root S r
  have hJR : J*R=R*J := by
    have h := congrArg (fun A : Matrix N N ℝ => J*A) hr₀
    have h' : R*J=J*R := by
      simpa only [←Matrix.mul_assoc J,hJJ,Matrix.one_mul] using h
    exact h'.symm
  have hq₀ : Jᵀ*Q*J=-Q := signedPairConjugate_sign S r
  have hJQ : J*Q=-(Q*J) := by
    have h := congrArg (fun A : Matrix N N ℝ => J*A) hq₀
    have h' : Q*J=-(J*Q) := by
      simpa only [←Matrix.mul_assoc J,hJJ,Matrix.one_mul,Matrix.mul_neg] using h
    rw [h',neg_neg]
  have hJE : J*E=E*K := dressed_copy_quarterturn_mounted S
  have hJK : K*dressedScalarGrading=-(dressedScalarGrading*K) :=
    quarterturn_incident_anticommutes_grading
  have hqw : J*(Q*E*dressedScalarGrading)=Q*E*dressedScalarGrading*K := by
    calc
      _ = (J*Q)*E*dressedScalarGrading := by simp only [Matrix.mul_assoc]
      _ = -(Q*(J*E)*dressedScalarGrading) := by rw [hJQ]; simp [Matrix.mul_assoc]
      _ = _ := by
        rw [hJE,show Q*(E*K)*dressedScalarGrading=Q*E*(K*dressedScalarGrading) by
          simp only [Matrix.mul_assoc],hJK]
        simp only [Matrix.mul_neg,Matrix.neg_mul,neg_neg,Matrix.mul_assoc]
  have hW : J*W=W*K := by
    unfold W sameSignInput
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,hJE,hqw]
  change J*(R*W)=(R*W)*K
  rw [←Matrix.mul_assoc,hJR,Matrix.mul_assoc,hW]
  simp only [Matrix.mul_assoc]

theorem actual_dressed_spectral_diagonals_equal (S : SpectralPort ι) (r : ℝ) (f : ℝ→ℝ)
    (hf : signedPairConjugate (dressedSignedSpec S r f)=dressedSignedSpec S r f) :
    let V := actualDressedScalarPort S r
    let A := dressedSignedSpec S r f
    (Vᵀ*A*V) 0 0=(Vᵀ*A*V) 1 1 := by
  intro V A
  let M := Vᵀ*A*V
  let J := signedBodyQuarterTurn ι
  let K := signedCopyQuarterTurn
  have hV : J*V=V*K := actual_dressed_scalar_port_quarterturn S r
  have hK : Kᵀ*M*K=M := by
    calc
      _ = (V*K)ᵀ*A*(V*K) := by unfold M; simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = (J*V)ᵀ*A*(J*V) := by rw [hV]
      _ = Vᵀ*(Jᵀ*A*J)*V := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = M := by rw [show Jᵀ*A*J=A from hf]
  have h := congrArg (fun W : Matrix (Fin 2) (Fin 2) ℝ => W 0 0) hK
  have h00 : (Kᵀ*M*K) 0 0=M 1 1 := by
    simp [K,signedCopyQuarterTurn,Matrix.mul_apply,Fin.sum_univ_two]
  change M 0 0=M 1 1
  exact (h00.symm.trans h).symm

theorem actual_dressed_unsplit_cross_implies_scalar (S : SpectralPort ι) (r : ℝ)
    (hr : r≠0) (f : ℝ→ℝ) (q : ℝ)
    (hC : signedPairConjugate (dressedSignedSpec S r f)=dressedSignedSpec S r f)
    (hCross :
      ((dressedScalarIncident S)ᵀ*dressedSignedSpec S r (fun t => t*f t)*dressedScalarIncident S) 0 1=r*q) :
    let V := actualDressedScalarPort S r
    Vᵀ*dressedSignedSpec S r f*V=q • (1:Matrix (Fin 2) (Fin 2) ℝ) := by
  intro V
  let M := Vᵀ*dressedSignedSpec S r f*V
  have hB := actual_loaded_signed_cross_sums_both_dressed_reads S r f
  dsimp only at hB
  rw [hCross] at hB
  have hdiag : M 0 0=M 1 1 := actual_dressed_spectral_diagonals_equal S r f hC
  have h' : 2*(r*q)=r*(M 0 0+M 0 0) := by
    change 2*(r*q)=r*(M 0 0+M 1 1) at hB
    rwa [←hdiag] at hB
  have h'' : 2*(r*q)=2*(r*M 0 0) := h'.trans (by ring)
  have h0 : M 0 0=q := (mul_left_cancel₀ hr
    (mul_left_cancel₀ (by norm_num : (2:ℝ)≠0) h'')).symm
  have h1 : M 1 1=q := hdiag.symm.trans h0
  ext a b
  fin_cases a <;> fin_cases b
  · simpa [Matrix.one_apply] using h0
  · simpa [Matrix.one_apply] using
      actual_dressed_signed_port_offdiag_zero S r f 0 1 (by decide)
  · simpa [Matrix.one_apply] using
      actual_dressed_signed_port_offdiag_zero S r f 1 0 (by decide)
  · simpa [Matrix.one_apply] using h1

theorem actual_undamped_cross_signed_mounting (S : SpectralPort ι) (r : ℝ) :
    let E := dressedScalarIncident S
    (Eᵀ*realSignedScalarBody S r*E) 0 1=r := by
  intro E
  let v : N→ℝ := fun q => E q 1
  have hW : signedFirstRight S v=1 := by
    simp [signedFirstRight,v,E,dressedScalarIncident,←pow_two,S.unit]
  have hCol (i : ι) : (realSignedScalarBody S r*E) (i,0) 1=r*S.column i := by
    change (realSignedScalarBody S r *ᵥ v) (i,0)=_
    rw [actual_signed_body_mulVec_left,hW]
    simp [v,E,dressedScalarIncident]
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,Matrix.transpose_apply]
  have hsum (i : ι) :
      E (i,0) 0 * (realSignedScalarBody S r*E) (i,0) 1+
        E (i,1) 0 * (realSignedScalarBody S r*E) (i,1) 1=r*(S.column i)^2 := by
    rw [hCol]
    simp [E,dressedScalarIncident]
    ring
  simp_rw [hsum,←Finset.mul_sum,S.unit,mul_one]

theorem actual_dressed_scalar_port_normalized (S : SpectralPort ι) (r : ℝ) (hr : r≠0) :
    (actualDressedScalarPort S r)ᵀ*actualDressedScalarPort S r=1 := by
  have hc : signedPairConjugate (dressedSignedSpec S r (fun _ => 1))=
      dressedSignedSpec S r (fun _ => 1) := by
    rw [dressedSignedSpec_one,signedPairConjugate_one]
  have h := actual_dressed_unsplit_cross_implies_scalar S r hr (fun _ => 1) 1 hc
  have he :
      dressedSignedSpec S r (fun t => t*(fun _ : ℝ => (1:ℝ)) t)=realSignedScalarBody S r := by
    simp only [mul_one]
    exact dressedSignedSpec_id S r
  have h' := h (by rw [he,mul_one]; exact actual_undamped_cross_signed_mounting S r)
  simpa only [dressedSignedSpec_one,Matrix.mul_one,one_smul] using h'

theorem actual_dressed_even_resolvent (S : SpectralPort ι) (r k : ℝ) :
    dressedSignedSpec S r (fun t => (t^2+k^2)⁻¹) =
      (realSignedScalarBody S r^2+k^2 • (1:Matrix N N ℝ))⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [pow_two,←dressedSignedSpec_id S r,dressedSignedSpec_mul,
    ←dressedSignedSpec_const S r (k^2),dressedSignedSpec_add,dressedSignedSpec_mul]
  have h (i : N) : (dressedSignedEigen S r i)^2+k^2≠0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (actual_real_signed_body_eigen_ne S r i))
      (sq_nonneg k)).ne'
  unfold dressedSignedSpec
  have he : (fun i : N =>
      (id (dressedSignedEigen S r i)*id (dressedSignedEigen S r i)+k^2)*
        ((dressedSignedEigen S r i)^2+k^2)⁻¹)=(fun _ => (1:ℝ)) := by
    funext i
    simpa only [id,pow_two] using mul_inv_cancel₀ (h i)
  rw [he,Matrix.diagonal_one,Matrix.mul_one,dressedSignedEigenframe_right]

theorem actual_dressed_scalar_port_compressed_resolvent (S : SpectralPort ι) (r k : ℝ) (hr : r≠0) :
    let V := actualDressedScalarPort S r
    Vᵀ*(realSignedScalarBody S r^2+k^2 • (1:Matrix N N ℝ))⁻¹*V =
      (S.T (k^2)/(1+r^2*S.T (k^2))) • (1:Matrix (Fin 2) (Fin 2) ℝ) := by
  intro V
  let D := realSignedScalarBody S r
  let Q := D^2+k^2 • (1:Matrix N N ℝ)
  let f := fun t : ℝ => (t^2+k^2)⁻¹
  have hc0 : signedPairConjugate Q=Q := by
    simp only [Q,D,pow_two,signedPairConjugate_add,signedPairConjugate_mul,signedPairConjugate_smul,
      signedPairConjugate_one,signedPairConjugate_body,neg_mul_neg]
  have hP : Q.PosDef := by
    have hs : Q=dressedSignedSpec S r (fun t => t^2+k^2) := by
      unfold Q D
      rw [pow_two,←dressedSignedSpec_id S r,dressedSignedSpec_mul,
        ←dressedSignedSpec_const S r (k^2),dressedSignedSpec_add] <;> simp only [pow_two,id]
    rw [hs]
    exact dressedSignedSpec_positive_of_all S r _
      (fun j => add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (actual_real_signed_body_eigen_ne S r j)) (sq_nonneg k))
  have hA : dressedSignedSpec S r f=Q⁻¹ := actual_dressed_even_resolvent S r k
  have hc : signedPairConjugate (dressedSignedSpec S r f)=dressedSignedSpec S r f := by
    rw [hA,signedPairConjugate_inv _ hP.isUnit,hc0]
  have hCross :
      ((dressedScalarIncident S)ᵀ*dressedSignedSpec S r (fun t => t*f t)*dressedScalarIncident S) 0 1=
        r*(S.T (k^2)/(1+r^2*S.T (k^2))) := by
    rw [dressed_signed_spec_paired_read]
    calc
      _ = ∑ j, dressedIncidentInEigenframe S r j 0*dressedIncidentInEigenframe S r j 1*
        dressedSignedEigen S r j/(dressedSignedEigen S r j^2+k^2) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [f,div_eq_mul_inv,dressedIncidentInEigenframe]
          ring
      _ = r*S.T (k^2)/(1+r^2*S.T (k^2)) := actual_dressed_signed_spectrum_cross S k r
      _ = _ := by rw [mul_div_assoc]
  rw [←actual_dressed_even_resolvent S r k]
  exact actual_dressed_unsplit_cross_implies_scalar S r hr f _ hc hCross

#print axioms actual_dressed_scalar_port_quarterturn
#print axioms actual_undamped_cross_signed_mounting
#print axioms actual_dressed_scalar_port_normalized
#print axioms actual_dressed_scalar_port_compressed_resolvent
end SAQG.Full.Dynamics
