import Dynamics.DressedMotionControlJet
import Dynamics.DressedZeroLoadReadout

/-! §18.08 actual first motion of the signed normalized mounted port,
proved in original copy coordinates. Includes the true rectangular
column, not just transport of the isolated-body eigenspaces. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => (ι×Copy)

private def mountRectMul {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    [DecidableEq m] [DecidableEq n] [DecidableEq o] :
    Matrix m n ℝ →L[ℝ] Matrix n o ℝ →L[ℝ] Matrix m o ℝ :=
  (show Matrix m n ℝ →ₗ[ℝ] Matrix n o ℝ →L[ℝ] Matrix m o ℝ from
    { toFun := fun A => (mulLinearMap ℝ A).toContinuousLinearMap
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro C
        change (A+B)*C=A*C+B*C
        exact Matrix.add_mul _ _ _
      map_smul' := by
        intro s A
        apply ContinuousLinearMap.ext
        intro C
        change (s • A)*C=s • (A*C)
        exact Matrix.smul_mul _ _ _ }).toContinuousLinearMap

private theorem mount_deriv_rect_mul {m n o : Type*}
    [Fintype m] [Fintype n] [Fintype o] [DecidableEq m] [DecidableEq n] [DecidableEq o]
    {F : ℝ→Matrix m n ℝ} {G : ℝ→Matrix n o ℝ} {F' : Matrix m n ℝ} {G' : Matrix n o ℝ}
    (hF : HasDerivAt F F' 0) (hG : HasDerivAt G G' 0) :
    HasDerivAt (fun t => F t*G t) (F' * G 0+F 0*G') 0 := by
  let L := mountRectMul (m:=m) (n:=n) (o:=o)
  have h := L.hasDerivAt_of_bilinear (fun _ => hF) (fun _ => hG)
  change HasDerivAt (fun t => F t*G t) (F 0*G'+F'*G 0) 0 at h
  simpa only [add_comm] using h

private theorem actual_mounted_body_zero_native (S : SpectralPort ι) :
    tensorMass (diagonal S.mass) S.column 0 0 0 =
      diagonal S.mass ⊗ₖ (G0:Matrix Copy Copy ℝ) := by
  unfold tensorMass
  have hz : Gr (0:ℝ) 0 0=0 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      fin_cases i <;> fin_cases j <;> simp [Gr,qblock]
  rw [hz,Matrix.kronecker_zero,add_zero]

theorem actual_mounted_magnitude_zero_native (S : SpectralPort ι) :
    actualDressedOctetMagnitude S 0 0 0 =
      diagonal S.mass ⊗ₖ (1:Matrix Copy Copy ℝ) := by
  let H := diagonal S.mass
  let B : Matrix M M ℝ := H ⊗ₖ (1:Matrix Copy Copy ℝ)
  let D := tensorMass H S.column 0 0 0
  have hd : D=H ⊗ₖ (G0:Matrix Copy Copy ℝ) := actual_mounted_body_zero_native S
  have hb : B.PosDef :=
    (Matrix.posDef_diagonal_iff.mpr S.positive).kronecker Matrix.PosDef.one
  have hsq : D^2=B^2 := by
    have hj : (G0:Matrix Copy Copy ℝ)*G0=1 := by simpa only [pow_two] using (G0_sq (K:=ℝ))
    rw [hd,pow_two,pow_two,show B=H ⊗ₖ (1:Matrix Copy Copy ℝ) from rfl]
    simp only [←Matrix.mul_kronecker_mul,hj,Matrix.one_mul]
  change actualDressedOctetMagnitude S 0 0 0=B
  rw [show actualDressedOctetMagnitude S 0 0 0=CFC.sqrt (D^2) from
    actual_dressed_octet_magnitude_is_positive_root S 0 0 0,hsq,
    CFC.sqrt_sq _ hb.posSemidef.nonneg]

theorem actual_mounted_sign_zero_native (S : SpectralPort ι) :
    actualDressedOctetSign S 0 0 0 =
      (1:Matrix ι ι ℝ) ⊗ₖ (G0:Matrix Copy Copy ℝ) := by
  let B := actualDressedOctetMagnitude S 0 0 0
  let D := tensorMass (diagonal S.mass) S.column 0 0 0
  let Q := actualDressedOctetSign S 0 0 0
  let J := (1:Matrix ι ι ℝ) ⊗ₖ (G0:Matrix Copy Copy ℝ)
  have hC := actual_dressed_octet_positive_controls S 0 0 0
  have hb : B.PosDef := hC.1
  have hQ : Q*B=D := hC.2.2.1
  have hj : J*B=D := by
    simp only [B,D,J,actual_mounted_body_zero_native,actual_mounted_magnitude_zero_native,
      ←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have h := congrArg (fun V : Matrix M M ℝ => V*B⁻¹) (hQ.trans hj.symm)
  have hInv := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hb.isUnit)
  simpa only [Matrix.mul_assoc,hInv,Matrix.mul_one] using h

private theorem mount_motion_anticommutes_zero_sign (S : SpectralPort ι) (x a b : ℝ) :
    let K := actualSignedMountMotion S x a b
    let J := (1:Matrix ι ι ℝ) ⊗ₖ (G0:Matrix Copy Copy ℝ)
    J*K=-(K*J) := by
  intro K J
  let G := Gr x a b
  let Z := measuredMountCompliance S
  have hj : (G0:Matrix Copy Copy ℝ)*G0=1 := by simpa only [pow_two] using (G0_sq (K:=ℝ))
  have hp : (G*G0)*G0=G := by rw [Matrix.mul_assoc,hj,Matrix.mul_one]
  have hm : G0*(G*G0)=-G := by
    rw [←Matrix.mul_assoc,show (G0:Matrix Copy Copy ℝ)*G=-(G*G0) from G0_Gr_anticommute x a b,
      Matrix.neg_mul,hp]
  change ((1:Matrix ι ι ℝ) ⊗ₖ G0)*(Z ⊗ₖ (G*G0))=
    -((Z ⊗ₖ (G*G0))*((1:Matrix ι ι ℝ) ⊗ₖ G0))
  rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,hm,hp,
    show -G=(-1:ℝ) • G by simp,Matrix.kronecker_smul,neg_one_smul]

theorem mount_kronecker_mul_contact (Z : Matrix ι ι ℝ) (G : Matrix Copy Copy ℝ) (v : ι→ℝ) :
    (Z ⊗ₖ G)*contactEmbed v=
      (fun (i : M) j => (Z *ᵥ v) i.1*G i.2 j) := by
  ext ⟨i,c⟩ j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply,contactEmbed,Matrix.mulVec_apply,dotProduct,Matrix.row_apply]
  simp_rw [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem mount_zero_sign_keeps_incident (S : SpectralPort ι) :
    let E := contactEmbed S.column
    let J := (1:Matrix ι ι ℝ) ⊗ₖ (G0:Matrix Copy Copy ℝ)
    J*E*G0=E := by
  intro E J
  have h : J*E = E*G0 := by
    rw [show J*E=((1:Matrix ι ι ℝ) ⊗ₖ (G0:Matrix Copy Copy ℝ))*contactEmbed S.column from rfl,
      mount_kronecker_mul_contact]
    ext ⟨i,c⟩ j
    simp only [Matrix.one_mulVec, G0, Matrix.mul_diagonal]
    by_cases h : c=j
    · subst j; simp [E,contactEmbed]
    · simp [Matrix.diagonal_apply, E, contactEmbed,h]
  rw [h,Matrix.mul_assoc,show (G0:Matrix Copy Copy ℝ)*G0=1 by simpa only [pow_two] using (G0_sq (K:=ℝ)),
    Matrix.mul_one]

theorem actual_dressed_octet_port_zero_velocity (S : SpectralPort ι) (x a b : ℝ) :
    let K := actualSignedMountMotion S x a b
    let V := fun t => actualDressedOctetPort S (t*x) (t*a) (t*b)
    HasDerivAt V (K*V 0) 0 := by
  intro K V
  let E := contactEmbed S.column
  let J := (1:Matrix ι ι ℝ) ⊗ₖ (G0:Matrix Copy Copy ℝ)
  let Q := fun t => actualDressedOctetSign S (t*x) (t*a) (t*b)
  let R := fun t => actualDressedOctetGramRoot S (t*x) (t*a) (t*b)
  let P := fun t => sameSignInput (Q t) E (G0:Matrix Copy Copy ℝ)
  have hq₀ : Q 0=J := by simpa only [Q,J,zero_mul] using actual_mounted_sign_zero_native S
  have hJ : J*E*G0=E := mount_zero_sign_keeps_incident S
  have H : P 0=E := by
    simp only [P,sameSignInput,hq₀,hJ,←two_smul ℝ E,smul_smul,one_div,mul_inv_cancel₀]
    norm_num
  have hQK : J*K=-(K*J) := mount_motion_anticommutes_zero_sign S x a b
  obtain ⟨_,hq,hr⟩ := actual_loaded_controls_zero_motion S x a b
  have hE : HasDerivAt (fun _ : ℝ => E) 0 0 := hasDerivAt_const 0 E
  have hG : HasDerivAt (fun _ : ℝ => (G0:Matrix Copy Copy ℝ)) 0 0 := hasDerivAt_const 0 _
  have hQ : HasDerivAt Q (mountCommutator K (Q 0)) 0 := hq
  have hqE : HasDerivAt (fun t=>Q t*E) (mountCommutator K (Q 0)*E) 0 := by
    simpa only [Matrix.mul_zero,add_zero] using mount_deriv_rect_mul hQ hE
  have hqEG : HasDerivAt (fun t=>Q t*E*G0) (mountCommutator K (Q 0)*E*G0) 0 := by
    simpa only [Matrix.mul_zero,add_zero] using mount_deriv_rect_mul hqE hG
  have hJE : K*J*E*(G0:Matrix Copy Copy ℝ)=K*E := by
    calc
      _ = (K*(J*E))*G0 := congrArg (fun W : Matrix M Copy ℝ => W*G0) (Matrix.mul_assoc K J E)
      _ = K*((J*E)*G0) := Matrix.mul_assoc K (J*E) _
      _ = K*E := congrArg (K*·) hJ
  have hcalc : (1/2:ℝ) • (mountCommutator K (Q 0)*E*G0)=K*E := by
    rw [hq₀,mountCommutator,hQK,sub_neg_eq_add,Matrix.add_mul,Matrix.add_mul]
    simp only [hJE,←two_smul ℝ (K*E),smul_smul]
    norm_num
  have hP : HasDerivAt P (K*E) 0 := by
    rw [←hcalc]
    simpa only [P,sameSignInput,zero_add] using
      HasDerivAt.fun_const_smul (1/2:ℝ) (hE.fun_add hqEG)
  have hR : HasDerivAt R (mountCommutator K (R 0)) 0 := hr
  have hj := mount_deriv_rect_mul hR hP
  have hl : mountCommutator K (R 0)*P 0+R 0*(K*E)=K*V 0 := by
    change _=K*(R 0*P 0)
    rw [H,mountCommutator,Matrix.sub_mul]
    simp only [Matrix.mul_assoc,sub_add_cancel]
  rwa [hl] at hj

def actualUnloadedMountVector (S : SpectralPort ι) (i : ι) : ℝ :=
  Real.sqrt (dressedFluxScale S (S.mass i))*S.column i

theorem actual_unloaded_mount_vector (S : SpectralPort ι) :
    actualDressedOctetPort S 0 0 0=contactEmbed (actualUnloadedMountVector S) := by
  rw [←actual_dressed_octet_port_is_original_lift]
  have hz : dressedRadialLoad 0 0 0=0 := by
    simp [dressedRadialLoad,signedNormSq]
  have hq : dressedCopyGauge 0 0 0=1 := by simp [dressedCopyGauge,hz]
  have ha : (dressedAmbientGauge 0 0 0 : Matrix M M ℝ)=1 := by
    simp only [dressedAmbientGauge,hq,Matrix.one_kronecker_one]
  rw [hz,dressedColumnLift,undoDressedCoordinates,hq,ha,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  ext ⟨i,c⟩ j
  rcases c with c|c <;> rcases j with j|j <;> by_cases h : c=j <;>
    simp [dressedFourfold,Matrix.submatrix_apply,Matrix.kronecker_apply,dressedAmbientSplit,
      dressedCopySplit,contactEmbed,actualUnloadedMountVector,Matrix.one_apply,
      actual_dressed_zero_port_entries,h]

theorem actual_dressed_octet_port_zero_native_derivative (S : SpectralPort ι) (x a b : ℝ) :
    HasDerivAt (fun t => actualDressedOctetPort S (t*x) (t*a) (t*b))
      (fun (i : M) j => (measuredMountCompliance S *ᵥ actualUnloadedMountVector S) i.1*
        (Gr x a b*(G0:Matrix Copy Copy ℝ)) i.2 j) 0 := by
  have h := actual_dressed_octet_port_zero_velocity S x a b
  dsimp only at h
  simpa only [zero_mul,actual_unloaded_mount_vector,actualSignedMountMotion,mount_kronecker_mul_contact] using h

#print axioms actual_dressed_octet_port_zero_velocity
#print axioms actual_unloaded_mount_vector
#print axioms actual_dressed_octet_port_zero_native_derivative
end SAQG.Full.Dynamics
