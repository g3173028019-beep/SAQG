import Dynamics.PressureSharePhysicalPort
import Dynamics.PressureShareReadings

/-! The actual aligned comparison is the restriction of the general
positive CFC divider to the measured physical rank-one pressure ray. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open Matrix PressureLineMoments
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000

abbrev StrainMat := Matrix (Fin 5) (Fin 5) ℝ

def physicalAxisProjection (v : Strain) : StrainMat :=
  (3:ℝ) • Matrix.vecMulVec v v

theorem actual_axis_projection_action (v h : Strain) :
    physicalAxisProjection v *ᵥ h=pressureAxis v h := by
  unfold physicalAxisProjection pressureAxis alignedPressureReadout polarizationDot
  rw [Matrix.smul_mulVec,Matrix.vecMulVec_mulVec]
  funext i
  simp [dotProduct,MulOpposite.smul_eq_mul_unop]
  <;> ring

theorem actual_axis_projection_algebra (v : Strain) (h : polarizationDot v v=1/3) :
    let P := physicalAxisProjection v
    Pᴴ=P ∧ P*P=P := by
  intro P
  have S : Pᴴ=P := by
    ext i j
    simp [P,physicalAxisProjection,Matrix.conjTranspose_apply,Matrix.vecMulVec_apply,mul_comm]
  refine ⟨S,?_⟩
  have hD : v ⬝ᵥ v=(1/3:ℝ) := h
  unfold P physicalAxisProjection
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.vecMulVec_mul_vecMulVec,hD]
  ext i j
  simp [Matrix.vecMulVec_apply,smul_eq_mul]
  <;> ring

theorem actual_aligned_cfc_complement (v : Strain) (ε : ℝ) (hv : polarizationDot v v=1/3)
    (he : ε≤1) :
    let P := physicalAxisProjection v
    CFC.sqrt ((1:StrainMat)-ε • P)=1+(Real.sqrt (1-ε)-1) • P := by
  intro P
  obtain ⟨hP,hPP⟩ := actual_axis_projection_algebra v hv
  change Pᴴ=P at hP
  change P*P=P at hPP
  let r := Real.sqrt (1-ε)
  let c := r-1
  have hr : 0≤r := Real.sqrt_nonneg _
  have R : r^2=1-ε := Real.sq_sqrt (sub_nonneg.2 he)
  have cc : c+c+c*c = -ε := by unfold c; nlinarith
  have hPpsd : P.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hP,hPP] at h
  have hPc : (1-P : StrainMat)ᴴ=1-P := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hP]
  have hPc₂ : ((1-P:StrainMat)*(1-P))=1-P := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hPP]
    abel
  have hPcpsd : (1-P : StrainMat).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1-P : StrainMat)
    rwa [hPc,hPc₂] at h
  have hG : (1+c • P : StrainMat) = (1-P)+r • P := by
    unfold c
    rw [sub_smul,one_smul]
    abel
  apply CFC.sqrt_unique
  · change (1+c • P)*(1+c • P)=1-ε • P
    have H : (1+c • P)*(1+c • P)=(1:StrainMat)+(c+c+c*c) • P := by
      simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,
        Matrix.mul_smul,smul_add,smul_smul,hPP,add_smul]
      abel
    rw [H,cc,neg_smul,sub_eq_add_neg]
  · change 0≤(1+c • P : StrainMat)
    rw [hG]
    exact (hPcpsd.add (hPpsd.smul hr)).nonneg

theorem actual_aligned_read_uses_the_same_positive_complement
    (x y z ε : ℝ) (hn : x^2+y^2+z^2=1) (he : ε≤1) (h : Strain) :
    let v := strainRay x y z
    let P := physicalAxisProjection v
    CFC.sqrt ((1:StrainMat)-ε • P) *ᵥ h=orientationTransmit ε v h := by
  intro v P
  have hv : polarizationDot v v=1/3 := by
    unfold v
    rw [real_strain_ray_normSq,hn]
    norm_num
  rw [show CFC.sqrt ((1:StrainMat)-ε • P)=1+(Real.sqrt (1-ε)-1) • P from
    actual_aligned_cfc_complement v ε hv he,Matrix.add_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec,show P *ᵥ h=pressureAxis v h from actual_axis_projection_action v h] <;> rfl

/-- In the original single aligned measured output, the mass `w` of the
same physical line fixes the divider coefficient. -/
theorem actual_aligned_measured_line_drives_the_same_divider
    (L : PositiveShearMeasure) (nℓ F x y z : ℝ) (hF : 0<F)
    (hn : x^2+y^2+z^2=1) (he : nℓ*L.mu.real Set.univ/(3*F)≤1) (h : Strain) :
    let n : Fin 3→ℝ := ![x,y,z]
    let v := strainRay x y z
    let ρ := nℓ*L.mu.real Set.univ
    let ε := ρ/(3*F)
    let W := finiteMeasuredPressureW (I:=Unit) (fun _ => ρ) (fun _ => n)
    CFC.sqrt ((1:StrainMat)-F⁻¹ • W) *ᵥ h=orientationTransmit ε v h := by
  intro n v ρ ε W
  have hW : F⁻¹ • W=ε • physicalAxisProjection v := by
    ext i j
    change F⁻¹*(∑ _ : Unit,ρ*v i*v j)=ε*(3*(v i*v j))
    rw [Fintype.sum_unique]
    unfold ε
    field_simp [hF.ne'] <;> ring
  rw [hW]
  exact actual_aligned_read_uses_the_same_positive_complement x y z ε hn he h

/-- Orthogonal freedom inside exactly degenerate output blocks leaves the
same spectral comparison. Commutation with the held response `T` is the
mathematical condition that prevents mixing different actual energies. -/
theorem actual_degenerate_rotation_preserves_spectral_reading {I : Type*}
    [Fintype I] [DecidableEq I] (V G T : Matrix I I ℝ)
    (hV : Vᴴ*V=1) (hT : T*V=V*T) :
    (V*G)ᴴ*T*(V*G)=Gᴴ*T*G := by
  rw [Matrix.conjTranspose_mul]
  calc
    _=Gᴴ*(Vᴴ*(T*V))*G := by simp only [mul_assoc]
    _=Gᴴ*T*G := by rw [hT,← mul_assoc Vᴴ V T,hV,one_mul]

#print axioms actual_axis_projection_algebra
#print axioms actual_aligned_cfc_complement
#print axioms actual_aligned_read_uses_the_same_positive_complement
#print axioms actual_aligned_measured_line_drives_the_same_divider
#print axioms actual_degenerate_rotation_preserves_spectral_reading
end SAQG.Full.Dynamics.PressureShare
