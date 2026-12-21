import Quantum.SupportBridge
import Quantum.Response

/-! Exact orthogonal alignment of the original real eight-copy Clifford
body to four identical signed scalar blocks. This is a proof basis only;
the physical formula uses the original signed load coordinates. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix Kronecker
set_option maxHeartbeats 1450000

def dressedRadialLoad (x a b : ℝ) : ℝ := Real.sqrt (signedNormSq x a b)

theorem dressedRadialLoad_sq (x a b : ℝ) :
    dressedRadialLoad x a b ^ 2=signedNormSq x a b := by
  exact Real.sq_sqrt (by unfold signedNormSq; positivity)

def dressedCopyGauge (x a b : ℝ) : Matrix Copy Copy ℝ :=
  if dressedRadialLoad x a b=0 then 1 else
    fromBlocks 1 0 0 ((dressedRadialLoad x a b)⁻¹ • qblock x a b)ᵀ

private theorem qblock_radial (r : ℝ) : qblock r 0 0=r • (1:Matrix Half Half ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qblock,Matrix.one_apply]

private theorem qblock_unit_orthogonal (x a b : ℝ) (h : dressedRadialLoad x a b≠0) :
    let N := (dressedRadialLoad x a b)⁻¹ • qblock x a b
    N*Nᵀ=1 ∧ Nᵀ*N=1 := by
  intro N
  let r := dressedRadialLoad x a b
  have hr : r≠0 := h
  have hsc : r⁻¹*r⁻¹*signedNormSq x a b=1 := by
    rw [← dressedRadialLoad_sq x a b]
    change r⁻¹*r⁻¹*r^2=1
    field_simp [hr]
  constructor
  · unfold N
    rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,qblock_mul_transpose,
      smul_smul,smul_smul,hsc,one_smul]
  · unfold N
    rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,qblock_transpose_mul,
      smul_smul,smul_smul,hsc,one_smul]

theorem dressed_copy_gauge_orthogonal (x a b : ℝ) :
    (dressedCopyGauge x a b)ᵀ*dressedCopyGauge x a b=1 := by
  by_cases hr : dressedRadialLoad x a b=0
  · simp [dressedCopyGauge,hr]
  · have h := (qblock_unit_orthogonal x a b hr).1
    simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul] at h
    rw [dressedCopyGauge,if_neg hr,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply]
    simp [h,Matrix.fromBlocks_one]

private theorem grading_as_blocks :
    (G0:Matrix Copy Copy ℝ)=fromBlocks (1:Matrix Half Half ℝ) 0 0 (-1) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    by_cases h : i=j <;> simp [G0,grading,Matrix.one_apply,Matrix.diagonal_apply,h]

theorem dressed_copy_gauge_grading (x a b : ℝ) :
    (dressedCopyGauge x a b)ᵀ*G0*dressedCopyGauge x a b=G0 := by
  by_cases hr : dressedRadialLoad x a b=0
  · simp [dressedCopyGauge,hr]
  · have h := (qblock_unit_orthogonal x a b hr).1
    simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul] at h
    rw [dressedCopyGauge,if_neg hr,grading_as_blocks,Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
    simp [h]

theorem dressed_copy_gauge_axis (x a b : ℝ) :
    (dressedCopyGauge x a b)ᵀ*Gr x a b*dressedCopyGauge x a b =
      Gr (dressedRadialLoad x a b) 0 0 := by
  by_cases hr : dressedRadialLoad x a b=0
  · have hh : x^2+a^2+b^2=0 := by
      have h := dressedRadialLoad_sq x a b
      rw [hr] at h
      simpa [signedNormSq] using h.symm
    have hx : x=0 := by nlinarith [sq_nonneg a,sq_nonneg b]
    have ha : a=0 := by nlinarith [sq_nonneg x,sq_nonneg b]
    have hb : b=0 := by nlinarith [sq_nonneg x,sq_nonneg a]
    subst x
    subst a
    subst b
    simp [dressedCopyGauge,dressedRadialLoad,signedNormSq]
  · let r := dressedRadialLoad x a b
    have hn : r≠0 := hr
    have hsq : r⁻¹*signedNormSq x a b=r := by
      rw [←dressedRadialLoad_sq]
      change r⁻¹*r^2=r
      field_simp [hn]
    have htop : qblock x a b*(r⁻¹ • qblock x a b)ᵀ=r • (1:Matrix Half Half ℝ) := by
      rw [Matrix.transpose_smul,Matrix.mul_smul,qblock_mul_transpose,smul_smul,hsq]
    have hbot : (r⁻¹ • qblock x a b)*(qblock x a b)ᵀ=r • (1:Matrix Half Half ℝ) := by
      rw [Matrix.smul_mul,qblock_mul_transpose,smul_smul,hsq]
    rw [dressedCopyGauge,if_neg hr,Gr,Gr,Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
    simp only [r,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul] at htop hbot
    simp [htop,hbot,qblock_radial,r]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dressedAmbientGauge (x a b : ℝ) : Matrix (ι×Copy) (ι×Copy) ℝ :=
  (1:Matrix ι ι ℝ) ⊗ₖ dressedCopyGauge x a b

private theorem dressedAmbientGauge_transpose (x a b : ℝ) :
    (dressedAmbientGauge (ι:=ι) x a b)ᵀ =
      (1:Matrix ι ι ℝ) ⊗ₖ (dressedCopyGauge x a b)ᵀ := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp [dressedAmbientGauge,Matrix.transpose_apply,Matrix.kronecker_apply,Matrix.one_apply,eq_comm]

theorem dressed_ambient_gauge_orthogonal (x a b : ℝ) :
    (dressedAmbientGauge (ι:=ι) x a b)ᵀ*dressedAmbientGauge x a b=1 := by
  rw [dressedAmbientGauge_transpose,dressedAmbientGauge,←Matrix.mul_kronecker_mul,
    Matrix.one_mul,dressed_copy_gauge_orthogonal,Matrix.one_kronecker_one]

theorem actual_dressed_octet_alignment (H : Matrix ι ι ℝ) (e : ι→ℝ) (x a b : ℝ) :
    (dressedAmbientGauge x a b)ᵀ*tensorMass H e x a b*dressedAmbientGauge x a b =
      tensorMass H e (dressedRadialLoad x a b) 0 0 := by
  unfold tensorMass
  rw [dressedAmbientGauge_transpose,dressedAmbientGauge]
  simp only [Matrix.mul_add,Matrix.add_mul,←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    dressed_copy_gauge_grading,dressed_copy_gauge_axis]

theorem actual_dressed_octet_mounting_alignment (e : ι→ℝ) (x a b : ℝ) :
    dressedAmbientGauge x a b*contactEmbed e=contactEmbed e*dressedCopyGauge x a b := by
  ext ⟨i,u⟩ v
  simp only [dressedAmbientGauge,Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,
    Fintype.sum_prod_type,contactEmbed]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true,one_mul]
    rw [Finset.sum_eq_single v,Finset.sum_eq_single u]
    · simp; ring
    · intro j _ hj
      simp [hj,Ne.symm hj]
    · simp
    · intro j _ hj
      simp [hj,Ne.symm hj]
    · simp
  · intro j _ hj
    simp [hj,Ne.symm hj]
  · simp

#print axioms dressed_copy_gauge_orthogonal
#print axioms dressed_copy_gauge_axis
#print axioms actual_dressed_octet_alignment
#print axioms actual_dressed_octet_mounting_alignment
end SAQG.Full.Dynamics
