import Dynamics.DressedSignedDyson
import Mathlib.Analysis.Matrix.Spectrum

/-! The real signed scalar block of the actual §18 body, its unitarily
paired signs and its actual resolvent identification. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix
set_option maxHeartbeats 1300000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev SignedBlockIndex (ι : Type*) := ι×Fin 2

def realSignedScalarBody (S : SpectralPort ι) (r : ℝ) :
    Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ :=
  fun i j =>
    if i.2=j.2 then
      if i.1=j.1 then if i.2=0 then S.mass i.1 else -S.mass i.1 else 0
    else r*S.column i.1*S.column j.1

theorem actual_real_signed_body_is_hermitian (S : SpectralPort ι) (r : ℝ) :
    (realSignedScalarBody S r).IsHermitian := by
  change (realSignedScalarBody S r)ᴴ=realSignedScalarBody S r
  ext q p
  rcases q with ⟨i,a⟩
  rcases p with ⟨j,b⟩
  fin_cases a <;> fin_cases b <;>
    by_cases h : i=j <;>
    simp [realSignedScalarBody,Matrix.conjTranspose_apply,h,eq_comm] <;> ring

theorem actual_real_signed_body_shift (S : SpectralPort ι) (k r : ℝ) :
    physicalDressedSignedShift S k r =
      (realSignedScalarBody S r).map Complex.ofRealHom-
        (Complex.I*Complex.ofReal k) • (1:Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℂ) := by
  ext q p
  rcases q with ⟨i,a⟩
  rcases p with ⟨j,b⟩
  fin_cases a <;> fin_cases b <;> by_cases h : i=j <;>
    simp [physicalDressedSignedShift,bareSignedMassEntry,bareOriginalInjection,twoPortCliffordLoad,
      realSignedScalarBody,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.one_apply,Fin.sum_univ_two,
      Matrix.smul_apply,h] <;> ring <;> simp

theorem actual_real_signed_body_det_ne (S : SpectralPort ι) (r : ℝ) :
    (realSignedScalarBody S r).det≠0 := by
  have he := physical_dressed_signed_block_inverse S 0 r
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_one] at hd
  intro h
  have hz : (physicalDressedSignedShift S 0 r).det=0 := by
    rw [actual_real_signed_body_shift]
    simp only [Complex.ofReal_zero,mul_zero,zero_smul,sub_zero]
    calc
      _ = Complex.ofRealHom ((realSignedScalarBody S r).det) :=
        (Complex.ofRealHom.map_det (realSignedScalarBody S r)).symm
      _ = 0 := by rw [h,map_zero]
  rw [hz,zero_mul] at hd
  exact zero_ne_one hd

theorem actual_real_signed_body_eigen_ne (S : SpectralPort ι) (r : ℝ)
    (i : SignedBlockIndex ι) : (actual_real_signed_body_is_hermitian S r).eigenvalues i≠0 := by
  intro h
  apply actual_real_signed_body_det_ne S r
  rw [(actual_real_signed_body_is_hermitian S r).det_eq_prod_eigenvalues]
  exact Finset.prod_eq_zero (Finset.mem_univ i) h

def signedFirstLeft (S : SpectralPort ι) (v : SignedBlockIndex ι→ℝ) : ℝ :=
  ∑ i, S.column i*v (i,0)

def signedFirstRight (S : SpectralPort ι) (v : SignedBlockIndex ι→ℝ) : ℝ :=
  ∑ i, S.column i*v (i,1)

theorem actual_signed_body_mulVec_left (S : SpectralPort ι) (r : ℝ)
    (v : SignedBlockIndex ι→ℝ) (i : ι) :
    (realSignedScalarBody S r *ᵥ v) (i,0)=
      S.mass i*v (i,0)+r*S.column i*signedFirstRight S v := by
  rw [Matrix.mulVec_apply,dotProduct,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,Matrix.row_apply,realSignedScalarBody]
  simp only [ite_true,ite_false,Fin.isValue,zero_ne_one,ite_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ]
  rw [signedFirstRight,Finset.mul_sum]
  apply congrArg ((S.mass i*v (i,0))+·)
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actual_signed_body_mulVec_right (S : SpectralPort ι) (r : ℝ)
    (v : SignedBlockIndex ι→ℝ) (i : ι) :
    (realSignedScalarBody S r *ᵥ v) (i,1)=
      r*S.column i*signedFirstLeft S v-S.mass i*v (i,1) := by
  rw [Matrix.mulVec_apply,dotProduct,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,Matrix.row_apply,realSignedScalarBody]
  simp only [ite_true,ite_false,Fin.isValue,one_ne_zero,ite_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ]
  rw [signedFirstLeft,Finset.mul_sum,sub_eq_add_neg,←neg_mul]
  apply congrArg (·+(-S.mass i*v (i,1)))
  apply Finset.sum_congr rfl
  intro j _
  ring

def signedPairQuarterTurn (v : SignedBlockIndex ι→ℝ) : SignedBlockIndex ι→ℝ :=
  fun i => if i.2=0 then -v (i.1,1) else v (i.1,0)

theorem signedPairQuarterTurn_squared (v : SignedBlockIndex ι→ℝ) :
    signedPairQuarterTurn (signedPairQuarterTurn v)=-v := by
  funext q
  rcases q with ⟨i,a⟩
  fin_cases a <;> simp [signedPairQuarterTurn]

theorem actual_signed_body_anticommutes_turn (S : SpectralPort ι) (r : ℝ)
    (v : SignedBlockIndex ι→ℝ) :
    realSignedScalarBody S r *ᵥ signedPairQuarterTurn v =
      -signedPairQuarterTurn (realSignedScalarBody S r *ᵥ v) := by
  have hL : signedFirstLeft S (signedPairQuarterTurn v)=-signedFirstRight S v := by
    simp [signedFirstLeft,signedFirstRight,signedPairQuarterTurn,Finset.sum_neg_distrib]
  have hR : signedFirstRight S (signedPairQuarterTurn v)=signedFirstLeft S v := by
    simp [signedFirstLeft,signedFirstRight,signedPairQuarterTurn]
  funext q
  rcases q with ⟨i,a⟩
  fin_cases a
  · change (realSignedScalarBody S r *ᵥ signedPairQuarterTurn v) (i,0)=
      -signedPairQuarterTurn (realSignedScalarBody S r *ᵥ v) (i,0)
    rw [actual_signed_body_mulVec_left,hR]
    simp [signedPairQuarterTurn,actual_signed_body_mulVec_right,Pi.neg_apply]
    ring
  · change (realSignedScalarBody S r *ᵥ signedPairQuarterTurn v) (i,1)=
      -signedPairQuarterTurn (realSignedScalarBody S r *ᵥ v) (i,1)
    rw [actual_signed_body_mulVec_right,hL]
    simp [signedPairQuarterTurn,actual_signed_body_mulVec_left,Pi.neg_apply]
    ring

/-- The lower row of the genuine signed eigenvector equation. It holds
for every vector in a possibly multiple positive eigenvalue. -/
theorem actual_dressed_positive_eigenvector_lower_row (S : SpectralPort ι) (r μ : ℝ)
    (hμ : 0<μ) (v : SignedBlockIndex ι→ℝ) (hv : realSignedScalarBody S r *ᵥ v = μ • v)
    (i : ι) :
    v (i,1)=r*S.column i*signedFirstLeft S v/(S.mass i+μ) := by
  have H := congrFun hv (i,1)
  rw [actual_signed_body_mulVec_right] at H
  change r*S.column i*signedFirstLeft S v-S.mass i*v (i,1)=μ*v (i,1) at H
  apply (eq_div_iff (add_pos (S.positive i) hμ).ne').2
  linear_combination -H

#print axioms actual_real_signed_body_shift
#print axioms actual_real_signed_body_det_ne
#print axioms actual_real_signed_body_eigen_ne
#print axioms actual_signed_body_anticommutes_turn
#print axioms actual_dressed_positive_eigenvector_lower_row
end SAQG.Full.Dynamics
