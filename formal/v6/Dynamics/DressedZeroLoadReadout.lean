import Dynamics.DressedSameBodySpectralLaw

/-! Literal zero-load endpoint, including the original free masses and
reciprocal incidence. This avoids division by the load α in the
nonzero-shift proof and avoids a moving eigenbranch assumption. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix
set_option maxHeartbeats 1650000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "N" => SignedBlockIndex ι

def dressedZeroSquaresSign (S : SpectralPort ι) : N→ℝ :=
  fun q => if q.2=0 then S.mass q.1 else -S.mass q.1

theorem dressed_real_body_zero_diagonal (S : SpectralPort ι) :
    realSignedScalarBody S 0=diagonal (dressedZeroSquaresSign S) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;> by_cases h : i=j <;>
    simp [realSignedScalarBody,dressedZeroSquaresSign,Matrix.diagonal_apply,h]

theorem dressed_signed_spec_zero_load (S : SpectralPort ι) (f : ℝ→ℝ) :
    dressedSignedSpec S 0 f=diagonal (fun i => f (dressedZeroSquaresSign S i)) := by
  let U := dressedSignedEigenframe S 0
  let D := diagonal (fun i => f (dressedZeroSquaresSign S i))
  let A := diagonal (fun i => f (dressedSignedEigen S 0 i))
  have he : U*A=D*U := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    let v := fun k => U k j
    have h := congrFun (dressed_eigenframe_is_actual_eigenvector S 0 j) i
    change (realSignedScalarBody S 0 *ᵥ v) i=dressedSignedEigen S 0 j*v i at h
    rw [dressed_real_body_zero_diagonal,Matrix.mulVec_diagonal] at h
    change dressedZeroSquaresSign S i*U i j=dressedSignedEigen S 0 j*U i j at h
    by_cases hx : U i j=0
    · simp [hx,D,A]
    · have hh := mul_right_cancel₀ hx h
      simp [D,A,hh,mul_comm]
  change U*A*Uᵀ=D
  rw [he,Matrix.mul_assoc,show U*Uᵀ=1 from dressedSignedEigenframe_right S 0,Matrix.mul_one]

theorem actual_dressed_zero_port_entries (S : SpectralPort ι) (i : ι) (a j : Fin 2) :
    actualDressedScalarPort S 0 (i,a) j =
      if a=j then Real.sqrt (dressedFluxScale S (S.mass i))*S.column i else 0 := by
  unfold actualDressedScalarPort dressedBodySign dressedBodyGramRoot
  rw [dressed_signed_spec_zero_load,dressed_signed_spec_zero_load,Matrix.diagonal_mul]
  unfold sameSignInput dressedScalarGrading
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases a <;> fin_cases j <;>
    simp [dressedZeroSquaresSign,dressedScalarIncident,abs_of_pos (S.positive i),
      abs_of_neg (neg_lt_zero.mpr (S.positive i)),S.positive i,not_lt.mpr (S.positive i).le] <;> ring_nf <;> simp

theorem actual_dressed_zero_weight (S : SpectralPort ι) (i : ι) :
    dressedFluxScale S (S.mass i)*S.column i^2=S.w i := by
  unfold dressedFluxScale dressedPhi SpectralPort.w SpectralPort.p
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [add_comm (S.mass j) (S.mass i)]
  ring

theorem actual_dressed_zero_even_spectral_read (S : SpectralPort ι) (f : ℝ→ℝ)
    (hf : ∀ i, f (-S.mass i)=f (S.mass i)) :
    let V := actualDressedScalarPort S 0
    Vᵀ*dressedSignedSpec S 0 f*V =
      (∑ i, S.w i*f (S.mass i)) • (1:Matrix (Fin 2) (Fin 2) ℝ) := by
  intro V
  rw [dressed_signed_spec_zero_load]
  ext a b
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
  by_cases h : a=b
  · subst b
    simp only [Matrix.smul_apply,Matrix.one_apply,eq_self,ite_true,smul_eq_mul,mul_one]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single a]
    · change V (i,a) a*f (dressedZeroSquaresSign S (i,a))*V (i,a) a=_
      have hV := actual_dressed_zero_port_entries S i a a
      change V (i,a) a=(if a=a then _ else _) at hV
      simp only [eq_self,ite_true] at hV
      rw [hV,←actual_dressed_zero_weight S i]
      have ht : f (dressedZeroSquaresSign S (i,a))=f (S.mass i) := by
        fin_cases a <;> simp [dressedZeroSquaresSign,hf]
      rw [ht]
      have hp := Real.sq_sqrt (dressedFluxScale_positive S (S.positive i)).le
      linear_combination f (S.mass i)*(S.column i)^2*hp
    · intro k _ hk
      have he : V (i,k) a=0 := by
        simpa [V,hk] using actual_dressed_zero_port_entries S i k a
      simp [he]
    · simp
  · simp only [Matrix.smul_apply,Matrix.one_apply,if_neg h,smul_eq_mul,mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k=a
    · subst k
      have he : V (i,a) b=0 := by
        simpa [V,h] using actual_dressed_zero_port_entries S i a b
      simp [he]
    · have he : V (i,k) a=0 := by
        simpa [V,hk] using actual_dressed_zero_port_entries S i k a
      simp [he]

theorem actual_dressed_scalar_port_normalized_all (S : SpectralPort ι) (r : ℝ) :
    (actualDressedScalarPort S r)ᵀ*actualDressedScalarPort S r=1 := by
  by_cases hr : r=0
  · subst r
    have H := actual_dressed_zero_even_spectral_read S (fun _ => 1) (fun _ => rfl)
    simpa [dressedSignedSpec_one,S.w_unit] using H
  · exact actual_dressed_scalar_port_normalized S r hr

theorem actual_dressed_scalar_port_resolvent_all (S : SpectralPort ι) (r k : ℝ) :
    let V := actualDressedScalarPort S r
    Vᵀ*(realSignedScalarBody S r^2+k^2 • (1:Matrix N N ℝ))⁻¹*V =
      (S.T (k^2)/(1+r^2*S.T (k^2))) • (1:Matrix (Fin 2) (Fin 2) ℝ) := by
  intro V
  by_cases hr : r=0
  · subst r
    have hf (i : ι) : ((-S.mass i)^2+k^2)⁻¹=(S.mass i^2+k^2)⁻¹ := by rw [neg_sq]
    have H := actual_dressed_zero_even_spectral_read S (fun t => (t^2+k^2)⁻¹) hf
    have hT : (∑ i, S.w i*(S.mass i^2+k^2)⁻¹)=S.T (k^2) := by
      rw [S.exact_positive_decomposition (k^2) (sq_nonneg k)]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_eq_mul_inv,add_comm]
    change (actualDressedScalarPort S 0)ᵀ*
      (realSignedScalarBody S 0^2+k^2 • (1:Matrix N N ℝ))⁻¹*actualDressedScalarPort S 0=_
    rw [←actual_dressed_even_resolvent S 0 k]
    simpa [hT] using H
  · exact actual_dressed_scalar_port_compressed_resolvent S r k hr

#print axioms actual_dressed_zero_even_spectral_read
#print axioms actual_dressed_scalar_port_normalized_all
#print axioms actual_dressed_scalar_port_resolvent_all
end SAQG.Full.Dynamics
