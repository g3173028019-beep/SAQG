import Dynamics.DoubleArmFiniteSqueezeGram
import Dynamics.DoubleArmNumberTail

/-! Exact adjoint norm difference and finite-prefix coercivity for
the actual squeezed creation map. This is an all-finite input to
the first-gap lower estimate. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1300000

def normalizedPhysicalSqueeze (N : ℕ) (s : ℝ) : RealLoad N :=
  (Real.sqrt (2*spinJ N))⁻¹ • physicalMagneticSqueeze N s

theorem original_squeeze_adjoint_commutator (N : ℕ) (s : ℝ) (hs : s≠0) :
    physicalMagneticSqueeze N s*(physicalMagneticSqueeze N s)ᵀ -
      (physicalMagneticSqueeze N s)ᵀ*physicalMagneticSqueeze N s =
      (2:ℝ) • spinOne N := by
  let Z := spinThree N
  let K := skewMagneticSpin N
  have hZ : Zᵀ=Z := by simp [Z,spinThree]
  have hK : Kᵀ= -K := skewMagneticSpin_transpose N
  have hS : (physicalMagneticSqueeze N s)ᵀ = s • Z-s⁻¹ • K := by
    unfold physicalMagneticSqueeze
    change (s • Z+s⁻¹ • K)ᵀ=_
    rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,hZ,hK,smul_neg]
    <;> exact (sub_eq_add_neg _ _).symm
  rw [hS]
  change (s • Z+s⁻¹ • K)*(s • Z-s⁻¹ • K) -
    (s • Z-s⁻¹ • K)*(s • Z+s⁻¹ • K)=_
  simp only [sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  simp only [smul_sub,smul_add,smul_smul,mul_inv_cancel₀ hs,inv_mul_cancel₀ hs,one_smul]
  have hC : Z*K-K*Z= -(spinOne N) := actual_magnetic_skew_commutator N
  calc
    _ = -(Z*K-K*Z)+ -(Z*K-K*Z) := by abel
    _ = _ := by rw [hC,neg_neg,two_smul]

theorem actual_original_squeezed_adjoint_norm_difference (N : ℕ)
    (s : ℝ) (hN : 0 < N) (hs : s≠0) (v : State N) :
    normSq ((normalizedPhysicalSqueeze N s)ᵀ *ᵥ v) -
      normSq (normalizedPhysicalSqueeze N s *ᵥ v) =
      energy (spinOne N) v/(spinJ N) := by
  let j := spinJ N
  let S := physicalMagneticSqueeze N s
  have hj : 0 < j := spinJ_pos hN
  have hC := congrArg (fun M=>energy M v) (original_squeeze_adjoint_commutator N s hs)
  change energy (S*Sᵀ-Sᵀ*S) v=energy ((2:ℝ) • spinOne N) v at hC
  rw [original_energy_sub,original_energy_smul,
    ← show (Sᵀ)ᵀ*Sᵀ=S*Sᵀ by rw [Matrix.transpose_transpose],
    original_energy_gram,original_energy_gram] at hC
  unfold normalizedPhysicalSqueeze
  rw [Matrix.transpose_smul,Matrix.smul_mulVec,Matrix.smul_mulVec,normSq_scale,normSq_scale,← mul_sub]
  change ((Real.sqrt (2*j))⁻¹)^2*(normSq (Sᵀ *ᵥ v)-normSq (S *ᵥ v))=_
  rw [hC,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*j)]
  change (2*j)⁻¹*(2*energy (spinOne N) v)=energy (spinOne N) v/j
  field_simp [hj.ne']
  <;> ring

theorem actual_creation_coercive_on_exact_finite_low_number_prefix
    (N K : ℕ) (hN : 0 < N) (s : ℝ) (hs : s≠0) (v : State N)
    (hSupport : ∀ i : Fin (N+1),K < i.val → polarizedNumberCoordinates N v i=0) :
    (1-(K:ℝ)/spinJ N)*normSq v ≤ normSq ((normalizedPhysicalSqueeze N s)ᵀ *ᵥ v) := by
  let j := spinJ N
  let A := polarizedSpinMatrix N
  let u := polarizedNumberCoordinates N v
  have hj : 0 < j := spinJ_pos hN
  have hA : Aᵀ*A=1 := polarizedSpinMatrix_orthogonal N hN
  have hA' : A*Aᵀ=1 := mul_eq_one_comm.mp hA
  have hNrm : normSq u=normSq v := by
    have h := Matrix.dotProduct_transpose_mulVec Aᵀ v (Aᵀ *ᵥ v)
    rw [Matrix.transpose_transpose,Matrix.mulVec_mulVec,hA',Matrix.one_mulVec] at h
    exact h.symm
  have hSum : (∑ i : Fin (N+1),(i.val:ℝ)*(u i)^2) ≤ (K:ℝ)*normSq v := by
    rw [← hNrm]
    unfold normSq dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _=>?_
    by_cases hi : i.val ≤ K
    · have H : (i.val:ℝ) ≤ (K:ℝ) := by exact_mod_cast hi
      simpa only [pow_two] using mul_le_mul_of_nonneg_right H (sq_nonneg (u i))
    · have H : u i=0 := hSupport i (by omega)
      rw [H]
      norm_num
  have hDef := actual_polarized_deficit_is_number N hN v
  have hLo : (1-(K:ℝ)/j)*normSq v ≤ energy (spinOne N) v/j := by
    apply (le_div_iff₀ hj).2
    have H : ((1-(K:ℝ)/j)*normSq v)*j=j*normSq v-(K:ℝ)*normSq v := by
      field_simp [hj.ne']
      <;> ring
    rw [H]
    change j*normSq v-energy (spinOne N) v=∑ i : Fin (N+1),(i.val:ℝ)*(u i)^2 at hDef
    linarith only [hDef,hSum]
  have hD := actual_original_squeezed_adjoint_norm_difference N s hN hs v
  exact hLo.trans (by linarith only [hD,normSq_nonneg (normalizedPhysicalSqueeze N s *ᵥ v)])

#print axioms original_squeeze_adjoint_commutator
#print axioms actual_original_squeezed_adjoint_norm_difference
#print axioms actual_creation_coercive_on_exact_finite_low_number_prefix
end SAQG.Full.Dynamics.DoubleArm
