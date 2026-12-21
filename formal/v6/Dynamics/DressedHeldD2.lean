import Dynamics.DressedScalarMountGraph
import Dynamics.DressedHeldClampedIdentity

/-! Identify the exact right hand side of the original held clamp
identity with the second scalar insertion on the true held vacuum.
For the actual Dirac block the held shear coupling is linear. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => ι×Copy

def actualHeldSignedFrameContact (S : SpectralPort ι) (x a b : ℝ) (Y : Matrix M Copy ℝ) :
    Matrix M M ℝ :=
  (actualMountBodyFrame S x a b)ᵀ * actualHeldContactMatrix Y * actualMountBodyFrame S x a b

theorem actual_held_signed_frame_contact_symmetric (S : SpectralPort ι) (x a b : ℝ)
    (Y : Matrix M Copy ℝ) : (actualHeldSignedFrameContact S x a b Y)ᵀ=
      actualHeldSignedFrameContact S x a b Y := by
  unfold actualHeldSignedFrameContact
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,actual_held_contact_transpose]
  simp only [Matrix.mul_assoc]

theorem actual_held_second_signed_frame_contact_coeff (S : SpectralPort ι) (x a b : ℝ)
    (Y : Matrix M Copy ℝ) :
    let U := actualMountBodyFrame S x a b
    let B := actualHeldContactMatrix Y
    let W := actualHeldSignedFrameContact S x a b Y
    Uᵀ*(B*B)*U=W*W := by
  intro U B W
  have hU : U*Uᵀ=1 := mul_eq_one_comm.mp (actual_mount_frame_orthogonal S x a b)
  have hW : W=Uᵀ*B*U := rfl
  rw [hW]
  calc
    _ = Uᵀ*B*(U*Uᵀ)*B*U := by rw [hU,Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

def actualHeldScalarNormalization (S : SpectralPort ι) (x a b k : ℝ) (i : M) : ℝ :=
  (Real.sqrt (2*actualMountMatterEnergy S x a b k i))⁻¹

def actualHeldScalarSecondInsertion (S : SpectralPort ι) (x a b k : ℝ) (Y : Matrix M Copy ℝ) :
    State (M⊕M) →ₗ[ℂ] State (M⊕M) :=
  let W := actualHeldSignedFrameContact S x a b Y
  let r := actualHeldScalarNormalization S x a b k
  ∑ i : M, ∑ j : M, ((2*(W*W) i j:ℝ):ℂ) •
    ((scalarNumberFieldAdjoint r i).comp (scalarNumberField r j))

private theorem held_scalar_density_vacuum_coefficient (r : M→ℝ) (i j : M) :
    scalarNumberFieldAdjoint r i (scalarNumberField r j vacuum) (0:Occupation (M⊕M)) =
      if i=j then (r i:ℂ)^2 else 0 := by
  rw [scalar_density_number_vacuum]
  have hp : oneQuantum (Sum.inl i : M⊕M)+oneQuantum (Sum.inr j)≠0 := by
    intro h
    have h' := congrArg quanta h
    rw [doubleQuantum_quanta,vacuum_quanta] at h'
    omega
  simp only [Finsupp.smul_apply,Finsupp.add_apply,ket,Finsupp.single_apply,hp,Ne.symm hp,if_false,
    vacuum,ite_true,zero_add]
  by_cases h : i=j <;> simp [h,pow_two,ket]

theorem actual_held_scalar_second_insertion_vacuum (S : SpectralPort ι) (x a b k : ℝ)
    (Y : Matrix M Copy ℝ) :
    let W := actualHeldSignedFrameContact S x a b Y
    let E := actualMountMatterEnergy S x a b k
    actualHeldScalarSecondInsertion S x a b k Y vacuum (0:Occupation (M⊕M))=
      ((∑ i, (W*W) i i/E i : ℝ):ℂ) := by
  intro W E
  let ev : State (M⊕M) →ₗ[ℂ] ℂ := Finsupp.lapply (0:Occupation (M⊕M))
  change ev (actualHeldScalarSecondInsertion S x a b k Y vacuum)=_
  simp only [actualHeldScalarSecondInsertion,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,
    LinearMap.map_smul,LinearMap.comp_apply,ev,Finsupp.lapply_apply,
    held_scalar_density_vacuum_coefficient,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hE : 0<E i := actual_mount_matter_energy_positive S x a b k i
  have hr : (actualHeldScalarNormalization S x a b k i)^2=(2*E i)⁻¹ := by
    rw [actualHeldScalarNormalization,inv_pow,Real.sq_sqrt (by change 0≤2*E i; positivity)]
  have he : (2*(W*W) i i)*(actualHeldScalarNormalization S x a b k i)^2=(W*W) i i/E i := by
    rw [hr]
    field_simp [hE.ne']
  rw [Finset.sum_eq_single i]
  · simpa only [if_pos rfl,ite_true,Complex.ofReal_mul,Complex.ofReal_pow] using congrArg Complex.ofReal he
  · intro j _ hj
    simp only [if_neg (Ne.symm hj)]
  · simp

theorem original_held_ground_second_order_clamp (S : SpectralPort ι) (x a b k : ℝ)
    (Y : Matrix M Copy ℝ) :
    let W := actualHeldSignedFrameContact S x a b Y
    let E := actualMountMatterEnergy S x a b k
    actualHeldScalarSecondInsertion S x a b k Y vacuum (0:Occupation (M⊕M)) =
      ((2*(∑ i, ∑ j, actualHeldPairSpectralWeight S x a b k W i j/(E i+E j)) : ℝ):ℂ) := by
  intro W E
  rw [actual_held_scalar_second_insertion_vacuum]
  exact congrArg Complex.ofReal (actual_held_clamped_graph_identity S x a b k W
    (actual_held_signed_frame_contact_symmetric S x a b Y)).symm

#print axioms actual_held_second_signed_frame_contact_coeff
#print axioms actual_held_scalar_second_insertion_vacuum
#print axioms original_held_ground_second_order_clamp
end SAQG.Full.Dynamics
