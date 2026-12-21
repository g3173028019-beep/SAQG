import Quantum.Junction
import Quantum.Section05SpinRest
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! §5.1: derive the p-arm multiplicities from the actual registered
lossless incidence and the spin-pair crossing, not from the heat table.
The selected scattering boundary conditions remain physical inputs. -/
namespace SAQG.Quantum.Section05
open SAQG.Foundation
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

abbrev ArmAmplitude (p : ℕ) := Fin p→ℂ

def armLinearSum (p : ℕ) : ArmAmplitude p →ₗ[ℂ] ℂ where
  toFun u := ∑ i,u i
  map_add' u v := by simp only [Pi.add_apply,Finset.sum_add_distrib]
  map_smul' c u := by simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

def armUniformLine (p : ℕ) : ℂ →ₗ[ℂ] ArmAmplitude p where
  toFun c := fun _=>c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def preparedArmReturn (p : ℕ) : Module.End ℂ (ArmAmplitude p) :=
  (2:ℂ) • (armUniformLine p ∘ₗ ((p:ℂ)⁻¹ • armLinearSum p))-1

theorem actual_arm_return_formula (p : ℕ) (u : ArmAmplitude p) (i : Fin p) :
    preparedArmReturn p u i=2*(p:ℂ)⁻¹*(∑ j,u j)-u i := by
  change (2:ℂ)*((p:ℂ)⁻¹*(∑ j,u j))-u i=_
  ring

private theorem arm_count_ne {p : ℕ} (h : 0<p) : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr h.ne'

private theorem uniform_arm_sum (p : ℕ) (c : ℂ) : armLinearSum p (armUniformLine p c)=(p:ℂ)*c := by
  change (∑ _ : Fin p,c)=(p:ℂ)*c
  simp [nsmul_eq_mul]

theorem actual_arm_boundary_forces_return (p : ℕ) (h : 0<p)
    (u v : ArmAmplitude p) (w : ℂ) (C : ∀ i,u i+v i=w)
    (K : (∑ i : Fin p, (v i - u i))=0) : v=preparedArmReturn p u := by
  have V : v=fun i=>w-u i := by
    funext i
    linear_combination C i
  rw [Finset.sum_sub_distrib,V] at K
  have W : (p:ℂ)*w=2*(∑ i,u i) := by
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at K
    linear_combination K
  funext i
  have P : w=2*(p:ℂ)⁻¹*(∑ j,u j) := by
    apply mul_left_cancel₀ (arm_count_ne h)
    rw [W]
    field_simp [arm_count_ne h]
  rw [actual_arm_return_formula]
  exact congrFun V i |>.trans (congrArg (fun z=>z-u i) P)

theorem actual_registered_arm_return
    {Point Frame Width Area : Type} {ribbons contacts p : ℕ}
    {network : RibbonNetwork Point Frame Width Area ribbons contacts}
    (j : RegisteredJunction (arms:=p) network) (H : network.Registered) (h : 0<p)
    (u v : ArmAmplitude p) (w : ℂ) (C : ∀ i,u i+v i=w)
    (K : (∑ i : Fin p, (v i - u i))=0) :
    (∀ i,network.endPoint (j.endAt i).1 (j.endAt i).2=network.meetingPoint j.hub ∧
      network.endFrame (j.endAt i).1 (j.endAt i).2=network.meetingFrame j.hub) ∧
      v=preparedArmReturn p u :=
  ⟨fun i=>j.same_center H i,actual_arm_boundary_forces_return p h u v w C K⟩

theorem actual_arm_plus_subspace (p : ℕ) (h : 0<p) :
    (preparedArmReturn p).eigenspace 1=(armUniformLine p).range := by
  ext u
  rw [Module.End.mem_eigenspace_iff,one_smul,LinearMap.mem_range]
  constructor
  · intro H
    refine ⟨(p:ℂ)⁻¹*(∑ j,u j),?_⟩
    funext i
    have K := congrFun H i
    rw [actual_arm_return_formula] at K
    change (p:ℂ)⁻¹*(∑ j,u j)=u i
    linear_combination (1/2:ℂ)*K
  · rintro ⟨c,rfl⟩
    funext i
    rw [actual_arm_return_formula]
    change 2*(p:ℂ)⁻¹*armLinearSum p (armUniformLine p c)-c=c
    rw [uniform_arm_sum]
    field_simp [arm_count_ne h]
    ring

theorem actual_arm_minus_subspace (p : ℕ) (h : 0<p) :
    (preparedArmReturn p).eigenspace (-1)=(armLinearSum p).ker := by
  ext u
  rw [Module.End.mem_eigenspace_iff,neg_one_smul,LinearMap.mem_ker]
  constructor
  · intro H
    have K := congrFun H ⟨0,h⟩
    rw [actual_arm_return_formula] at K
    change 2*(p:ℂ)⁻¹*(∑ j,u j)-u ⟨0,h⟩= -u ⟨0,h⟩ at K
    have T : (2*(p:ℂ)⁻¹)*(∑ j,u j)=0 := by linear_combination K
    exact (mul_eq_zero.1 T).resolve_left
      (mul_ne_zero (by norm_num) (inv_ne_zero (arm_count_ne h)))
  · intro H
    funext i
    rw [actual_arm_return_formula]
    change 2*(p:ℂ)⁻¹*armLinearSum p u-u i= -u i
    rw [H,mul_zero,zero_sub]

theorem actual_arm_eigenspace_multiplicities (p : ℕ) (h : 0<p) :
    Module.finrank ℂ ((preparedArmReturn p).eigenspace 1)=1 ∧
      Module.finrank ℂ ((preparedArmReturn p).eigenspace (-1))=p-1 := by
  rw [actual_arm_plus_subspace p h,actual_arm_minus_subspace p h]
  constructor
  · have In : Function.Injective (armUniformLine p) := by
      intro c d E
      exact congrFun E ⟨0,h⟩
    rw [LinearMap.finrank_range_of_inj In,Module.finrank_self]
  · have On : Function.Surjective (armLinearSum p) := by
      intro x
      refine ⟨armUniformLine p ((p:ℂ)⁻¹*x),?_⟩
      rw [uniform_arm_sum,← mul_assoc,mul_inv_cancel₀ (arm_count_ne h),one_mul]
    have K := (armLinearSum p).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr On,finrank_top,Module.finrank_self,
      Module.finrank_pi,Fintype.card_fin] at K
    omega

/-- Combine the p separate middle-occupancy singlet/triplet channels
with the **derived** common arm law on the two outer doublets. One
Dirac field per arm eigendirection is the same-transport matching
input, not a second set of counted degrees of freedom. -/
theorem actual_registered_return_counts (p : ℕ) (h : 0<p) :
    let npos := Module.finrank ℂ ((preparedArmReturn p).eigenspace 1)
    let nneg := Module.finrank ℂ ((preparedArmReturn p).eigenspace (-1))
    (⟨p,0,npos⟩ : SpinCounts)=species p .plus ∧
      (⟨0,p,nneg⟩ : SpinCounts)=species p .minus := by
  obtain ⟨A,B⟩ := actual_arm_eigenspace_multiplicities p h
  dsimp
  rw [A,B]
  constructor
  · rfl
  · have E : ((p-1:ℕ):ℤ)=(p:ℤ)-1 := by omega
    simp [species,E]

#print axioms actual_arm_boundary_forces_return
#print axioms actual_registered_arm_return
#print axioms actual_arm_plus_subspace
#print axioms actual_arm_minus_subspace
#print axioms actual_arm_eigenspace_multiplicities
#print axioms actual_registered_return_counts

end
end SAQG.Quantum.Section05
