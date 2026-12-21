import Quantum.DynamicsBridge
import Mathlib.Tactic

/-! Single weighted finite-variance calculation for the actual
squared-gap weights, avoiding expansion over an arbitrary pair grid. -/
namespace SAQG.Full.Dynamics.MovingShearComplianceTail
open SAQG.Quantum
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 380000

variable {ι : Type*} [Fintype ι]

def weightedMean (S : SpectralPort ι) : (ι→ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ i,S.w i*z i
  map_add' a b := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem weightedMean_apply (S : SpectralPort ι) (z : ι→ℝ) :
    weightedMean S z=∑ i,S.w i*z i := rfl

theorem weightedMean_const (S : SpectralPort ι) (c : ℝ) :
    weightedMean S (fun _ => c)=c := by
  rw [weightedMean_apply,←Finset.sum_mul,S.w_unit,one_mul]

theorem weightedMean_affine (S : SpectralPort ι) (z : ι→ℝ) (a b : ℝ) :
    weightedMean S (fun i=>a+b*z i)=a+b*weightedMean S z := by
  change weightedMean S ((fun _=>a) + b • z)=_
  rw [map_add,map_smul,weightedMean_const,smul_eq_mul]

def weightedVariance (S : SpectralPort ι) (z : ι→ℝ) : ℝ :=
  weightedMean S (fun i=>(z i)^2)-(weightedMean S z)^2

theorem weightedVariance_affine (S : SpectralPort ι) (z : ι→ℝ) (a b : ℝ) :
    weightedVariance S (fun i=>a+b*z i)=b^2*weightedVariance S z := by
  unfold weightedVariance
  rw [weightedMean_affine]
  have E : (fun i=>(a+b*z i)^2)=(fun _=>a^2)+(2*a*b) • z+b^2 • (fun i=>(z i)^2) := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [E,map_add,map_add,map_smul,map_smul,weightedMean_const]
  simp only [smul_eq_mul]
  ring

def variance (S : SpectralPort ι) : ℝ :=
  weightedVariance S (fun i => S.mass i^2)

theorem variance_centered (S : SpectralPort ι) :
    let m := ∑ i,S.w i*S.mass i^2
    variance S=∑ i,S.w i*(S.mass i^2-m)^2 := by
  let z := fun i => S.mass i^2
  let m := weightedMean S z
  have W := weightedVariance_affine S z (-m) 1
  have Z : weightedMean S (fun i=> -m+1*z i)=0 := by
    rw [weightedMean_affine,one_mul,show weightedMean S z=m from rfl,neg_add_cancel]
  have X : weightedMean S (fun i=>(-m+1*z i)^2)=weightedVariance S z := by
    change weightedMean S (fun i=>(-m+1*z i)^2)-(weightedMean S (fun i=> -m+1*z i))^2
      =1^2*weightedVariance S z at W
    rw [Z,zero_pow (by norm_num : (2:ℕ)≠0),sub_zero,one_pow,one_mul] at W
    exact W
  change weightedVariance S z=∑ i,S.w i*(z i-m)^2
  rw [← X,weightedMean_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actual_visible_squared_mass_variance_pos (S : SpectralPort ι)
    (vis : ∃ i j, 0<S.w i ∧ 0<S.w j ∧ S.mass i^2≠S.mass j^2) :
    0<variance S := by
  let m := ∑ i,S.w i*S.mass i^2
  obtain ⟨i,j,hi,hj,hd⟩ := vis
  have H : ∃ k, 0<S.w k ∧ S.mass k^2≠m := by
    by_cases iE : S.mass i^2=m
    · exact ⟨j,hj,fun jE=>hd (iE.trans jE.symm)⟩
    · exact ⟨i,hi,iE⟩
  obtain ⟨k,hk,hkm⟩ := H
  rw [variance_centered]
  exact Finset.sum_pos' (fun j _=>mul_nonneg (S.w_nonneg j) (sq_nonneg _))
    ⟨k,Finset.mem_univ _,mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hkm))⟩

#print axioms weightedMean_affine
#print axioms weightedVariance_affine
#print axioms variance_centered
#print axioms actual_visible_squared_mass_variance_pos
end
end SAQG.Full.Dynamics.MovingShearComplianceTail
