import Dynamics.PairSpectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Module

/-! §15.5 genuine arbitrary Hermitian load mixing: a weighted mixed
trace is a continuous resolvent on the finite matrix space before any
eigenframe is chosen. Its scalar denominators in each actual frame
are the original interpolation of squared masses. -/
namespace SAQG.Full.Dynamics
open Unitary
open scoped ComplexOrder Topology Matrix.Norms.L2Operator BigOperators
open Matrix ContinuousLinearMap Filter Set
noncomputable section
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev AffinePairMat := Matrix ι ι ℂ

/-- On the ji entry in an H-eigenframe, the coefficient is
(1−ξ)λ_i+ξλ_j+z. The shift z here is before the Feynman prefactor. -/
def affinePairEnd (H : @AffinePairMat ι) (ξ z : ℝ) :
    @AffinePairMat ι →L[ℂ] @AffinePairMat ι :=
  ((1-ξ:ℝ):ℂ)•mulLeftRight ℂ _ 1 H +(ξ:ℂ)•mulLeftRight ℂ _ H 1+
    (z:ℂ)•1

theorem affine_pair_end_apply (H X : @AffinePairMat ι) (ξ z : ℝ) :
    affinePairEnd H ξ z X =
      ((1-ξ:ℝ):ℂ)•(X*H)+(ξ:ℂ)•(H*X)+(z:ℂ)•X := by
  change ((1-ξ:ℝ):ℂ)•(1*X*H)+(ξ:ℂ)•(H*X*1)+(z:ℂ)•X=_
  rw [one_mul,mul_one]

/-- A common physical offset shifts the two mass legs together, with
exact total coefficient (1-ξ)+ξ=1. -/
theorem affine_pair_end_actual_common_offset (H : @AffinePairMat ι) (ξ z x : ℝ) :
    affinePairEnd (H+x•1) ξ z=affinePairEnd H ξ (z+x) := by
  apply ContinuousLinearMap.ext
  intro X
  rw [affine_pair_end_apply,affine_pair_end_apply]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    mul_one,one_mul,smul_add,Complex.ofReal_add,add_smul]
  module

theorem affine_pair_end_diagonal_apply (l : ι→ℝ) (X : @AffinePairMat ι) (ξ z : ℝ)
    (i j : ι) :
    affinePairEnd (Matrix.diagonal fun i=>(l i:ℂ)) ξ z X i j =
      ((mix ξ (l j) (l i)+z:ℝ):ℂ)*X i j := by
  rw [affine_pair_end_apply]
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
    smul_eq_mul,mix]
  push_cast
  ring

theorem affine_pair_end_conj_apply (U : unitary (@AffinePairMat ι)) (H X : @AffinePairMat ι)
    (ξ z : ℝ) :
    let C := conjStarAlgAut ℂ (@AffinePairMat ι) U
    affinePairEnd (C H) ξ z (C X)=C (affinePairEnd H ξ z X) := by
  intro C
  rw [affine_pair_end_apply,affine_pair_end_apply]
  simp only [map_add,map_smul,map_mul]

omit [Fintype ι] [DecidableEq ι] in
private theorem affine_pair_real_diagonal_nonzero (l : ι→ℝ) (L : ∀ i,0<l i)
    (ξ z : ℝ) (Q : ξ∈Icc (0:ℝ) 1) (Z : 0≤z) (i j : ι) :
    (↑(mix ξ (l j) (l i)+z:ℝ):ℂ)≠0 := by
  apply Complex.ofReal_ne_zero.2
  have T : 0<mix ξ (l j) (l i) := mix_pos (l j) (l i) ξ (L j) (L i) Q
  exact (add_pos_of_pos_of_nonneg T Z).ne'

theorem affine_pair_end_diagonal_isUnit (l : ι→ℝ) (L : ∀ i,0<l i)
    (ξ z : ℝ) (Q : ξ∈Icc (0:ℝ) 1) (Z : 0≤z) :
    IsUnit (affinePairEnd (Matrix.diagonal fun i=>(l i:ℂ)) ξ z) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.2
  refine ⟨fun X Y E=>?_,fun Y=>?_⟩
  · ext i j
    have J := congrFun (congrFun E i) j
    rw [affine_pair_end_diagonal_apply,affine_pair_end_diagonal_apply] at J
    exact mul_left_cancel₀ (affine_pair_real_diagonal_nonzero l L ξ z Q Z i j) J
  · let X : @AffinePairMat ι := fun i j=>((↑(mix ξ (l j) (l i)+z:ℝ):ℂ))⁻¹*Y i j
    refine ⟨X,?_⟩
    ext i j
    rw [affine_pair_end_diagonal_apply]
    change _*(_*Y i j)=Y i j
    rw [←mul_assoc,mul_inv_cancel₀ (affine_pair_real_diagonal_nonzero l L ξ z Q Z i j),one_mul]

theorem affine_pair_end_posDef_isUnit (H : @AffinePairMat ι) (D : H.PosDef)
    (ξ z : ℝ) (Q : ξ∈Icc (0:ℝ) 1) (Z : 0≤z) : IsUnit (affinePairEnd H ξ z) := by
  let Y := D.isHermitian
  let C := conjStarAlgAut ℂ (@AffinePairMat ι) Y.eigenvectorUnitary
  let Λ := Matrix.diagonal (fun i=>(Y.eigenvalues i:ℂ))
  have E : H=C Λ := Y.spectral_theorem
  have D' : Function.Bijective ⇑(affinePairEnd Λ ξ z) :=
    ContinuousLinearMap.isUnit_iff_bijective.1
      (affine_pair_end_diagonal_isUnit Y.eigenvalues (fun i=>D.eigenvalues_pos i) ξ z Q Z)
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have F (X : @AffinePairMat ι) : affinePairEnd H ξ z X = C (affinePairEnd Λ ξ z (C.symm X)) := by
    have J : affinePairEnd (C Λ) ξ z (C (C.symm X)) = C (affinePairEnd Λ ξ z (C.symm X)) :=
      affine_pair_end_conj_apply Y.eigenvectorUnitary Λ (C.symm X) ξ z
    rw [C.apply_symm_apply,←E] at J
    exact J
  refine ⟨fun X₁ X₂ EQ=>?_,fun Z=>?_⟩
  · exact C.symm.injective (D'.1 (C.injective ((F X₁).symm.trans (EQ.trans (F X₂)))))
  · obtain ⟨X,EX⟩ := D'.2 (C.symm Z)
    refine ⟨C X,?_⟩
    rw [F,C.symm_apply_apply,EX,C.apply_symm_apply]

private theorem affine_pair_inverse_apply_diagonal (l : ι→ℝ) (L : ∀ i,0<l i)
    (ξ z : ℝ) (Q : ξ∈Icc (0:ℝ) 1) (Z : 0≤z) (X : @AffinePairMat ι) (i j : ι) :
    Ring.inverse (affinePairEnd (Matrix.diagonal fun i=>(l i:ℂ)) ξ z) X i j =
      ((↑(mix ξ (l j) (l i)+z:ℝ):ℂ))⁻¹*X i j := by
  let S := affinePairEnd (Matrix.diagonal fun i=>(l i:ℂ)) ξ z
  have U : IsUnit S := affine_pair_end_diagonal_isUnit l L ξ z Q Z
  have E := congrArg (fun G : @AffinePairMat ι →L[ℂ] @AffinePairMat ι=>G X i j)
    (Ring.mul_inverse_cancel S U)
  change S (Ring.inverse S X) i j=X i j at E
  rw [affine_pair_end_diagonal_apply] at E
  rw [←E,←mul_assoc,inv_mul_cancel₀ (affine_pair_real_diagonal_nonzero l L ξ z Q Z i j),one_mul]

private theorem affine_pair_inverse_posDef_conjugation (H : @AffinePairMat ι) (D : H.PosDef)
    (ξ z : ℝ) (Q : ξ∈Icc (0:ℝ) 1) (Z : 0≤z) (X : @AffinePairMat ι) :
    let Y := D.isHermitian
    let C := conjStarAlgAut ℂ (@AffinePairMat ι) Y.eigenvectorUnitary
    let Λ := Matrix.diagonal (fun i=>(Y.eigenvalues i:ℂ))
    Ring.inverse (affinePairEnd H ξ z) X =
      C (Ring.inverse (affinePairEnd Λ ξ z) (C.symm X)) := by
  intro Y C Λ
  have E : H=C Λ := Y.spectral_theorem
  let S := affinePairEnd H ξ z
  let T := affinePairEnd Λ ξ z
  have SU : IsUnit S := affine_pair_end_posDef_isUnit H D ξ z Q Z
  have TU : IsUnit T :=
    affine_pair_end_diagonal_isUnit Y.eigenvalues (fun i=>D.eigenvalues_pos i) ξ z Q Z
  apply (ContinuousLinearMap.isUnit_iff_bijective.1 SU).1
  have E₁ : S (Ring.inverse S X)=X := congrArg
    (fun G : @AffinePairMat ι →L[ℂ] @AffinePairMat ι=>G X) (Ring.mul_inverse_cancel S SU)
  have E₂ : T (Ring.inverse T (C.symm X))=C.symm X := congrArg
    (fun G : @AffinePairMat ι →L[ℂ] @AffinePairMat ι=>G (C.symm X)) (Ring.mul_inverse_cancel T TU)
  have E₃ : S (C (Ring.inverse T (C.symm X)))=C (T (Ring.inverse T (C.symm X))) := by
    have J : affinePairEnd (C Λ) ξ z (C (Ring.inverse T (C.symm X)))=
        C (affinePairEnd Λ ξ z (Ring.inverse T (C.symm X))) :=
      affine_pair_end_conj_apply Y.eigenvectorUnitary Λ (Ring.inverse T (C.symm X)) ξ z
    rw [←E] at J
    exact J
  change S (Ring.inverse S X)=S (C (Ring.inverse T (C.symm X)))
  rw [E₁,E₃,E₂,C.apply_symm_apply]

/-- Weighted pair resolvent in source units, invariantly before a frame choice.
The power n=1 is the kernel; n=2 is the fixed ξ susceptibility moment. -/
def affinePairWork (H A B : @AffinePairMat ι) (ξ z : ℝ) (n : ℕ) : ℝ :=
  (Matrix.trace (A*((Ring.inverse (affinePairEnd H ξ z)^n) B))).re

private theorem trace_pair_conj_invariant (U : unitary (@AffinePairMat ι)) (X : @AffinePairMat ι) :
    Matrix.trace (conjStarAlgAut ℂ _ U X)=Matrix.trace X := by
  rw [conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]

/-- No fixed frame is assumed as u,v vary. At each actual positive
Hermitian load, the exact source w_{ij} is computed in that load's
spectral frame, including multiplicities and all off-diagonal terms. -/
theorem affine_pair_work_actual_frame (H A B : @AffinePairMat ι) (D : H.PosDef)
    (ξ z : ℝ) (Q : ξ∈Icc (0:ℝ) 1) (Z : 0≤z) (n : ℕ) :
    let Y := D.isHermitian
    let C := conjStarAlgAut ℂ (@AffinePairMat ι) Y.eigenvectorUnitary
    affinePairWork H A B ξ z n =
      ∑ i, ∑ j,((C.symm A) i j*(C.symm B) j i).re*
        (((mix ξ (Y.eigenvalues i) (Y.eigenvalues j)+z)⁻¹)^n) := by
  intro Y C
  let L : @AffinePairMat ι := Matrix.diagonal (fun i=>(Y.eigenvalues i:ℂ))
  let S := Ring.inverse (affinePairEnd H ξ z)
  let T := Ring.inverse (affinePairEnd L ξ z)
  have H₁ (X : @AffinePairMat ι) : S (C X)=C (T X) := by
    have J : S (C X)=C (T (C.symm (C X))) :=
      affine_pair_inverse_posDef_conjugation H D ξ z Q Z (C X)
    rw [C.symm_apply_apply] at J
    exact J
  have Hn (k : ℕ) (X : @AffinePairMat ι) : (S^k) (C X)=C ((T^k) X) := by
    induction k generalizing X with
    | zero => rfl
    | succ k hk =>
      rw [pow_succ,pow_succ]
      change (S^k) (S (C X))=C ((T^k) (T X))
      rw [H₁,hk]
  have E (k : ℕ) (X : @AffinePairMat ι) (i j : ι) :
      (T^k) X i j=(((↑(mix ξ (Y.eigenvalues j) (Y.eigenvalues i)+z:ℝ):ℂ))⁻¹)^k*X i j := by
    induction k generalizing X with
    | zero => simp
    | succ k hk =>
      rw [pow_succ,pow_succ]
      change (T^k) (T X) i j=_ 
      rw [hk,affine_pair_inverse_apply_diagonal _ (fun i=>D.eigenvalues_pos i) ξ z Q Z,
        mul_assoc]
  have BC : (S^n) B=C ((T^n) (C.symm B)) := by simpa only [C.apply_symm_apply] using Hn n (C.symm B)
  have W : A*((S^n) B)=C (C.symm A * ((T^n) (C.symm B))) := by
    rw [map_mul,C.apply_symm_apply,BC]
  unfold affinePairWork
  rw [show Ring.inverse (affinePairEnd H ξ z)=S by rfl,W,trace_pair_conj_invariant]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [E,←Complex.ofReal_inv,←Complex.ofReal_pow]
  let r := (mix ξ (Y.eigenvalues i) (Y.eigenvalues j)+z)⁻¹ ^ n
  let a := (C.symm A) i j
  let b := (C.symm B) j i
  change (a*((r:ℂ)*b)).re=(a*b).re*r
  have V : a*((r:ℂ)*b)=(a*b)*(r:ℂ) := by ring
  simp [V,Complex.mul_re]

/-- The exact loaded resolvent is continuous at every admissible
positive matrix and parameter, including coincident eigenvalues. -/
theorem continuousAt_affine_pair_work (A B : @AffinePairMat ι) (n : ℕ)
    (p : (@AffinePairMat ι)×ℝ×ℝ) (H : p.1.PosDef) (Q : p.2.1∈Icc (0:ℝ) 1) (Z : 0≤p.2.2) :
    ContinuousAt (fun y : (@AffinePairMat ι)×ℝ×ℝ=>affinePairWork y.1 A B y.2.1 y.2.2 n) p := by
  let f := fun y : (@AffinePairMat ι)×ℝ×ℝ=>affinePairEnd y.1 y.2.1 y.2.2
  have C : Continuous f := by
    have L : Continuous (fun y : (@AffinePairMat ι)×ℝ×ℝ=>mulLeftRight ℂ _ 1 y.1) :=
      ((mulLeftRight ℂ (@AffinePairMat ι)) 1).continuous.comp continuous_fst
    have R : Continuous (fun y : (@AffinePairMat ι)×ℝ×ℝ=>mulLeftRight ℂ _ y.1 1) :=
      ((mulLeftRight ℂ (@AffinePairMat ι)).continuous.comp continuous_fst).clm_apply continuous_const
    have P : Continuous (fun y : (@AffinePairMat ι)×ℝ×ℝ=>((1-y.2.1:ℝ):ℂ)) := by fun_prop
    have Q : Continuous (fun y : (@AffinePairMat ι)×ℝ×ℝ=>(y.2.1:ℂ)) := by fun_prop
    have Z : Continuous (fun y : (@AffinePairMat ι)×ℝ×ℝ=>(y.2.2:ℂ)) := by fun_prop
    exact ((P.smul L).add (Q.smul R)).add (Z.smul continuous_const)
  obtain ⟨u,hu⟩ := affine_pair_end_posDef_isUnit p.1 H p.2.1 p.2.2 Q Z
  have CU : ContinuousAt Ring.inverse (f p) := by
    change ContinuousAt Ring.inverse (affinePairEnd p.1 p.2.1 p.2.2)
    rw [←hu]
    exact NormedRing.inverse_continuousAt (R:=(@AffinePairMat ι →L[ℂ] @AffinePairMat ι)) u
  have T := (CU.comp C.continuousAt).pow n
  have E := T.clm_apply (show ContinuousAt (fun _ : (@AffinePairMat ι)×ℝ×ℝ=>B) p from continuousAt_const)
  have F := (show ContinuousAt (fun _ : (@AffinePairMat ι)×ℝ×ℝ=>A) p from continuousAt_const).mul E
  let CL := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  exact Complex.continuous_re.continuousAt.comp (CL.continuous.continuousAt.comp F)

#print axioms affine_pair_work_actual_frame
#print axioms continuousAt_affine_pair_work
end
end SAQG.Full.Dynamics
