import Dynamics.FractionsJacobiCompression

/-! §19's support sampling weights are the squares of the constant-
polynomial coordinates of true eigenvectors, not a second fitted
distribution. The denominator inverse is the actual matrix inverse. -/
namespace SAQG.Full.Dynamics.Fractions
open Set MeasureTheory Matrix Unitary
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1450000

theorem JacobiCoefficients.cutMatrix_hermitian (J : JacobiCoefficients) (R : ℕ) :
    (J.cutMatrix R).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact J.cutMatrix_symmetric R

def jacobiNodes (J : JacobiCoefficients) (R : ℕ) : Fin R→ℝ :=
  (J.cutMatrix_hermitian R).eigenvalues

def jacobiWeights (J : JacobiCoefficients) (R : ℕ) (hR : 0<R) : Fin R→ℝ :=
  fun i =>
    ((J.cutMatrix_hermitian R).eigenvectorUnitary ⟨0,hR⟩ i)^2

theorem jacobiWeight_nonnegative (J : JacobiCoefficients) (R : ℕ) (hR : 0<R) (i : Fin R) :
    0≤jacobiWeights J R hR i := sq_nonneg _

theorem jacobi_compressedMoment_spectral
    (J : JacobiCoefficients) (R : ℕ) (hR : 0<R) (n : ℕ) :
    compressedMoment J R hR n=
      ∑ i : Fin R,jacobiWeights J R hR i*(jacobiNodes J R i)^n := by
  classical
  let T := J.cutMatrix R
  let U := (J.cutMatrix_hermitian R).eigenvectorUnitary
  let i₀ : Fin R := ⟨0,hR⟩
  have hu : firstBasis R=Pi.single i₀ 1 := by
    funext i
    by_cases hi : i=i₀
    · subst i
      simp [firstBasis,i₀]
    · have hh : i.val≠0 := fun e => hi (Fin.ext e)
      simp [firstBasis,Pi.single_eq_of_ne hi,hh]
  have hT : T=conjStarAlgAut ℝ _ U (diagonal (jacobiNodes J R)) :=
    (J.cutMatrix_hermitian R).spectral_theorem
  have hp : T^n=(U : Matrix (Fin R) (Fin R) ℝ)*
      diagonal (fun i => (jacobiNodes J R i)^n)*star (U : Matrix (Fin R) (Fin R) ℝ) := by
    have he : (jacobiNodes J R)^n=(fun i => (jacobiNodes J R i)^n) := by
      funext i
      simp only [Pi.pow_apply]
    rw [hT,←map_pow (conjStarAlgAut ℝ (Matrix (Fin R) (Fin R) ℝ) U),Matrix.diagonal_pow,he,conjStarAlgAut_apply]
  change (T^n *ᵥ firstBasis R) i₀=_
  rw [hu,Matrix.mulVec_single_one,hp]
  change (((U : Matrix (Fin R) (Fin R) ℝ)*
      diagonal (fun i => (jacobiNodes J R i)^n))*star (U : Matrix (Fin R) (Fin R) ℝ)) i₀ i₀=_
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal,Matrix.star_apply,star_trivial]
  unfold jacobiWeights
  ring

theorem jacobiWeights_sum (J : JacobiCoefficients) (R : ℕ) (hR : 0<R) :
    (∑ i : Fin R,jacobiWeights J R hR i)=1 := by
  have he := jacobi_compressedMoment_spectral J R hR 0
  have h0 : compressedMoment J R hR 0=1 := by simp [compressedMoment,firstBasis]
  rw [h0] at he
  simpa only [pow_zero,mul_one] using he.symm

theorem MeasuredJacobi.jacobiNode_strict (A : MeasuredJacobi μ)
    (strictSupport : ∀ᵐ t ∂μ,t∈Ioo (0:ℝ) 1)
    (R : ℕ) (active : ∀ j : Fin R,A.active j.val) (i : Fin R) :
    jacobiNodes A.J R i∈Ioo (0:ℝ) 1 := by
  let T := A.J.cutMatrix R
  let H := A.J.cutMatrix_hermitian R
  let u : Fin R→ℝ := H.eigenvectorBasis i
  have hu : u≠0 := by
    intro h
    have e : H.eigenvectorBasis i=0 := PiLp.ext fun j => congrFun h j
    exact (H.eigenvectorBasis.toBasis.ne_zero i) e
  have hR := A.cutMatrix_rayleigh_actual strictSupport R active u hu
  have he : (T *ᵥ u)=(jacobiNodes A.J R i) • u := H.mulVec_eigenvectorBasis i
  change 0<dotProduct u (T *ᵥ u) ∧ dotProduct u (T *ᵥ u)<dotProduct u u at hR
  rw [he,dotProduct_smul,smul_eq_mul] at hR
  have hpos : 0<dotProduct u u := hR.1.trans hR.2
  refine ⟨((mul_pos_iff.mp hR.1).resolve_right (fun hh => (not_lt_of_ge hpos.le) hh.2)).1,?_⟩
  apply (mul_lt_mul_iff_left₀ hpos).mp
  simpa only [one_mul] using hR.2

def jacobiGap (J : JacobiCoefficients) (R : ℕ) (D cStar : ℝ) (i : Fin R) : ℝ :=
  D/(jacobiNodes J R i)-cStar

theorem MeasuredJacobi.jacobiGap_strict_above_atom (A : MeasuredJacobi μ)
    (h : ∀ᵐ t ∂μ,t∈Ioo (0:ℝ) 1) (R : ℕ) (active : ∀ j : Fin R,A.active j.val)
    (i : Fin R) (y₀ cStar : ℝ) (hD : 0<y₀+cStar) :
    y₀<jacobiGap A.J R (y₀+cStar) cStar i := by
  have hl := A.jacobiNode_strict h R active i
  unfold jacobiGap
  apply (lt_sub_iff_add_lt).2
  exact (lt_div_iff₀ hl.1).2 (mul_lt_of_lt_one_right hD hl.2)

theorem MeasuredJacobi.actual_gap_matrix_eigen
    (A : MeasuredJacobi μ) (strictSupport : ∀ᵐ t ∂μ,t∈Ioo (0:ℝ) 1)
    (R : ℕ) (active : ∀ j : Fin R,A.active j.val) (i : Fin R) (D cStar : ℝ) :
    let T := A.J.cutMatrix R
    let u : Fin R→ℝ := (A.J.cutMatrix_hermitian R).eigenvectorBasis i
    ((D • T⁻¹-cStar • (1:Matrix (Fin R) (Fin R) ℝ)) *ᵥ u)=
      (jacobiGap A.J R D cStar i) • u := by
  classical
  intro T u
  let H := A.J.cutMatrix_hermitian R
  have hdet : IsUnit T.det := isUnit_iff_ne_zero.mpr (by
    change (A.J.cutMatrix R).det≠0
    rw [H.det_eq_prod_eigenvalues]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => (A.jacobiNode_strict strictSupport R active j).1.ne'))
  have he : (T *ᵥ u)=(jacobiNodes A.J R i) • u := H.mulVec_eigenvectorBasis i
  have hn := (A.jacobiNode_strict strictSupport R active i).1.ne'
  have hInv : (T⁻¹ *ᵥ u)=(jacobiNodes A.J R i)⁻¹ • u := by
    have hh := congrArg (fun v : Fin R→ℝ => T⁻¹ *ᵥ v) he
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hdet,Matrix.one_mulVec,Matrix.mulVec_smul] at hh
    calc
      _=(jacobiNodes A.J R i)⁻¹ • ((jacobiNodes A.J R i) • (T⁻¹ *ᵥ u)) := by
        rw [smul_smul,inv_mul_cancel₀ hn,one_smul]
      _=_ := congrArg (fun v : Fin R→ℝ => (jacobiNodes A.J R i)⁻¹ • v) hh.symm
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hInv,smul_smul]
  rw [←sub_smul]
  rfl

#print axioms JacobiCoefficients.cutMatrix_hermitian
#print axioms jacobi_compressedMoment_spectral
#print axioms jacobiWeight_nonnegative
#print axioms jacobiWeights_sum
#print axioms MeasuredJacobi.jacobiNode_strict
#print axioms MeasuredJacobi.jacobiGap_strict_above_atom
#print axioms MeasuredJacobi.actual_gap_matrix_eigen
end
end SAQG.Full.Dynamics.Fractions
