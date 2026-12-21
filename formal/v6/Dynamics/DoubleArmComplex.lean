import Dynamics.DoubleArmKinetic
import Mathlib.Basic.Complex.BigOperators

/-! The original ordered exchange over arbitrary complex Schwinger
superpositions, obtained by complexification of the same real
magnetic basis, with no real-vector restriction on the state. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm

abbrev ComplexState (N : ℕ) := Fin (N+1) → ℂ

def complexLoad (A : RealLoad N) : Matrix (Fin (N+1)) (Fin (N+1)) ℂ :=
  fun i j => (A i j : ℂ)

def complexEnergy (A : RealLoad N) (v : ComplexState N) : ℂ :=
  (fun i => star (v i)) ⬝ᵥ (complexLoad A *ᵥ v)

def complexNormSq (v : ComplexState N) : ℝ :=
  ∑ i, Complex.normSq (v i)

private theorem complex_mulVec_re (A : RealLoad N) (v : ComplexState N) (i : Fin (N+1)) :
    ((complexLoad A *ᵥ v) i).re = (A *ᵥ (fun j => (v j).re)) i := by
  simp only [Matrix.mulVec,dotProduct,complexLoad,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private theorem complex_mulVec_im (A : RealLoad N) (v : ComplexState N) (i : Fin (N+1)) :
    ((complexLoad A *ᵥ v) i).im = (A *ᵥ (fun j => (v j).im)) i := by
  simp only [Matrix.mulVec,dotProduct,complexLoad,Complex.im_sum,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

theorem complex_energy_real_parts (A : RealLoad N) (v : ComplexState N) :
    (complexEnergy A v).re = energy A (fun i => (v i).re) + energy A (fun i => (v i).im) := by
  unfold complexEnergy energy dotProduct
  rw [Complex.re_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    complex_mulVec_re,complex_mulVec_im]
  ring

theorem complex_energy_im_vanishes (A : RealLoad N) (hA : Aᵀ=A) (v : ComplexState N) :
    (complexEnergy A v).im=0 := by
  unfold complexEnergy dotProduct
  rw [Complex.im_sum]
  have hi (i : Fin (N+1)) :
    (star (v i)*(complexLoad A *ᵥ v) i).im =
      (v i).re*(A *ᵥ (fun j => (v j).im)) i-(v i).im*(A *ᵥ (fun j => (v j).re)) i := by
    rw [Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      complex_mulVec_re,complex_mulVec_im]
    ring
  simp_rw [hi]
  rw [Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  simpa only [hA,dotProduct] using
    Matrix.dotProduct_transpose_mulVec A (fun j => (v j).re) (fun j => (v j).im)

theorem complex_norm_parts (v : ComplexState N) :
    complexNormSq v = normSq (fun i => (v i).re) + normSq (fun i => (v i).im) := by
  unfold complexNormSq normSq dotProduct
  rw [← Finset.sum_add_distrib]
  simp only [Complex.normSq_apply]

theorem actual_normalized_casimir_complex (N : ℕ) (hN : 0<N) (v : ComplexState N) :
    complexNormSq (complexLoad (normalizedSpinOne N) *ᵥ v)+
      complexNormSq (complexLoad (normalizedSpinThree N) *ᵥ v)≤complexNormSq v := by
  simp only [complex_norm_parts]
  have reForm (A : RealLoad N) :
      (fun i => ((complexLoad A *ᵥ v) i).re)=A *ᵥ (fun i => (v i).re) :=
    funext (complex_mulVec_re A v)
  have imForm (A : RealLoad N) :
      (fun i => ((complexLoad A *ᵥ v) i).im)=A *ᵥ (fun i => (v i).im) :=
    funext (complex_mulVec_im A v)
  rw [reForm,reForm,imForm,imForm]
  linarith [actual_normalized_casimir_bound N hN (fun i => (v i).re),
    actual_normalized_casimir_bound N hN (fun i => (v i).im)]

theorem actual_ordered_guide_operator_complex (P : GuideSupport) (N : ℕ) (M X a b d : ℝ)
    (hN : 0<N) (hM : 0<M) (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) (v : ComplexState N) :
    let X₁ := normalizedSpinOne N
    let F := physicalArmWorkMatrix P N M X a b
    let F₀ := measuredNormalF P M X a b
    let Q := complexEnergy (X₁*F*X₁) v
    Q.im=0 ∧ 0≤Q.re ∧ Q.re≤F₀*complexNormSq v := by
  intro X₁ F F₀ Q
  have hXsym : X₁ᵀ=X₁ := by simp [X₁,normalizedSpinOne,spinOne_symmetric]
  have hFsym : Fᵀ=F := by simp [F,physicalArmWorkMatrix]
  have hAs : (X₁*F*X₁)ᵀ=X₁*F*X₁ := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,hXsym,hFsym,Matrix.mul_assoc]
  have hRe := actual_ordered_guide_operator_reserve P N M X a b d hN hM hX ha hb hd hg
    (fun i => (v i).re)
  have hIm := actual_ordered_guide_operator_reserve P N M X a b d hN hM hX ha hb hd hg
    (fun i => (v i).im)
  refine ⟨complex_energy_im_vanishes _ hAs v,?_⟩
  unfold Q
  rw [complex_energy_real_parts,complex_norm_parts,mul_add]
  exact ⟨add_nonneg hRe.1 hIm.1,add_le_add hRe.2 hIm.2⟩

#print axioms actual_normalized_casimir_complex
#print axioms actual_ordered_guide_operator_complex
end SAQG.Full.Dynamics.DoubleArm
