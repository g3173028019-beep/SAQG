import Dynamics.DoubleArmComplex
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! The full complex-valued frozen contact completion of §22 with
the original W†W=F_p, without requiring a real matrix for W. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

private theorem complexLoad_mul (A B : RealLoad N) :
    complexLoad (A*B)=complexLoad A*complexLoad B := by
  exact Matrix.map_mul (L:=A) (M:=B) (f:=Complex.ofRealHom)

private theorem complexLoad_adjoint (A : RealLoad N) (hA : Aᵀ=A) :
    (complexLoad A)ᴴ=complexLoad A := by
  ext i j
  simp only [Matrix.conjTranspose_apply,complexLoad,Complex.star_def,Complex.conj_ofReal]
  exact congrArg (fun x : ℝ => (x:ℂ)) (congrFun (congrFun hA i) j)

private theorem adjoint_dot (W : Matrix κ ι ℂ) (u : ι→ℂ) (v : κ→ℂ) :
    star (W *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Wᴴ *ᵥ v) := by
  rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec]

def complexSquaredAmplitude (v : κ→ℂ) : ℝ := (star v ⬝ᵥ v).re

private theorem squaredAmplitude_nonnegative (v : κ→ℂ) : 0≤complexSquaredAmplitude v := by
  unfold complexSquaredAmplitude dotProduct
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  change 0≤(star (v i)*(v i)).re
  rw [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem squaredAmplitude_eq_normSq (v : ComplexState N) :
    complexSquaredAmplitude v=complexNormSq v := by
  unfold complexSquaredAmplitude complexNormSq dotProduct
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (star (v i)*(v i)).re=Complex.normSq (v i)
  rw [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,neg_mul,
    sub_neg_eq_add,Complex.normSq_apply]

private theorem squaredAmplitude_add (r t : κ→ℂ) :
    complexSquaredAmplitude (r+t)=complexSquaredAmplitude r+2*(star r ⬝ᵥ t).re+complexSquaredAmplitude t := by
  unfold complexSquaredAmplitude
  rw [star_add,add_dotProduct,dotProduct_add,dotProduct_add,Complex.add_re,
    Complex.add_re,Complex.add_re,star_dotProduct t r,Complex.star_def,Complex.conj_re]
  ring

theorem actual_shared_kinetic_complex_positive_and_expands
    (P : GuideSupport) (N : ℕ) (M X a b d : ℝ)
    (hN : 0<N) (hM : 0<M) (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) (W : Matrix κ (Fin (N+1)) ℂ)
    (hW : Wᴴ*W=complexLoad (physicalArmWorkMatrix P N M X a b))
    (r : κ→ℂ) (h : ComplexState N) :
    let S := normalizedSpinOne N
    let F := physicalArmWorkMatrix P N M X a b
    let F₀ := measuredNormalF P M X a b
    let t := W *ᵥ (complexLoad S *ᵥ h)
    let q := complexSquaredAmplitude (r+t)+(F₀*complexNormSq h-(complexEnergy (S*F*S) h).re)
    0≤q ∧ q = complexSquaredAmplitude r+2*(star r ⬝ᵥ t).re+F₀*complexNormSq h := by
  intro S F F₀ t q
  let Sc := complexLoad S
  let u := Sc *ᵥ h
  have hS : Sᵀ=S := by simp [S,normalizedSpinOne,spinOne_symmetric]
  have hSc : Scᴴ=Sc := complexLoad_adjoint S hS
  have hOrd := (actual_ordered_guide_operator_complex P N M X a b d hN hM hX ha hb hd hg h).2.2
  have hT : complexSquaredAmplitude t=(complexEnergy (S*F*S) h).re := by
    unfold complexSquaredAmplitude
    apply congrArg Complex.re
    unfold complexEnergy
    calc
      star t ⬝ᵥ t = star u ⬝ᵥ (Wᴴ *ᵥ (W *ᵥ u)) := adjoint_dot W u (W *ᵥ u)
      _ = star u ⬝ᵥ (complexLoad F *ᵥ u) := by rw [Matrix.mulVec_mulVec,hW]
      _ = star h ⬝ᵥ (Sc *ᵥ (complexLoad F *ᵥ u)) := by
        simpa only [hSc] using adjoint_dot Sc h (complexLoad F *ᵥ u)
      _ = _ := by
        unfold u Sc
        rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,complexLoad_mul,complexLoad_mul]
        have e : star h = (fun i => star (h i)) := by funext i; rfl
        rw [e]
  unfold q
  refine ⟨add_nonneg (squaredAmplitude_nonnegative _) (sub_nonneg.2 hOrd),?_⟩
  rw [squaredAmplitude_add,hT]
  ring

#print axioms actual_shared_kinetic_complex_positive_and_expands
end SAQG.Full.Dynamics.DoubleArm
