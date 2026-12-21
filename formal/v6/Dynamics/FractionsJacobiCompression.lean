import Dynamics.FractionsJacobiMeasure
import Mathlib.Analysis.Matrix.Spectrum

/-! §19: the literal principal matrix represents multiplication by
the transformed measured gap. The Rayleigh inequalities are derived
from the measured polynomial norm. In the residual law (0<t<1),
this excludes both endpoint eigenvalues, and hence zero/infinite gaps. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory Matrix
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1550000

theorem MeasuredJacobi.cutMatrix_actual_multiplication (A : MeasuredJacobi μ)
    (R : ℕ) (active : ∀ j : Fin R,A.active j.val) (i j : Fin R) :
    Integrable (fun t => t*A.p i.val t*A.p j.val t) μ ∧
    A.J.cutMatrix R i j=(∫ t,t*A.p i.val t*A.p j.val t ∂μ) := by
  classical
  let F := fun t => A.J.diagonal i.val*(A.p i.val t*A.p j.val t)
  let G := fun t => A.J.upper i.val*(A.p (i.val+1) t*A.p j.val t)
  let H := fun t => if i.val=0 then 0 else A.J.upper (i.val-1)*(A.p (i.val-1) t*A.p j.val t)
  have hF : Integrable F μ := (A.pair_integrable _ _).const_mul _
  have hG : Integrable G μ := (A.pair_integrable _ _).const_mul _
  have hH : Integrable H μ := by
    by_cases hi : i.val=0
    · simp [H,hi]
    · simpa only [H,ite_eq_right hi] using (A.pair_integrable (i.val-1) j.val).const_mul (A.J.upper (i.val-1))
  have hE : (fun t => t*A.p i.val t*A.p j.val t) =ᵐ[μ] fun t => F t+G t+H t := by
    filter_upwards [A.recurrence i.val] with t ht
    rw [ht]
    dsimp only [F,G,H]
    by_cases hi : i.val=0
    · simp only [ite_eq_left hi,add_zero]
      ring
    · simp only [ite_eq_right hi]
      ring
  refine ⟨((hF.add hG).add hH).congr hE.symm,?_⟩
  have hOr (k : ℕ) : (∫ t,A.p k t*A.p j.val t ∂μ)=if j.val=k then 1 else 0 := by
    rw [A.orthonormal]
    by_cases e : j.val=k
    · subst k
      simp [active j]
    · have hn : k≠j.val := Ne.symm e
      simp [e,hn]
  have hSum : (∫ t,F t+G t+H t ∂μ)=(∫ t,F t ∂μ)+(∫ t,G t ∂μ)+(∫ t,H t ∂μ) := by
    have h := integral_add (hF.add hG) hH
    simp only [Pi.add_apply] at h
    rw [h,integral_add hF hG]
  rw [integral_congr_ae hE,hSum]
  unfold F G H
  rw [integral_const_mul,integral_const_mul,hOr,hOr]
  unfold JacobiCoefficients.cutMatrix
  by_cases hi : i.val=0
  · have hn : j.val+1≠i.val := by omega
    simp only [ite_eq_left hi,integral_zero,add_zero]
    by_cases he : j.val=i.val
    · have hh : j.val≠i.val+1 := by omega
      simp only [ite_eq_left he,ite_eq_right hh,mul_one,mul_zero,add_zero]
    · rw [ite_eq_right he,ite_eq_right he,mul_zero,zero_add]
      by_cases hu : j.val=i.val+1
      · simp only [ite_eq_left hu,mul_one]
      · simp only [ite_eq_right hu,ite_eq_right hn,mul_zero]
  · simp only [ite_eq_right hi,integral_const_mul,hOr]
    by_cases he : j.val=i.val
    · have hn : j.val≠i.val+1 := by omega
      have hh : j.val≠i.val-1 := by omega
      simp only [ite_eq_left he,ite_eq_right hn,ite_eq_right hh,mul_one,mul_zero,add_zero]
    · rw [ite_eq_right he,ite_eq_right he,mul_zero,zero_add]
      by_cases hu : j.val=i.val+1
      · have hv : j.val≠i.val-1 := by omega
        simp only [ite_eq_left hu,ite_eq_right hv,mul_one,mul_zero,add_zero]
      · rw [ite_eq_right hu,ite_eq_right hu,mul_zero,zero_add]
        by_cases ht : j.val+1=i.val
        · have hp : j.val=i.val-1 := by omega
          rw [ite_eq_left ht,ite_eq_left hp,hp,mul_one]
        · have hr : j.val≠i.val-1 := by omega
          simp only [ite_eq_right ht,ite_eq_right hr,mul_zero]

private theorem integral_finite_polynomial_square
    {I : Type} [Fintype I] (μ : Measure ℝ) (p : I→ℝ→ℝ) (u : I→ℝ) (W : ℝ→ℝ)
    (h : ∀ i j,Integrable (fun t => W t*p i t*p j t) μ) :
    (∫ t,W t*(∑ i,u i*p i t)^2 ∂μ)=
      ∑ i,∑ j,(u i*u j)*(∫ t,W t*p i t*p j t ∂μ) := by
  classical
  have hp (t : ℝ) : W t*(∑ i,u i*p i t)^2=
      ∑ i,∑ j,(u i*u j)*(W t*p i t*p j t) := by
    rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hp]
  have hI (i : I) : Integrable (fun t => ∑ j,(u i*u j)*(W t*p i t*p j t)) μ :=
    integrable_finsetSum _ (fun j _ => (h i j).const_mul _)
  rw [integral_finsetSum _ (fun i _ => hI i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (h i j).const_mul (u i*u j))]
  apply Finset.sum_congr rfl
  intro j _
  exact integral_const_mul _ _

theorem MeasuredJacobi.cutMatrix_rayleigh_actual (A : MeasuredJacobi μ)
    (strictSupport : ∀ᵐ t ∂μ,t∈Ioo (0:ℝ) 1)
    (R : ℕ) (active : ∀ j : Fin R,A.active j.val) (u : Fin R→ℝ) (hu : u≠0) :
    0<dotProduct u (A.J.cutMatrix R *ᵥ u) ∧
      dotProduct u (A.J.cutMatrix R *ᵥ u)<dotProduct u u := by
  classical
  let P := fun t : ℝ => ∑ i : Fin R,u i*A.p i.val t
  have hT (i j : Fin R) := A.cutMatrix_actual_multiplication R active i j
  have hFormInt : Integrable (fun t => t*(P t)^2) μ := by
    have e : (fun t => t*(P t)^2)=(fun t => ∑ i : Fin R,∑ j : Fin R,
        (u i*u j)*(t*A.p i.val t*A.p j.val t)) := by
      funext t
      unfold P
      rw [pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [e]
    exact integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => (hT i j).1.const_mul _))
  have hNormInt : Integrable (fun t => (P t)^2) μ := by
    have e : (fun t => (P t)^2)=(fun t => ∑ i : Fin R,∑ j : Fin R,
        (u i*u j)*(A.p i.val t*A.p j.val t)) := by
      funext t
      unfold P
      rw [pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [e]
    exact integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => (A.pair_integrable _ _).const_mul _))
  have hForm : (∫ t,t*(P t)^2 ∂μ)=dotProduct u (A.J.cutMatrix R *ᵥ u) := by
    rw [show (∫ t,t*(P t)^2 ∂μ)=
      ∑ i : Fin R,∑ j : Fin R,(u i*u j)*(∫ t,t*A.p i.val t*A.p j.val t ∂μ) from
      integral_finite_polynomial_square μ (fun i : Fin R => A.p i.val) u id (fun i j => (hT i j).1)]
    unfold Matrix.mulVec dotProduct
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [←(hT i j).2]
    ring
  have hOr (i j : Fin R) : (∫ t,A.p i.val t*A.p j.val t ∂μ)=if j=i then 1 else 0 := by
    rw [A.orthonormal]
    by_cases h : j=i
    · subst j
      simp [active i]
    · have he : i.val≠j.val := fun e => h (Fin.ext e.symm)
      simp [h,he]
  have hNorm : (∫ t,(P t)^2 ∂μ)=dotProduct u u := by
    have E := integral_finite_polynomial_square μ (fun i : Fin R => A.p i.val) u
      (fun _ => (1:ℝ)) (fun i j => by simpa only [one_mul] using A.pair_integrable i.val j.val)
    simp only [one_mul] at E
    unfold P
    rw [E]
    simp_rw [hOr]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_ite]
  have hPos : 0<dotProduct u u := by
    unfold dotProduct
    obtain ⟨i,hi⟩ : ∃ i,u i≠0 := by
      by_contra hn
      push Not at hn
      exact hu (funext hn)
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩
  have hBase : 0<(∫ t,(P t)^2 ∂μ) := hNorm.symm ▸ hPos
  have hAux (W : ℝ→ℝ) (hW : ∀ᵐ t ∂μ,0<W t)
      (hi : Integrable (fun t => W t*(P t)^2) μ) : 0<∫ t,W t*(P t)^2 ∂μ := by
    have hn : 0≤ᵐ[μ] (fun t => W t*(P t)^2) :=
      hW.mono (fun t ht => mul_nonneg ht.le (sq_nonneg _))
    have hpos := integral_nonneg_of_ae hn
    by_contra hneg
    have he : (∫ t,W t*(P t)^2 ∂μ)=0 := le_antisymm (le_of_not_gt hneg) hpos
    have he' := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he
    have hf : (fun t => (P t)^2)=ᵐ[μ] (0:ℝ→ℝ) := by
      filter_upwards [hW,he'] with t ht he
      exact (mul_eq_zero.mp he).resolve_left ht.ne'
    have hc := integral_congr_ae hf
    simp only [Pi.zero_apply,integral_zero] at hc
    exact hBase.ne' hc
  have h1 : 0<∫ t,t*(P t)^2 ∂μ := hAux id (strictSupport.mono (fun _ ht => ht.1)) hFormInt
  have eSub : (fun t => (1-t)*(P t)^2)=(fun t => (P t)^2-t*(P t)^2) := by funext t; ring
  have h2 : 0<∫ t,(1-t)*(P t)^2 ∂μ :=
    hAux (fun t => 1-t) (strictSupport.mono (fun _ ht => sub_pos.mpr ht.2))
      (eSub.symm ▸ hNormInt.sub hFormInt)
  rw [eSub,integral_sub hNormInt hFormInt,hNorm,hForm,sub_pos] at h2
  exact ⟨hForm ▸ h1,h2⟩

#print axioms MeasuredJacobi.cutMatrix_actual_multiplication
#print axioms MeasuredJacobi.cutMatrix_rayleigh_actual
end
end SAQG.Full.Dynamics.Fractions
