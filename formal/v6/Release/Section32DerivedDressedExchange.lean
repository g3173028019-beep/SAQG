import Release.Section32ActualResidualAction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The original tested kinetic and source matrices really are the
derivatives of the same residual-modified action. We can therefore use
the ordered inverse identity without assuming the desired dressing. -/
namespace SAQG.Release.Section32
open SAQG.Release Matrix Finset
open scoped ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def physicalTestHessian (I₀ : V→ℝ) (axis : ι→V) (q : V) : Matrix ι ι ℝ :=
  Matrix.of fun i j=>residualJet [axis i,axis j] I₀ q

def physicalTestCubic (I₀ : V→ℝ) (axis : ι→V) (q a c : V) : ι→ℝ :=
  fun i=>residualJet [a,c,axis i] I₀ q

private theorem test_matrix_B_pair (H B : Matrix ι ι ℝ) (i j : ι) :
    metricKernelPair B (H i) (H j)=(H*B*Hᵀ) i j := by
  rw [mul_assoc]
  unfold metricKernelPair
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _=>Finset.sum_congr rfl (fun l _=>by ring))

private theorem test_matrix_B_source (H B : Matrix ι ι ℝ) (i : ι) (v : ι→ℝ) :
    metricKernelPair B (H i) v=((H*B) *ᵥ v) i := by
  rw [←mulVec_mulVec]
  unfold metricKernelPair
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _=>Finset.sum_congr rfl (fun l _=>by ring))

theorem original_actual_ricci_derives_hessian_and_source
    (I₀ : V→ℝ) (axis : ι→V) (B : V→ι→ι→ℝ) (I : ContDiff ℝ ∞ I₀)
    (KB : ∀ i j,ContDiff ℝ ∞ (fun q=>B q i j)) (q a c : V)
    (z : ∀ i,residualCoordinate I₀ axis i q=0)
    (sym : ∀ i j,B q i j=B q j i)
    (Hsym : (physicalTestHessian I₀ axis q)ᵀ=physicalTestHessian I₀ axis q)
    (za : ∀ i,residualPartial a (residualCoordinate I₀ axis i) q=0)
    (zc : ∀ i,residualPartial c (residualCoordinate I₀ axis i) q=0) :
    let H := physicalTestHessian I₀ axis q
    let Bq : Matrix ι ι ℝ := B q
    let V₀ := physicalTestCubic I₀ axis q a c
    physicalTestHessian (actualRicciAction I₀ axis B) axis q=ricciHessian H Bq ∧
    physicalTestCubic (actualRicciAction I₀ axis B) axis q a c=rightDressing (A:=Matrix ι ι ℝ) H Bq *ᵥ V₀ := by
  intro H Bq V₀
  constructor
  · ext i j
    have A := original_actual_ricci_Hessian_from_residual_action I₀ axis B I KB q (axis i) (axis j) z sym
    have E : metricKernelPair (B q) (residualValueJet I₀ axis [axis i] q)
        (residualValueJet I₀ axis [axis j] q)=(H*Bq*H) i j := by
      change metricKernelPair Bq (H i) (H j)=_
      exact (test_matrix_B_pair H Bq i j).trans (congrArg (fun Z=> (H*Bq*Z) i j) Hsym)
    rw [E] at A
    change residualJet [axis i,axis j] (actualRicciAction I₀ axis B) q=_
    unfold ricciHessian
    change _=H i j+(H*Bq*H) i j
    exact (sub_eq_iff_eq_add.mp A).trans (add_comm _ _)
  · funext i
    have A := original_actual_ricci_cubic_from_residual_action I₀ axis B I KB q a c (axis i) z sym za zc
    have E : metricKernelPair (B q) (residualValueJet I₀ axis [axis i] q)
        (residualValueJet I₀ axis [a,c] q)=((H*Bq) *ᵥ V₀) i :=
      test_matrix_B_source H Bq i V₀
    rw [E] at A
    change residualJet [a,c,axis i] (actualRicciAction I₀ axis B) q=_
    unfold rightDressing
    rw [add_mulVec,one_mulVec]
    change _=V₀ i+((H*Bq) *ᵥ V₀) i
    exact (sub_eq_iff_eq_add.mp A).trans (add_comm _ _)

theorem original_ricci_actual_tested_production_no_extra_pole
    (I₀ : V→ℝ) (axis : ι→V) (B : V→ι→ι→ℝ) (I : ContDiff ℝ ∞ I₀)
    (KB : ∀ i j,ContDiff ℝ ∞ (fun q=>B q i j)) (q a c : V)
    (z : ∀ i,residualCoordinate I₀ axis i q=0)
    (sym : ∀ i j,B q i j=B q j i)
    (Hsym : (physicalTestHessian I₀ axis q)ᵀ=physicalTestHessian I₀ axis q)
    (za : ∀ i,residualPartial a (residualCoordinate I₀ axis i) q=0)
    (zc : ∀ i,residualPartial c (residualCoordinate I₀ axis i) q=0)
    (G D : Matrix ι ι ℝ) (hG : physicalTestHessian I₀ axis q*G=1)
    (hD : D*physicalTestHessian (actualRicciAction I₀ axis B) axis q=1) :
    D *ᵥ physicalTestCubic (actualRicciAction I₀ axis B) axis q a c=
      G *ᵥ physicalTestCubic I₀ axis q a c := by
  obtain ⟨H,P⟩ := original_actual_ricci_derives_hessian_and_source I₀ axis B I KB q a c z sym Hsym za zc
  change _=ricciHessian (physicalTestHessian I₀ axis q) (B q : Matrix ι ι ℝ) at H
  rw [H] at hD
  rw [P,mulVec_mulVec,ricci_propagator_source _ _ _ _ hG hD]

theorem original_ricci_cubic_residual_remainder_inactive
    (f b g a₀ : V→ℝ) (F : ContDiff ℝ ∞ f) (B : ContDiff ℝ ∞ b)
    (G : ContDiff ℝ ∞ g) (A : ContDiff ℝ ∞ a₀)
    (q a c v : V) (f0 : f q=0) (b0 : b q=0) (g0 : g q=0)
    (fa : residualPartial a f q=0) (fc : residualPartial c f q=0)
    (ga : residualPartial a g q=0) (gc : residualPartial c g q=0) :
    residualJet [a,c,v] (fun q=>f q*(a₀ q*b q)*g q) q=0 := by
  rw [actual_on_shell_cubic_residual_product _ _ _ F (A.mul B) G q a c v f0 g0 fa fc ga gc]
  simp [b0]

theorem original_ricci_quartic_residual_remainder_inactive
    (f b g a₀ : V→ℝ) (F : ContDiff ℝ ∞ f) (B : ContDiff ℝ ∞ b)
    (G : ContDiff ℝ ∞ g) (A : ContDiff ℝ ∞ a₀)
    (q a c d e : V) (f0 : f q=0) (b0 : b q=0) (g0 : g q=0)
    (fa : residualPartial a f q=0) (fc : residualPartial c f q=0)
    (fd : residualPartial d f q=0) (fe : residualPartial e f q=0)
    (ga : residualPartial a g q=0) (gc : residualPartial c g q=0)
    (gd : residualPartial d g q=0) (ge : residualPartial e g q=0) :
    residualJet [a,c,d,e] (fun q=>f q*(a₀ q*b q)*g q) q=0 := by
  rw [actual_on_shell_quartic_residual_product _ _ _ F (A.mul B) G q a c d e f0 g0
    fa fc fd fe ga gc gd ge]
  simp [b0]

#print axioms original_actual_ricci_derives_hessian_and_source
#print axioms original_ricci_actual_tested_production_no_extra_pole
#print axioms original_ricci_cubic_residual_remainder_inactive
#print axioms original_ricci_quartic_residual_remainder_inactive
end
end SAQG.Release.Section32
