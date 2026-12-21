import Release.Section32DerivedDressedExchange
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The tested on-shell connected tree of rev:cancel, using the three
contact terms and the three exchange channels of the same actual action.
Gauge-fixed inverses are on the tested open-leg space. No simultaneous
diagonalization of the Hessian and the residual kernel is used. -/
namespace SAQG.Release.Section32
open SAQG.Release Matrix
open scoped ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem actual_test_hessian_transpose
    (I : V→ℝ) (smooth : ContDiff ℝ ∞ I) (axis : ι→V) (q : V) :
    (physicalTestHessian I axis q)ᵀ=physicalTestHessian I axis q := by
  have S : IsSymmSndFDerivAt ℝ I q := smooth.contDiffAt.isSymmSndFDerivAt (by simp)
  have CD : ContDiff ℝ ∞ (fderiv ℝ I) := smooth.fderiv_right (by simp)
  have D : DifferentiableAt ℝ (fderiv ℝ I) q := (CD.differentiable (by simp)) q
  have read (a b : V) :
      residualJet [a,b] I q=fderiv ℝ (fderiv ℝ I) q a b := by
    change fderiv ℝ (fun x=>fderiv ℝ I x b) q a=_
    rw [fderiv_clm_apply D (differentiableAt_const b)]
    simp
  ext i j
  change residualJet [axis j,axis i] I q=residualJet [axis i,axis j] I q
  rw [read,read]
  exact S (axis j) (axis i)

omit [DecidableEq ι] in
private theorem pair_dot (A : Matrix ι ι ℝ) (u v : ι→ℝ) :
    metricKernelPair A u v=u ⬝ᵥ (A *ᵥ v) := by
  unfold metricKernelPair
  rw [dot_mulVec_eq_sum_sum, Finset.sum_comm]

omit [DecidableEq ι] in
private theorem pair_transport (A R : Matrix ι ι ℝ) (u v : ι→ℝ) :
    metricKernelPair A (R *ᵥ u) (R *ᵥ v)=metricKernelPair (Rᵀ*A*R) u v := by
  rw [pair_dot,pair_dot]
  calc
    (R *ᵥ u) ⬝ᵥ (A *ᵥ R *ᵥ v) =
        u ⬝ᵥ (Rᵀ *ᵥ A *ᵥ R *ᵥ v) := by
      rw [dotProduct_comm (R *ᵥ u)]
      exact (Matrix.dotProduct_transpose_mulVec R u _).symm
    _ = _ := by rw [mulVec_mulVec,mulVec_mulVec,mul_assoc]

omit [DecidableEq ι] in
private theorem pair_add (A B : Matrix ι ι ℝ) (u v : ι→ℝ) :
    metricKernelPair (A+B) u v=metricKernelPair A u v+metricKernelPair B u v := by
  rw [pair_dot,pair_dot,pair_dot,add_mulVec,dotProduct_add]

def actualTestedExchange (I : V→ℝ) (axis : ι→V) (D : Matrix ι ι ℝ)
    (q a c d e : V) : ℝ :=
  metricKernelPair D (physicalTestCubic I axis q a c) (physicalTestCubic I axis q d e)

def actualConnectedFourTree (I : V→ℝ) (axis : ι→V) (D : Matrix ι ι ℝ)
    (q a c d e : V) : ℝ :=
  residualJet [a,c,d,e] I q-
    (actualTestedExchange I axis D q a c d e+
      actualTestedExchange I axis D q a d c e+
      actualTestedExchange I axis D q a e c d)

theorem original_actual_one_channel_exchange_shift
    (I₀ : V→ℝ) (axis : ι→V) (B : V→ι→ι→ℝ) (I : ContDiff ℝ ∞ I₀)
    (KB : ∀ i j,ContDiff ℝ ∞ (fun q=>B q i j)) (q a c d e : V)
    (z : ∀ i,residualCoordinate I₀ axis i q=0)
    (sym : ∀ i j,B q i j=B q j i)
    (za : ∀ i,residualPartial a (residualCoordinate I₀ axis i) q=0)
    (zc : ∀ i,residualPartial c (residualCoordinate I₀ axis i) q=0)
    (zd : ∀ i,residualPartial d (residualCoordinate I₀ axis i) q=0)
    (ze : ∀ i,residualPartial e (residualCoordinate I₀ axis i) q=0)
    (G D : Matrix ι ι ℝ) (hG : physicalTestHessian I₀ axis q*G=1)
    (hD : D*physicalTestHessian (actualRicciAction I₀ axis B) axis q=1) :
    actualTestedExchange (actualRicciAction I₀ axis B) axis D q a c d e =
      actualTestedExchange I₀ axis G q a c d e+
      metricKernelPair (B q) (residualValueJet I₀ axis [a,c] q)
        (residualValueJet I₀ axis [d,e] q) := by
  let H := physicalTestHessian I₀ axis q
  let Bq : Matrix ι ι ℝ := B q
  have Hs : Hᵀ=H := actual_test_hessian_transpose I₀ I axis q
  have Bs : Bqᵀ=Bq := by
    ext i j
    exact sym j i
  obtain ⟨A,Pa⟩ := original_actual_ricci_derives_hessian_and_source I₀ axis B I KB q a c z sym Hs za zc
  obtain ⟨_,Pb⟩ := original_actual_ricci_derives_hessian_and_source I₀ axis B I KB q d e z sym Hs zd ze
  change _=ricciHessian H Bq at A
  have R : (rightDressing H Bq)ᵀ=leftDressing H Bq := by
    unfold rightDressing leftDressing
    rw [transpose_add,transpose_one,transpose_mul,Hs,Bs]
  unfold actualTestedExchange
  rw [Pa,Pb,pair_transport]
  change metricKernelPair ((rightDressing H Bq)ᵀ*D*rightDressing H Bq) _ _ = _
  rw [R,ricci_exchange H Bq G D hG (A ▸ hD),pair_add]
  rfl

theorem original_actual_ricci_four_graviton_tree_unchanged
    (I₀ : V→ℝ) (axis : ι→V) (B : V→ι→ι→ℝ) (I : ContDiff ℝ ∞ I₀)
    (KB : ∀ i j,ContDiff ℝ ∞ (fun q=>B q i j)) (q a c d e : V)
    (z : ∀ i,residualCoordinate I₀ axis i q=0)
    (sym : ∀ i j,B q i j=B q j i)
    (za : ∀ i,residualPartial a (residualCoordinate I₀ axis i) q=0)
    (zc : ∀ i,residualPartial c (residualCoordinate I₀ axis i) q=0)
    (zd : ∀ i,residualPartial d (residualCoordinate I₀ axis i) q=0)
    (ze : ∀ i,residualPartial e (residualCoordinate I₀ axis i) q=0)
    (G D : Matrix ι ι ℝ) (hG : physicalTestHessian I₀ axis q*G=1)
    (hD : D*physicalTestHessian (actualRicciAction I₀ axis B) axis q=1) :
    actualConnectedFourTree (actualRicciAction I₀ axis B) axis D q a c d e=
      actualConnectedFourTree I₀ axis G q a c d e := by
  have Q := original_actual_ricci_quartic_three_contacts I₀ axis B I KB q a c d e z sym za zc zd ze
  have X (a' c' d' e' : V) za' zc' zd' ze' :=
    original_actual_one_channel_exchange_shift I₀ axis B I KB q a' c' d' e'
      z sym za' zc' zd' ze' G D hG hD
  unfold actualConnectedFourTree
  rw [X a c d e za zc zd ze,X a d c e za zd zc ze,X a e c d za ze zc zd]
  linarith only [Q]

#print axioms actual_test_hessian_transpose
#print axioms original_actual_one_channel_exchange_shift
#print axioms original_actual_ricci_four_graviton_tree_unchanged
end
end SAQG.Release.Section32
