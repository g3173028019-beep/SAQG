import Release.Section32ActualResidualLeibniz
import Release.Ricci

/-! Actual finite-tested metric derivatives of the residual action, using
the same gradient of I0 and the actual non-constant symmetric kernel B.
All legs are inserted before taking derivatives. -/
namespace SAQG.Release.Section32
open scoped ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι : Type*} [Fintype ι]

def residualCoordinate (I₀ : V→ℝ) (axis : ι→V) (i : ι) : V→ℝ := residualPartial (axis i) I₀

def metricKernelPair (B : ι→ι→ℝ) (e f : ι→ℝ) : ℝ :=
  ∑ i,∑ j,e i*B i j*f j

def actualRicciAction (I₀ : V→ℝ) (axis : ι→V) (B : V→ι→ι→ℝ) (q : V) : ℝ :=
  I₀ q+(1/2:ℝ)*metricKernelPair (B q)
    (fun i=>residualCoordinate I₀ axis i q) (fun i=>residualCoordinate I₀ axis i q)

def residualValueJet (I₀ : V→ℝ) (axis : ι→V) (l : List V) (q : V) : ι→ℝ :=
  fun i=>residualJet l (residualCoordinate I₀ axis i) q

theorem metricKernelPair_symm (B : ι→ι→ℝ) (S : ∀ i j,B i j=B j i) (e f : ι→ℝ) :
    metricKernelPair B e f=metricKernelPair B f e := by
  unfold metricKernelPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [S j i]
  ring

private theorem residualPartial_smooth_action (a : V) (f : V→ℝ) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (residualPartial a f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

private theorem residualJet_smooth_action (l : List V) (f : V→ℝ) (F : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (residualJet l f) := by
  induction l with
  | nil => exact F
  | cons a as H => exact residualPartial_smooth_action a _ H

private theorem d_finset_sum (a : V) {I : Type*} (s : Finset I) (f : I→V→ℝ)
    (F : ∀ i∈s,ContDiff ℝ ∞ (f i)) :
    residualPartial a (fun q=>∑ i∈s,f i q)=(fun q=>∑ i∈s,residualPartial a (f i) q) := by
  funext q
  unfold residualPartial
  rw [show (fun q=>∑ i∈s,f i q)=∑ i∈s,f i from funext (fun q=>by simp only [Finset.sum_apply]),
    fderiv_sum (fun i hi=>(F i hi).differentiable (by simp) q)]
  exact map_sum (ContinuousLinearMap.apply ℝ ℝ a).toLinearMap _ _

private theorem jet_finset_sum (l : List V) {I : Type*} (s : Finset I) (f : I→V→ℝ)
    (F : ∀ i∈s,ContDiff ℝ ∞ (f i)) :
    residualJet l (fun q=>∑ i∈s,f i q)=(fun q=>∑ i∈s,residualJet l (f i) q) := by
  induction l with
  | nil => rfl
  | cons a as H =>
    change residualPartial a (residualJet as (fun q=>∑ i∈s,f i q))=_
    rw [H,d_finset_sum a s (fun i=>residualJet as (f i))
      (fun i hi=>residualJet_smooth_action as (f i) (F i hi))]
    rfl

private theorem jet_add_const_mul (l : List V) (f g : V→ℝ) (c : ℝ)
    (F : ContDiff ℝ ∞ f) (G : ContDiff ℝ ∞ g) :
    residualJet l (fun q=>f q+c*g q)=
      (fun q=>residualJet l f q+c*residualJet l g q) := by
  induction l with
  | nil => rfl
  | cons a as H =>
    change residualPartial a (residualJet as (fun q=>f q+c*g q))=_
    rw [H]
    funext q
    unfold residualPartial
    have F' := (residualJet_smooth_action as f F).differentiable (by simp) q
    have G' := (residualJet_smooth_action as g G).differentiable (by simp) q
    rw [fderiv_fun_add F' (G'.const_mul c), fderiv_const_mul G' c]
    rfl

theorem actual_ricci_action_mixed_derivative
    (I₀ : V→ℝ) (axis : ι→V) (B : V→ι→ι→ℝ) (I : ContDiff ℝ ∞ I₀)
    (KB : ∀ i j,ContDiff ℝ ∞ (fun q=>B q i j))
    (l : List V) (q : V) :
    residualJet l (actualRicciAction I₀ axis B) q-residualJet l I₀ q=
      (1/2:ℝ)*∑ i,∑ j,residualJet l (fun z=>
        residualCoordinate I₀ axis i z*B z i j*residualCoordinate I₀ axis j z) q := by
  let E := residualCoordinate I₀ axis
  let W := fun q=>metricKernelPair (B q) (fun i=>E i q) (fun i=>E i q)
  have C (i : ι) : ContDiff ℝ ∞ (E i) := residualPartial_smooth_action (axis i) I₀ I
  have d (i j : ι) : ContDiff ℝ ∞ (fun q=>E i q*B q i j*E j q) :=
    ((C i).mul (KB i j)).mul (C j)
  have S : ContDiff ℝ ∞ W :=
    ContDiff.sum (fun i _=>ContDiff.sum (fun j _=> d i j))
  have E' (i : ι) : residualJet l (fun q=>∑ j,E i q*B q i j*E j q)=
      (fun q=>∑ j,residualJet l (fun z=>E i z*B z i j*E j z) q) :=
    jet_finset_sum l Finset.univ _ (fun j _=>d i j)
  have M : residualJet l W q=∑ i,∑ j,residualJet l (fun z=>E i z*B z i j*E j z) q := by
    have H := congrFun (jet_finset_sum l Finset.univ (fun i q=>∑ j,E i q*B q i j*E j q)
      (fun i _=>ContDiff.sum (fun j _=>d i j))) q
    simpa only [W,metricKernelPair,E'] using H
  change residualJet l (fun z=>I₀ z+(1/2:ℝ)*W z) q-residualJet l I₀ q=_
  rw [jet_add_const_mul l I₀ W _ I S]
  change residualJet l I₀ q+1/2*residualJet l W q-residualJet l I₀ q=_
  rw [M]
  ring

private theorem reflected_pair (B : ι→ι→ℝ) (S : ∀ i j,B i j=B j i)
    (e f : ι→ℝ) :
    (1/2:ℝ)*(∑ i,∑ j,(e i*B i j*f j+f i*B i j*e j))=metricKernelPair B e f := by
  simp only [Finset.sum_add_distrib]
  change (1/2:ℝ)*(metricKernelPair B e f+metricKernelPair B f e)=_
  rw [metricKernelPair_symm B S f e]
  ring

theorem original_actual_ricci_Hessian_from_residual_action
    (I₀ : V→ℝ) (axis : ι→V) (B : V→ι→ι→ℝ) (I : ContDiff ℝ ∞ I₀)
    (KB : ∀ i j,ContDiff ℝ ∞ (fun q=>B q i j))
    (q a c : V) (z : ∀ i,residualCoordinate I₀ axis i q=0)
    (sym : ∀ i j,B q i j=B q j i) :
    residualJet [a,c] (actualRicciAction I₀ axis B) q-residualJet [a,c] I₀ q=
      metricKernelPair (B q) (residualValueJet I₀ axis [a] q) (residualValueJet I₀ axis [c] q) := by
  rw [actual_ricci_action_mixed_derivative _ _ _ I KB]
  let E := residualCoordinate I₀ axis
  have C (i : ι) : ContDiff ℝ ∞ (E i) := residualPartial_smooth_action (axis i) I₀ I
  have A (i j : ι) := actual_quadratic_residual_product (E i) (fun q=>B q i j) (E j)
    (C i) (KB i j) (C j) q a c (z i) (z j)
  dsimp only [E] at A
  simp_rw [A]
  exact reflected_pair (B q) sym (residualValueJet I₀ axis [a] q) (residualValueJet I₀ axis [c] q)

theorem original_actual_ricci_cubic_from_residual_action
    (I₀ : V→ℝ) (axis : ι→V) (B : V→ι→ι→ℝ) (I : ContDiff ℝ ∞ I₀)
    (KB : ∀ i j,ContDiff ℝ ∞ (fun q=>B q i j))
    (q a c v : V) (z : ∀ i,residualCoordinate I₀ axis i q=0)
    (sym : ∀ i j,B q i j=B q j i)
    (za : ∀ i,residualPartial a (residualCoordinate I₀ axis i) q=0)
    (zc : ∀ i,residualPartial c (residualCoordinate I₀ axis i) q=0) :
    residualJet [a,c,v] (actualRicciAction I₀ axis B) q-residualJet [a,c,v] I₀ q=
      metricKernelPair (B q) (residualValueJet I₀ axis [v] q) (residualValueJet I₀ axis [a,c] q) := by
  rw [actual_ricci_action_mixed_derivative _ _ _ I KB]
  let E := residualCoordinate I₀ axis
  have C (i : ι) : ContDiff ℝ ∞ (E i) := residualPartial_smooth_action (axis i) I₀ I
  have A (i j : ι) := actual_on_shell_cubic_residual_product (E i) (fun q=>B q i j) (E j)
    (C i) (KB i j) (C j) q a c v (z i) (z j) (za i) (zc i) (za j) (zc j)
  dsimp only [E] at A
  simp_rw [A]
  exact reflected_pair (B q) sym (residualValueJet I₀ axis [v] q) (residualValueJet I₀ axis [a,c] q)

theorem original_actual_ricci_quartic_three_contacts
    (I₀ : V→ℝ) (axis : ι→V) (B : V→ι→ι→ℝ) (I : ContDiff ℝ ∞ I₀)
    (KB : ∀ i j,ContDiff ℝ ∞ (fun q=>B q i j))
    (q a c d e : V) (z : ∀ i,residualCoordinate I₀ axis i q=0)
    (sym : ∀ i j,B q i j=B q j i)
    (za : ∀ i,residualPartial a (residualCoordinate I₀ axis i) q=0)
    (zc : ∀ i,residualPartial c (residualCoordinate I₀ axis i) q=0)
    (zd : ∀ i,residualPartial d (residualCoordinate I₀ axis i) q=0)
    (ze : ∀ i,residualPartial e (residualCoordinate I₀ axis i) q=0) :
    residualJet [a,c,d,e] (actualRicciAction I₀ axis B) q-residualJet [a,c,d,e] I₀ q=
      metricKernelPair (B q) (residualValueJet I₀ axis [a,c] q) (residualValueJet I₀ axis [d,e] q)+
      metricKernelPair (B q) (residualValueJet I₀ axis [a,d] q) (residualValueJet I₀ axis [c,e] q)+
      metricKernelPair (B q) (residualValueJet I₀ axis [a,e] q) (residualValueJet I₀ axis [c,d] q) := by
  rw [actual_ricci_action_mixed_derivative _ _ _ I KB]
  let E := residualCoordinate I₀ axis
  have C (i : ι) : ContDiff ℝ ∞ (E i) := residualPartial_smooth_action (axis i) I₀ I
  have A (i j : ι) := actual_on_shell_quartic_residual_product (E i) (fun q=>B q i j) (E j)
    (C i) (KB i j) (C j) q a c d e (z i) (z j) (za i) (zc i) (zd i) (ze i)
    (za j) (zc j) (zd j) (ze j)
  dsimp only [E] at A
  simp_rw [A]
  simp only [Finset.sum_add_distrib]
  let t := fun l=>residualValueJet I₀ axis l q
  let M := fun l r=>metricKernelPair (B q) (t l) (t r)
  change (1/2:ℝ)*(M [a,c] [d,e]+M [a,d] [c,e]+M [a,e] [c,d]+
      M [c,d] [a,e]+M [c,e] [a,d]+M [d,e] [a,c])=
    M [a,c] [d,e]+M [a,d] [c,e]+M [a,e] [c,d]
  have R (l r : List V) : M l r=M r l := metricKernelPair_symm (B q) sym _ _
  rw [R [c,d] [a,e],R [c,e] [a,d],R [d,e] [a,c]]
  ring

#print axioms original_actual_ricci_Hessian_from_residual_action
#print axioms original_actual_ricci_cubic_from_residual_action
#print axioms original_actual_ricci_quartic_three_contacts
end
end SAQG.Release.Section32
