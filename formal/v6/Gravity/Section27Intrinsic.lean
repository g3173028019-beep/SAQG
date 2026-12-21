import Gravity.Section27Einstein
import Gravity.Section27AreaFlux

/-! RECOVERY DRAFT. Actual intrinsic coordinate curvature, contraction,
and two-dimensional Einstein cancellation from genuine first-pair
and last-pair antisymmetry. No post-reset Lean result is claimed. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace SAQG.Full.Gravity.ProductScreen

def intrinsicUpperR (D : Fields) (p : Point) (k b c d : SIndices) : ℝ :=
  coordDeriv (fun q=>gammaBar D q k d b) p (liftIndex c)-
    coordDeriv (fun q=>gammaBar D q k c b) p (liftIndex d)+
    s2 (fun m=>gammaBar D p k c m*gammaBar D p m d b-
      gammaBar D p k d m*gammaBar D p m c b)

def intrinsicLowerR (D : Fields) (p : Point) (a b c d : SIndices) : ℝ :=
  s2 (fun k=>D.h p.xy a k*intrinsicUpperR D p k b c d)

private theorem gamma_lower_sym (D : Fields) (p : Point) (k i j : SIndices) :
    gammaBar D p k i j=gammaBar D p k j i := by
  simp only [gammaBar,s2,screen_syms_in_derivative D p 0 j i,
    screen_syms_in_derivative D p 1 j i]
  ring

theorem intrinsic_curvature_last_skew (D : Fields) (p : Point) (a b c d : SIndices) :
    intrinsicLowerR D p a b c d= -intrinsicLowerR D p a b d c := by
  simp [intrinsicLowerR,intrinsicUpperR,s2]
  ring

private theorem fin2_all : ∀ i : SIndices, i=0 ∨ i=1 := by decide

private theorem left_metric_inv (D : Fields) (p : Point) (i j : SIndices) :
    s2 (fun k=>D.hi p.xy i k*D.h p.xy k j)=(if i=j then 1 else 0) := by
  have h := D.inv_right p.xy j i
  rw [Fin.sum_univ_two] at h
  simp only [s2,D.h_sym p.xy 0 j,D.h_sym p.xy 1 j,
    D.hi_sym p.xy i 0,D.hi_sym p.xy i 1]
  have he : (if j=i then (1:ℝ) else 0)=(if i=j then 1 else 0) := by
    by_cases hij : i=j
    · subst j; simp
    · simp [hij,Ne.symm hij]
  rw [← he]
  linear_combination h

theorem actual_intrinsic_ricci_is_contraction (D : Fields) (p : Point) (i j : SIndices) :
    screenRicci D p i j=s2 (fun a=>s2 (fun c=>D.hi p.xy a c*intrinsicLowerR D p c i a j)) := by
  have hs (k : SIndices) :
      (fun q=>gammaBar D q k j i)=(fun q=>gammaBar D q k i j) :=
    funext fun q=>gamma_lower_sym D q k j i
  have hs0 : (fun q=>gammaBar D q 0 0 i)=(fun q=>gammaBar D q 0 i 0) :=
    funext fun q=>gamma_lower_sym D q 0 0 i
  have hs1 : (fun q=>gammaBar D q 1 1 i)=(fun q=>gammaBar D q 1 i 1) :=
    funext fun q=>gamma_lower_sym D q 1 1 i
  have hh : screenRicci D p i j=s2 (fun a=>intrinsicUpperR D p a i a j) := by
    simp only [screenRicci,intrinsicUpperR,s2,hs,hs0,hs1,
      gamma_lower_sym D p 0 j i,gamma_lower_sym D p 1 j i]
    ring
  rw [hh]
  have h₀ := left_metric_inv D p 0 0
  have h₁ := left_metric_inv D p 0 1
  have h₂ := left_metric_inv D p 1 0
  have h₃ := left_metric_inv D p 1 1
  norm_num [s2,Fin.ext_iff] at h₀ h₁ h₂ h₃
  simp only [s2,intrinsicLowerR]
  linear_combination -intrinsicUpperR D p 0 i 0 j*h₀-intrinsicUpperR D p 1 i 0 j*h₁-
    intrinsicUpperR D p 0 i 1 j*h₂-intrinsicUpperR D p 1 i 1 j*h₃

private theorem recovered_inverse_cofactor (D : Fields) (p : Point) :
    detScreen D p*D.hi p.xy 0 0=D.h p.xy 1 1 ∧
    detScreen D p*D.hi p.xy 0 1= -D.h p.xy 0 1 ∧
    detScreen D p*D.hi p.xy 1 0= -D.h p.xy 1 0 ∧
    detScreen D p*D.hi p.xy 1 1=D.h p.xy 0 0 := by
  have h₀ := D.inv_right p.xy 0 0
  have h₁ := D.inv_right p.xy 0 1
  have h₂ := D.inv_right p.xy 1 0
  have h₃ := D.inv_right p.xy 1 1
  norm_num [Fin.sum_univ_two,Fin.ext_iff] at h₀ h₁ h₂ h₃
  refine ⟨?_,?_,?_,?_⟩
  · unfold detScreen; linear_combination (D.h p.xy 1 1)*h₀-(D.h p.xy 0 1)*h₂
  · unfold detScreen; linear_combination (D.h p.xy 1 1)*h₁-(D.h p.xy 0 1)*h₃
  · unfold detScreen; linear_combination (D.h p.xy 0 0)*h₂-(D.h p.xy 1 0)*h₀
  · unfold detScreen; linear_combination (D.h p.xy 0 0)*h₃-(D.h p.xy 1 0)*h₁

private def screenAlternating (a b : SIndices) : ℝ :=
  if a=b then 0 else if a=0 then 1 else -1

theorem actual_two_dimensional_intrinsic_einstein (D : Fields) (p : Point)
    (hdet : detScreen D p≠0)
    (firstSkew : ∀ a b c d, intrinsicLowerR D p a b c d= -intrinsicLowerR D p b a c d)
    (i j : SIndices) :
    screenRicci D p i j=quietGaussian D p*D.h p.xy i j := by
  let K := intrinsicLowerR D p 0 1 0 1
  have d₁ (a c d : SIndices) : intrinsicLowerR D p a a c d=0 := by
    linarith only [firstSkew a a c d]
  have d₂ (a b c : SIndices) : intrinsicLowerR D p a b c c=0 := by
    linarith only [intrinsic_curvature_last_skew D p a b c c]
  have r₁ : intrinsicLowerR D p 0 1 1 0= -K := intrinsic_curvature_last_skew D p 0 1 1 0
  have r₂ : intrinsicLowerR D p 1 0 0 1= -K := firstSkew 1 0 0 1
  have r₃ : intrinsicLowerR D p 1 0 1 0=K := by
    rw [firstSkew 1 0 1 0,r₁,neg_neg]
  have hR (a b c d : SIndices) : intrinsicLowerR D p a b c d=
      screenAlternating a b*screenAlternating c d*K := by
    rcases fin2_all a with rfl|rfl <;> rcases fin2_all b with rfl|rfl <;>
    rcases fin2_all c with rfl|rfl <;> rcases fin2_all d with rfl|rfl <;>
      simp [d₁,d₂,r₁,r₂,r₃,K,screenAlternating,Fin.ext_iff]
  have hco := recovered_inverse_cofactor D p
  have hRic (a b : SIndices) : screenRicci D p a b=K/detScreen D p*D.h p.xy a b := by
    have hM (a b : SIndices) :
        detScreen D p*screenRicci D p a b=K*D.h p.xy a b := by
      rw [actual_intrinsic_ricci_is_contraction D p a b]
      rcases fin2_all a with rfl|rfl <;> rcases fin2_all b with rfl|rfl <;>
        simp only [s2,hR,screenAlternating] <;> norm_num [Fin.ext_iff] <;>
        first
        | solve | linear_combination K*hco.1
        | solve | linear_combination -(K)*hco.2.1
        | solve | linear_combination -(K)*hco.2.2.1
        | linear_combination K*hco.2.2.2
    field_simp [hdet]
    linear_combination hM a b
  have ht0 := left_metric_inv D p 0 0
  have ht1 := left_metric_inv D p 1 1
  norm_num [s2,Fin.ext_iff] at ht0 ht1
  simp only [D.h_sym p.xy 1 0] at ht0 ht1
  have hK : quietGaussian D p=K/detScreen D p := by
    unfold quietGaussian quietScalar
    simp only [s2,hRic,D.h_sym p.xy 1 0]
    linear_combination (K/detScreen D p/2)*(ht0+ht1)
  rw [hK,hRic]

#print axioms intrinsic_curvature_last_skew
#print axioms actual_intrinsic_ricci_is_contraction
#print axioms actual_two_dimensional_intrinsic_einstein
end SAQG.Full.Gravity.ProductScreen
