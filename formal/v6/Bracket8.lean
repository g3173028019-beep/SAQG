import Bracket8Density

/-! §8.6, normal:algebra. The integral is ordinary coordinate volume.
The tensor density already contains sqrt(det q). Compactness is required
of the two lapse fields, never of the canonical momenta. -/
namespace SAQG.Sections.Gravity.CompactADM
open Matrix MeasureTheory Filter
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3100000

theorem compact_partial {f : X→ℝ} (h : HasCompactSupport f) (i : I) :
    HasCompactSupport (d i f) :=
  (h.fderiv ℝ).comp_left (g:=fun L : X→L[ℝ]ℝ=>L (unitAxis i)) rfl

theorem continuous_partial {f : X→ℝ} (h : ContDiff ℝ 1 f) (i : I) : Continuous (d i f) :=
  (h.continuous_fderiv (by norm_num)).clm_apply continuous_const

def fluxGradient (P : Field) (V : I→X→ℝ) (x : X) :=
  ∑ i,∑ j,P x i j*d i (V j) x
def fluxConnection (Γ : Christoffel) (P : Field) (V : I→X→ℝ) (x : X) :=
  ∑ j,V j x*connectionFlux Γ P j x
def fluxDiv (Γ : Christoffel) (P : Field) (V : I→X→ℝ) (x : X) :=
  ∑ j,V j x*densityDiv Γ P j x

theorem compact_density_integration_by_parts
    (Γ : Christoffel) (P : Field) (V : I→X→ℝ)
    (tf : torsionFree Γ) (cΓ : ∀ k i j,Continuous fun x=>Γ x k i j)
    (hP : ∀ i j,ContDiff ℝ 1 (entry P i j))
    (hV : ∀ j,ContDiff ℝ 1 (V j)) (kV : ∀ j,HasCompactSupport (V j)) :
    Integrable (fun x=>fluxGradient P V x-fluxConnection Γ P V x) ∧
    Integrable (fluxDiv Γ P V) ∧
    (∫ x,fluxGradient P V x-fluxConnection Γ P V x) = -(∫ x,fluxDiv Γ P V x) := by
  let U := fun i j x=>entry P i j x*d i (V j) x
  let W := fun i j x=>d i (entry P i j) x*V j x
  have u (i j : I) : Integrable (U i j) :=
    ((hP i j).continuous.mul (continuous_partial (hV j) i)).integrable_of_hasCompactSupport
      ((compact_partial (kV j) i).mul_left (f:=entry P i j))
  have w (i j : I) : Integrable (W i j) :=
    ((continuous_partial (hP i j) i).mul (hV j).continuous).integrable_of_hasCompactSupport
      ((kV j).mul_left (f:=d i (entry P i j)))
  have eq (i j : I) : (∫ x,U i j x)=-(∫ x,W i j x) := by
    have uv : Integrable (fun x=>entry P i j x * V j x) :=
      ((hP i j).continuous.mul (hV j).continuous).integrable_of_hasCompactSupport
        ((kV j).mul_left (f:=entry P i j))
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f:=entry P i j) (g:=V j) (v:=unitAxis i) (w i j) (u i j) uv
      (fun x _=>(hP i j).differentiable (by norm_num) x)
      (fun x _=>(hV j).differentiable (by norm_num) x)
  have conn (j : I) : Continuous (connectionFlux Γ P j) :=
    continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun k _=>
      (cΓ j i k).mul (hP i k).continuous
  have gc : Integrable (fluxConnection Γ P V) :=
    integrable_finsetSum _ fun j _=>((hV j).continuous.mul (conn j)).integrable_of_hasCompactSupport
      ((kV j).mul_right (f':=connectionFlux Γ P j))
  have gu (i : I) : Integrable (fun x=>∑ j,U i j x) :=
    integrable_finsetSum _ fun j _=>u i j
  have gw (i : I) : Integrable (fun x=>∑ j,W i j x) :=
    integrable_finsetSum _ fun j _=>w i j
  have au : Integrable (fluxGradient P V) := integrable_finsetSum _ fun i _=>gu i
  have aw : Integrable (fun x=>∑ i,∑ j,W i j x) := integrable_finsetSum _ fun i _=>gw i
  have expanded : fluxDiv Γ P V=(fun x=>(∑ i,∑ j,W i j x)+fluxConnection Γ P V x) := by
    funext x
    unfold fluxDiv fluxConnection
    simp only [density_trace_cancels Γ P tf,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f:=fun j i=>V j x*d i (entry P i j) x)]
    exact congrArg (fun a=>a+∑ j,V j x*connectionFlux Γ P j x)
      (Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>mul_comm _ _)
  rw [expanded]
  refine ⟨au.sub gc,aw.add gc,?_⟩
  rw [integral_sub au gc,integral_add aw gc]
  have base : (∫ x,fluxGradient P V x)=-(∫ x,∑ i,∑ j,W i j x) := by
    change (∫ x,∑ i,∑ j,U i j x)=_
    rw [integral_finsetSum _ (fun i _=>gu i),integral_finsetSum _ (fun i _=>gw i)]
    simp only [integral_finsetSum _ (fun j _=>u _ j),integral_finsetSum _ (fun j _=>w _ j),eq,
      Finset.sum_neg_distrib]
  rw [base]
  ring

/-- Evaluate the two opposite momentum derivatives in the metric Euler
directions. No prescribed value of either integral enters this definition. -/
def normalBracketDensity (Γ : Christoffel) (q u P A : Field) (f R N M : X→ℝ) (x : X) :=
  deriv (fun s : ℝ=>normalDensity (q x)
    (P x+s • metricEuler (A x) (u x) (hess Γ N x) (f x) (N x))
    (f x) (1/2) (R x) (M x)) 0 -
  deriv (fun s : ℝ=>normalDensity (q x)
    (P x+s • metricEuler (A x) (u x) (hess Γ M x) (f x) (M x))
    (f x) (1/2) (R x) (N x)) 0

theorem compact_normal_bracket
    (Γ : Christoffel) (q u P A : Field) (f R N M : X→ℝ)
    (qu : ∀ x,q x*u x=1) (uq : ∀ x,u x*q x=1) (hf : ∀ x,f x≠0)
    (tf : torsionFree Γ) (cΓ : ∀ k i j,Continuous fun x=>Γ x k i j)
    (sym : ∀ x i j,P x i j=P x j i) (hP : ∀ i j,ContDiff ℝ 1 (entry P i j))
    (hN : ContDiff ℝ 2 N) (hM : ContDiff ℝ 2 M)
    (kN : HasCompactSupport N) (kM : HasCompactSupport M) :
    Integrable (normalBracketDensity Γ q u P A f R N M) ∧
    Integrable (fun x=>∑ j,(N x*d j M x-M x*d j N x)*densityDiv Γ P j x) ∧
    (∫ x,normalBracketDensity Γ q u P A f R N M x) =
      -2 * ∫ x,∑ j,(N x*d j M x-M x*d j N x)*densityDiv Γ P j x := by
  let V := lapseWord N M
  obtain ⟨reg,reg',ibp⟩ := compact_density_integration_by_parts Γ P V tf cΓ hP
    (word_smooth hN hM) (word_compact kN kM)
  have point : normalBracketDensity Γ q u P A f R N M =
      (fun x=>2*(fluxGradient P V x-fluxConnection Γ P V x)) := by
    funext x
    unfold normalBracketDensity
    rw [(momentum_variation _ _ _ _ _ _ _).deriv,(momentum_variation _ _ _ _ _ _ _).deriv,
      Matrix.trace_mul_comm (momentumEuler _ _ _ _ (M x)),Matrix.trace_mul_comm (momentumEuler _ _ _ _ (N x))]
    exact (einstein_pairing (q x) (u x) (P x) (A x) (hess Γ N x) (hess Γ M x)
      (f x) (N x) (M x) (qu x) (uq x) (hf x)).trans
      (congrArg (fun y : ℝ=>2*y) (bracket_density_reduction Γ P sym hN hM x))
  rw [point]
  refine ⟨reg.const_mul 2,reg',?_⟩
  change _= -2 * ∫ x,fluxDiv Γ P V x
  rw [integral_const_mul,ibp]
  ring

#print axioms compact_density_integration_by_parts
#print axioms compact_normal_bracket
end
end SAQG.Sections.Gravity.CompactADM
