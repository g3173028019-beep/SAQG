import Gravity.ReggeAdaptiveVariation
import Gravity.ReggeDefectScale

/-! A quadratic inertial coordinate change already removes the first
metric jet required in §8. It need not coincide with the exponential
chart beyond that order. Here the map and its tangent are actual
polynomials from the same metric's Koszul connection, not specified
normal derivatives. Compact patch, finite chart covers and charted mesh
registration remain separate. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar GeodesicBVP
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1200000

def quadraticMetricChart (γ : Connection Coord) (c x : Coord) : Coord :=
  c+x-(1/2:ℝ) • γ x x

def symConnectionAt (γ : Connection Coord) (u v : Coord) : Coord :=
  (1/2:ℝ) • (γ u v+γ v u)

@[simp] theorem quadraticMetricChart_zero (γ : Connection Coord) (c : Coord) :
    quadraticMetricChart γ c 0=c := by
  simp [quadraticMetricChart]

theorem quadraticMetricChart_smooth (γ : Connection Coord) (c : Coord) (j : ℕ∞ω) :
    ContDiff ℝ j (quadraticMetricChart γ c) :=
  (contDiff_const.add contDiff_id).sub ((γ.contDiff.clm_apply contDiff_id).const_smul _)

theorem quadraticMetricChart_differential (γ : Connection Coord) (c x u : Coord) :
    fderiv ℝ (quadraticMetricChart γ c) x u=u-symConnectionAt γ x u := by
  have hq := γ.hasFDerivAt.clm_apply (hasFDerivAt_id x)
  have H := ((hasFDerivAt_id x).const_add c).sub (hq.const_smul (1/2:ℝ))
  change HasFDerivAt (quadraticMetricChart γ c) _ x at H
  rw [H.fderiv]
  rfl

theorem quadraticMetricChart_coLip (γ : Connection Coord) (c x y : Coord) (r : ℝ)
    (hx : ‖x‖≤r) (hy : ‖y‖≤r) :
    (1-‖γ‖*r)*‖x-y‖≤‖quadraticMetricChart γ c x-quadraticMetricChart γ c y‖ := by
  let d := x-y
  let f := quadraticMetricChart γ c
  have e : f x-f y-d=-(1/2:ℝ) • (γ x d+γ d y) := by
    have h1 : γ x (x-y)=γ x x-γ x y := map_sub (γ x) x y
    have h2 : γ (x-y) y=γ x y-γ y y := by rw [map_sub]; rfl
    dsimp only [f,quadraticMetricChart,d]
    rw [h1,h2]
    simp only [smul_add,smul_sub,neg_smul]
    abel
  have hEval (u v : Coord) : ‖γ u v‖≤‖γ‖*‖u‖*‖v‖ :=
    ((γ u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (γ.le_opNorm u) (norm_nonneg _))
  have hR : ‖f x-f y-d‖≤‖γ‖*r*‖d‖ := by
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonpos (by norm_num)]
    norm_num only [neg_neg]
    calc
      _≤(1/2:ℝ)*(‖γ x d‖+‖γ d y‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _≤(1/2:ℝ)*(‖γ‖*r*‖d‖+‖γ‖*‖d‖*r) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add
          ((hEval x d).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx (ContinuousLinearMap.opNorm_nonneg γ)) (norm_nonneg _)))
          ((hEval d y).trans (mul_le_mul_of_nonneg_left hy (by positivity)))
      _=_ := by ring
  have hh := norm_add_le (f x-f y) (- (f x-f y-d))
  rw [show f x-f y+(-(f x-f y-d))=d by abel,norm_neg] at hh
  change (1-‖γ‖*r)*‖d‖≤‖f x-f y‖
  rw [sub_mul,one_mul]
  linarith

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem PhysicalGeodesicHistory.koszul_centered_metric_compatibility
    (G : PhysicalGeodesicHistory R) (t : ℝ) (c e u v : Coord)
    (hg : DifferentiableAt ℝ (fun x => G.g (t,x)) c) :
    (fderiv ℝ (fun x => G.g (t,x)) c) e u v=
      G.g (t,c) (symConnectionAt (G.Γ (t,c)) e u) v+
      G.g (t,c) u (symConnectionAt (G.Γ (t,c)) e v) := by
  let dg := fderiv ℝ (fun x => G.g (t,x)) c
  let g := G.g (t,c)
  let γ := G.Γ (t,c)
  have h₁ : 2*g (γ e u) v=dg e u v+dg u e v-dg v e u := G.connection_koszul t c e u v
  have h₂ : 2*g (γ u e) v=dg u e v+dg e u v-dg v u e := G.connection_koszul t c u e v
  have h₃ : 2*g (γ e v) u=dg e v u+dg v e u-dg u e v := G.connection_koszul t c e v u
  have h₄ : 2*g (γ v e) u=dg v e u+dg e v u-dg u v e := G.connection_koszul t c v e u
  have hS := FlatDevelopedJet.metric_fderiv_symmetric (fun x => G.g (t,x)) c hg
    (fun x => G.metric_symm (t,x))
  change ∀ x y z,dg x y z=dg x z y at hS
  change dg e u v=g (symConnectionAt γ e u) v+g u (symConnectionAt γ e v)
  have hf (a b : Coord) :
      g (symConnectionAt γ e a) b=(1/2:ℝ)*(g (γ e a) b+g (γ a e) b) := by
    unfold symConnectionAt
    rw [map_smul,map_add]
    rfl
  rw [show g u (symConnectionAt γ e v)=g (symConnectionAt γ e v) u from
    G.metric_symm (t,c) u (symConnectionAt γ e v),hf u v,hf v u]
  linarith only [h₁,h₂,h₃,h₄,hS e u v,hS v e u,hS u e v]

def PhysicalGeodesicHistory.quadraticPullbackEval
    (G : PhysicalGeodesicHistory R) (t : ℝ) (c x u v : Coord) : ℝ :=
  let f := quadraticMetricChart (G.Γ (t,c)) c
  G.g (t,f x) (fderiv ℝ f x u) (fderiv ℝ f x v)

theorem PhysicalGeodesicHistory.quadraticPullback_first_jet_zero
    (G : PhysicalGeodesicHistory R) (t : ℝ) (c e u v : Coord)
    (hg : DifferentiableAt ℝ (fun x => G.g (t,x)) c) :
    HasDerivAt (fun s : ℝ => G.quadraticPullbackEval t c (s • e) u v) 0 0 := by
  let γ := G.Γ (t,c)
  let f := quadraticMetricChart γ c
  let dh := fderiv ℝ (fun x => G.g (t,x)) c
  let V (u : Coord) (s : ℝ) := u-s • symConnectionAt γ e u
  have he : f ((0:ℝ) • e)=c := by simp [f]
  have hp := ((quadraticMetricChart_smooth γ c 1).differentiable (by norm_num) ((0:ℝ) • e)).hasFDerivAt
    |>.comp_hasDerivAt 0 ((hasDerivAt_id (0:ℝ)).smul_const e)
  have hex : HasDerivAt (fun s : ℝ => f (s • e)) e 0 := by
    simpa [Function.comp_def,f,quadraticMetricChart_differential,symConnectionAt] using hp
  have hgs := hg.hasFDerivAt
  have hgs' : HasFDerivAt (fun x => G.g (t,x)) dh (f ((0:ℝ) • e)) := by rw [he]; exact hgs
  have hG : HasDerivAt (fun s : ℝ => G.g (t,f (s • e))) (dh e) 0 := by
    exact HasFDerivAt.comp_hasDerivAt (0:ℝ) (l := fun x : Coord => G.g (t,x))
      (l' := dh) (f := fun s : ℝ => f (s • e)) hgs' hex
  have hv (w : Coord) : HasDerivAt (V w) (-symConnectionAt γ e w) 0 := by
    convert (hasDerivAt_const (0:ℝ) w).sub
      ((hasDerivAt_id (0:ℝ)).smul_const (symConnectionAt γ e w)) using 1
    · funext s; rfl
    · simp
  have hResult := (hG.clm_apply (hv u)).clm_apply (hv v)
  have hZ : (dh e (V u 0)+G.g (t,f ((0:ℝ) • e)) (-symConnectionAt γ e u)) (V v 0)+
      G.g (t,f ((0:ℝ) • e)) (V u 0) (-symConnectionAt γ e v)=0 := by
    have hc := G.koszul_centered_metric_compatibility t c e u v hg
    have addEval (A B : Coord→L[ℝ] ℝ) (x : Coord) : (A+B) x=A x+B x := rfl
    have negEval (A : Coord→L[ℝ] ℝ) (x : Coord) : (-A) x= -A x := rfl
    have hf0 : f 0=c := quadraticMetricChart_zero γ c
    simp only [V,zero_smul,hf0,sub_zero,map_neg,addEval,negEval]
    have hc' : dh e u v=G.g (t,c) (symConnectionAt γ e u) v+
        G.g (t,c) u (symConnectionAt γ e v) := hc
    linarith only [hc']
  rw [hZ] at hResult
  apply hResult.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro s
  have hD (w : Coord) : fderiv ℝ f (s • e) w=V w s := by
    change fderiv ℝ (quadraticMetricChart γ c) (s • e) w=V w s
    rw [quadraticMetricChart_differential]
    dsimp only [V,symConnectionAt]
    have hsm : γ (s • e) w=s • (γ e w) := by rw [map_smul]; rfl
    rw [hsm,map_smul,←smul_add,smul_smul,smul_smul,mul_comm (1/2:ℝ) s]
  exact congrArg₂ (fun a b : Coord => G.g (t,f (s • e)) a b) (hD u) (hD v)

#print axioms quadraticMetricChart_differential
#print axioms quadraticMetricChart_coLip
#print axioms PhysicalGeodesicHistory.koszul_centered_metric_compatibility
#print axioms PhysicalGeodesicHistory.quadraticPullback_first_jet_zero
end
end SAQG.Sections.Gravity.ReggeInterpolation
