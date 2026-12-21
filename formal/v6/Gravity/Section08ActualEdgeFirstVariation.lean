import Gravity.Section08PhysicalChartConnection
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Fixed-endpoint first variation of the actual signed short-geodesic
energy, at a general smooth metric, not just a flat comparison metric.
The material path derivative is an actual total spatial derivative
which cancels at the registered endpoints; the surviving term is the
metric variation evaluated on the physical path and velocity. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory GeodesicEdge GeodesicBVP
open scoped Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 1450000

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
abbrev EdgeVariationChart := ℝ×ℝ

def physicalEdgeVelocity (x : EdgeVariationChart→X) (p : EdgeVariationChart) : X :=
  fderiv ℝ x p (0,1)

def physicalEdgeJacobiVariation (x : EdgeVariationChart→X) (p : EdgeVariationChart) : X :=
  fderiv ℝ x p (1,0)

private theorem variation_slice_left {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ × U → V) (t : ℝ) (s : U) (hf : DifferentiableAt ℝ f (t,s)) :
    HasDerivAt (fun u=>f (u,s)) (fderiv ℝ f (t,s) (1,0)) t := by
  have H : HasDerivAt (fun u : ℝ=>(u,s)) (1,0) t := by
    exact HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t s)
  exact HasFDerivAt.comp_hasDerivAt t (l:=f) (l':=fderiv ℝ f (t,s))
    (f:=fun u : ℝ=>(u,s)) hf.hasFDerivAt H

private theorem variation_slice_right {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : EdgeVariationChart→V) (t s : ℝ) (hf : DifferentiableAt ℝ f (t,s)) :
    HasDerivAt (fun u=>f (t,u)) (fderiv ℝ f (t,s) (0,1)) s := by
  have H : HasDerivAt (fun u : ℝ=>(t,u)) (0,1) s := by
    exact HasDerivAt.prodMk (hasDerivAt_const s t) (hasDerivAt_id s)
  exact HasFDerivAt.comp_hasDerivAt s (l:=f) (l':=fderiv ℝ f (t,s))
    (f:=fun u : ℝ=>(t,u)) hf.hasFDerivAt H

private theorem actual_mixed_velocities_commute (γ : EdgeVariationChart→X)
    (H : ContDiff ℝ 2 γ) (t s : ℝ) :
    fderiv ℝ (physicalEdgeVelocity γ) (t,s) (1,0)=
      fderiv ℝ (physicalEdgeJacobiVariation γ) (t,s) (0,1) := by
  have d : Differentiable ℝ (fderiv ℝ γ) :=
    (H.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiable (by norm_num)
  unfold physicalEdgeVelocity physicalEdgeJacobiVariation
  rw [fderiv_clm_apply (d _) (differentiableAt_const ((0,1):EdgeVariationChart)),
    fderiv_const_apply,
    fderiv_clm_apply (d _) (differentiableAt_const ((1,0):EdgeVariationChart)),
    fderiv_const_apply]
  simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact H.contDiffAt.isSymmSndFDerivAt (by simp) _ _

private theorem actual_integral_left_derivative {F : EdgeVariationChart→ℝ} {t : ℝ}
    (hF : ContDiff ℝ 1 F) :
    HasDerivAt (fun u=>∫ s in (0:ℝ)..1,F (u,s))
      (∫ s in (0:ℝ)..1,fderiv ℝ F (t,s) (1,0)) t := by
  let f : ℝ→ℝ→ℝ := fun u s=>F (u,s)
  let D : ℝ→(ℝ→L[ℝ] ℝ) := fun s=>fderiv ℝ (fun u=>f u s) t
  have h : ContDiffOn ℝ 1 f.uncurry (univ ×ˢ [[(0:ℝ),1]]) := hF.contDiffOn
  have H := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ:=(volume : Measure ℝ)) (x₀:=t) (f:=f) univ_mem h
  have HS : ∀ s, D s=(fderiv ℝ F (t,s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
    intro s
    have hd : HasFDerivAt (fun u=>f u s)
        ((fderiv ℝ F (t,s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) t :=
      (hF.differentiable (by norm_num) (t,s)).hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜:=ℝ) t s)
    exact hd.fderiv
  have CI : Continuous D := by
    rw [show D=(fun s=>(fderiv ℝ F (t,s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) from funext HS]
    exact ((hF.fderiv_right (by norm_num : (0:ℕ∞ω)+1≤1)).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  let E := ContinuousLinearMap.apply ℝ ℝ (1:ℝ)
  have E1 : (∫ s in (0:ℝ)..1, E (D s))=E (∫ s in (0:ℝ)..1,D s) :=
    E.intervalIntegral_comp_comm (CI.intervalIntegrable _ _)
  have E2 (s : ℝ) : E (D s)=fderiv ℝ F (t,s) (1,0) := by
    rw [HS]
    rfl
  have I := H.hasDerivAt
  change HasDerivAt _ (E (∫ s in (0:ℝ)..1,D s)) t at I
  rw [←E1] at I
  simpa only [f,E2] using I

def physicalPathEnergyFamily (g : ℝ×X→EdgeMetric X) (γ : EdgeVariationChart→X) (t : ℝ) : ℝ :=
  edgeEnergy (fun x=>g (t,x)) (fun s=>γ (t,s)) (fun s=>physicalEdgeVelocity γ (t,s))

set_option backward.isDefEq.respectTransparency false in
/-- Metric-directional first variation for one real geodesic with a
genuinely smooth two-parameter edge family. The endpoint condition
applies to fixed registered vertices, not to any open boundary work. -/
theorem actual_geodesic_energy_metric_first_variation
    (g : ℝ×X→EdgeMetric X) (Γ : ℝ×X→Connection X)
    (γ : EdgeVariationChart→X) (t : ℝ) (x₀ x₁ : X)
    (hg : ContDiff ℝ 1 g) (hγ : ContDiff ℝ 2 γ)
    (hsymm : ∀ p u v,g p u v=g p v u)
    (K : ∀ s∈Icc (0:ℝ) 1,MetricKoszulAt (fun x=>g (t,x)) (fun x=>Γ (t,x)) (γ (t,s)))
    (ends : ∀ q,γ (q,0)=x₀ ∧ γ (q,1)=x₁)
    (ode : ∀ s∈Icc (0:ℝ) 1, HasDerivAt (fun u=>physicalEdgeVelocity γ (t,u))
      (-(Γ (t,γ (t,s))) (physicalEdgeVelocity γ (t,s)) (physicalEdgeVelocity γ (t,s))) s) :
    HasDerivAt (physicalPathEnergyFamily g γ)
      (∫ s in (0:ℝ)..1,
        fderiv ℝ (fun q=>g (q,γ (t,s))) t 1
          (physicalEdgeVelocity γ (t,s)) (physicalEdgeVelocity γ (t,s))) t := by
  let x := fun s=>γ (t,s)
  let v := fun s=>physicalEdgeVelocity γ (t,s)
  let j := fun s=>physicalEdgeJacobiVariation γ (t,s)
  let G := fun s=>g (t,x s)
  let D := fun s=>fderiv ℝ (fun q=>g (q,x s)) t 1
  let B := fun s=>G s (j s) (v s)
  let F := fun p : EdgeVariationChart=>g (p.1,γ p) (physicalEdgeVelocity γ p) (physicalEdgeVelocity γ p)
  have V : ContDiff ℝ 1 (physicalEdgeVelocity γ) :=
    (hγ.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).clm_apply contDiff_const
  have J : ContDiff ℝ 1 (physicalEdgeJacobiVariation γ) :=
    (hγ.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).clm_apply contDiff_const
  have hF : ContDiff ℝ 1 F :=
    ((hg.comp (contDiff_fst.prodMk (hγ.of_le (by norm_num)))).clm_apply V).clm_apply V
  have hF' := actual_integral_left_derivative (t:=t) hF
  have hB (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivAt B (fderiv ℝ (fun y=>g (t,y)) (x s) (v s) (j s) (v s) +
        G s (fderiv ℝ (physicalEdgeJacobiVariation γ) (t,s) (0,1)) (v s) +
        G s (j s) (-(Γ (t,x s)) (v s) (v s))) s := by
    have HX : HasDerivAt x (v s) s :=
      variation_slice_right γ t s (hγ.differentiable (by norm_num) _)
    have HG : HasDerivAt G (fderiv ℝ (fun y=>g (t,y)) (x s) (v s)) s :=
      HasFDerivAt.comp_hasDerivAt s (l:=fun y=>g (t,y)) (f:=x)
        (((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) _).hasFDerivAt) HX
    have HJ : HasDerivAt j (fderiv ℝ (physicalEdgeJacobiVariation γ) (t,s) (0,1)) s :=
      variation_slice_right _ t s (J.differentiable (by norm_num) _)
    have H := (HG.clm_apply HJ).clm_apply (ode s hs)
    exact H
  have hb (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      fderiv ℝ F (t,s) (1,0)=D s (v s) (v s)+2*deriv B s := by
    let l := fderiv ℝ (fun y=>g (t,y)) (x s)
    let Z := fderiv ℝ (physicalEdgeJacobiVariation γ) (t,s) (0,1)
    let dg := fderiv ℝ g (t,x s)
    have hmap : HasDerivAt (fun q : ℝ=>(q,γ (q,s))) (1,j s) t :=
      HasDerivAt.prodMk (hasDerivAt_id t) (variation_slice_left γ t s (hγ.differentiable (by norm_num) _))
    have hgF : HasFDerivAt g dg ((fun q : ℝ => (q,γ (q,s))) t) :=
      (hg.differentiable (by norm_num) (t,x s)).hasFDerivAt
    have hg₁ : HasDerivAt (fun q=>g (q,γ (q,s))) (dg (1,j s)) t := by
      have H := HasFDerivAt.comp_hasDerivAt t (E:=EdgeMetric X) (l:=g) (l':=dg)
        (f:=fun q : ℝ=>(q,γ (q,s))) hgF hmap
      exact H
    have hD : D s=dg (1,0) :=
      (variation_slice_left g t (x s) (hg.differentiable (by norm_num) _)).deriv
    have hXX : HasFDerivAt (fun y=>g (t,y)) (dg.comp (ContinuousLinearMap.inr ℝ ℝ X)) (x s) :=
      (hg.differentiable (by norm_num) (t,x s)).hasFDerivAt.comp (x s)
        (hasFDerivAt_prodMk_right (𝕜:=ℝ) t (x s))
    have hsplit : dg (1,j s)=D s+l (j s) := by
      have E : ((1,j s):ℝ×X)=(1,0)+(0,j s) := by simp
      rw [E,map_add,hD]
      dsimp only [l]
      rw [hXX.fderiv]
      rfl
    rw [hsplit] at hg₁
    have hv : HasDerivAt (fun q=>physicalEdgeVelocity γ (q,s)) Z t := by
      have Q := variation_slice_left (physicalEdgeVelocity γ) t s
        (V.differentiable (by norm_num) (t,s))
      rw [actual_mixed_velocities_commute γ hγ t s] at Q
      exact Q
    have HF := ((hg₁.clm_apply hv).clm_apply hv)
    have Df := (variation_slice_left F t s (hF.differentiable (by norm_num) _)).unique HF
    have KB := K s hs (v s) (v s) (j s)
    change 2*G s (Γ (t,x s) (v s) (v s)) (j s)=
      l (v s) (v s) (j s)+l (v s) (v s) (j s)-l (j s) (v s) (v s) at KB
    have lSym (a b c : X) : l a b c=l a c b := by
      let w : ℝ→X := fun q=>x s+q • a
      have W : HasDerivAt w a 0 := by
        simpa [w] using ((hasDerivAt_id (0:ℝ)).smul_const a).const_add (x s)
      have Dg : DifferentiableAt ℝ (fun y : X=>g (t,y)) (x s) :=
        (hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) (x s)
      have H : HasFDerivAt (fun y : X=>g (t,y)) l (x s) := Dg.hasFDerivAt
      have E : x s=w 0 := by simp [w]
      have Q : HasDerivAt (fun q=>g (t,w q)) (l a) 0 := by
        have HH := HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (E:=EdgeMetric X)
          (l:=fun y : X=>g (t,y)) (l':=l) (f:=w) H W E
        exact HH
      have B' : HasDerivAt (fun q=>g (t,w q) b c) (l a b c) 0 := by
        simpa only [map_zero,add_zero] using
          ((Q.clm_apply (hasDerivAt_const 0 b)).clm_apply (hasDerivAt_const 0 c))
      have C' : HasDerivAt (fun q=>g (t,w q) c b) (l a c b) 0 := by
        simpa only [map_zero,add_zero] using
          ((Q.clm_apply (hasDerivAt_const 0 c)).clm_apply (hasDerivAt_const 0 b))
      exact B'.unique (C'.congr_of_eventuallyEq (Eventually.of_forall fun q=>hsymm (t,w q) b c))
    change fderiv ℝ F (t,s) (1,0)=
      ((D s+l (j s)) (v s)+G s Z) (v s)+G s (v s) Z at Df
    have BD := (hB s hs).deriv
    change deriv B s=l (v s) (j s) (v s)+G s Z (v s)+G s (j s) (-(Γ (t,x s) (v s) (v s))) at BD
    rw [map_neg,hsymm (t,x s) (j s) _,lSym (v s) (j s) (v s)] at BD
    rw [Df,hsymm (t,x s) (v s) Z]
    have L (p q : EdgeMetric X) (z : X) : (p+q) z=p z+q z := rfl
    have A (p q : X→L[ℝ] ℝ) (z : X) : (p+q) z=p z+q z := rfl
    simp only [L,A]
    linarith only [KB,BD]
  have hbC : ContDiff ℝ 1 B := by
    exact ((hg.comp ((contDiff_const.prodMk contDiff_id).comp
      (show ContDiff ℝ 1 (fun s=>x s) from (hγ.of_le (by norm_num)).comp
        (contDiff_const.prodMk contDiff_id)))).clm_apply
        (J.comp (contDiff_const.prodMk contDiff_id))).clm_apply
        (V.comp (contDiff_const.prodMk contDiff_id))
  have hI : IntervalIntegrable (deriv B) volume 0 1 :=
    (hbC.continuous_deriv (by norm_num)).intervalIntegrable _ _
  have j0 (s : ℝ) (h : ∀ q,γ (q,s)=γ (t,s)) : j s=0 := by
    have C := variation_slice_left γ t s (hγ.differentiable (by norm_num) _)
    have H : (fun q=>γ (q,s))=fun _=>γ (t,s) := funext h
    rw [H] at C
    exact C.unique (hasDerivAt_const _ _)
  have b0 : B 0=0 := by
    change G 0 (j 0) (v 0)=0
    rw [j0 0 (fun q=>(ends q).1.trans (ends t).1.symm),map_zero]
    rfl
  have b1 : B 1=0 := by
    change G 1 (j 1) (v 1)=0
    rw [j0 1 (fun q=>(ends q).2.trans (ends t).2.symm),map_zero]
    rfl
  have BT : (∫ s in (0:ℝ)..1,deriv B s)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _=>(hbC.differentiable (by norm_num) s).hasDerivAt) hI,b0,b1,sub_zero]
  have hDcont : Continuous (fun s=>D s (v s) (v s)) := by
    have dg := (hg.fderiv_right (by norm_num : (0:ℕ∞ω)+1≤1)).continuous
    have hx : Continuous x := hγ.continuous.comp (continuous_const.prodMk continuous_id)
    have gv : Continuous v := V.continuous.comp (continuous_const.prodMk continuous_id)
    have E : D=fun s=>fderiv ℝ g (t,x s) ((1,0):ℝ×X) := by
      funext s
      exact (variation_slice_left g t (x s) (hg.differentiable (by norm_num) _)).deriv
    rw [E]
    exact (((dg.comp (continuous_const.prodMk hx)).clm_apply continuous_const).clm_apply gv).clm_apply gv
  have SE : (∫ s in (0:ℝ)..1,fderiv ℝ F (t,s) (1,0))=∫ s in (0:ℝ)..1,D s (v s) (v s) := by
    calc
      _ = ∫ s in (0:ℝ)..1,D s (v s) (v s)+2*deriv B s := by
        apply intervalIntegral.integral_congr
        intro s hs
        exact hb s (by simpa only [uIcc_of_le zero_le_one] using hs)
      _ = _ := by
        rw [intervalIntegral.integral_add (hDcont.intervalIntegrable _ _) (hI.const_mul _),
          intervalIntegral.integral_const_mul,BT,mul_zero,add_zero]
  rw [SE] at hF'
  exact hF'

#print axioms actual_geodesic_energy_metric_first_variation
end
end SAQG.Sections.Gravity.ReggeInterpolation
