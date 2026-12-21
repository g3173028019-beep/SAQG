import Gravity.ReggeQuadraticNormalChart
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Actual §8 ll.2170–2182: the quadratic chart of the very same sampled
metric has an honest smooth local inverse and a genuinely C² pulled-back
metric with zero first derivative and quadratic (rather than assumed)
normal-coordinate estimates. Uniform moving mesh reattachment remains
separate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar GeodesicBVP

theorem quadraticMetricChart_has_actual_smooth_inverse (γ : Connection Coord) (c : Coord) :
    ∃ e : OpenPartialHomeomorph Coord Coord,
      0∈e.source ∧ (e : Coord→Coord)=quadraticMetricChart γ c ∧
      ContDiffAt ℝ ∞ e.symm c := by
  let f := quadraticMetricChart γ c
  have h : ContDiff ℝ ∞ f := quadraticMetricChart_smooth γ c ∞
  let I : Coord ≃L[ℝ] Coord := ContinuousLinearEquiv.refl ℝ Coord
  have d : fderiv ℝ f 0=(I : Coord→L[ℝ]Coord) := by
    apply ContinuousLinearMap.ext
    intro u
    change fderiv ℝ (quadraticMetricChart γ c) 0 u=u
    rw [quadraticMetricChart_differential]
    simp [symConnectionAt]
  have D : HasFDerivAt f (I : Coord→L[ℝ]Coord) 0 := by
    rw [←d]
    exact (h.differentiable (by simp) 0).hasFDerivAt
  have Q : ContDiffAt ℝ ∞ f 0 := h.contDiffAt
  let e := Q.toOpenPartialHomeomorph f D (by simp)
  refine ⟨e,Q.mem_toOpenPartialHomeomorph_source D (by simp),rfl,?_⟩
  have ee : ContDiffAt ℝ ∞ e.symm (f 0) := Q.to_localInverse D (by simp)
  rwa [show f 0=c from quadraticMetricChart_zero γ c] at ee

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

def PhysicalGeodesicHistory.quadraticPullback
    (G : PhysicalGeodesicHistory R) (t : ℝ) (c x : Coord) : EdgeMetric Coord :=
  let f := quadraticMetricChart (G.Γ (t,c)) c
  let J := fderiv ℝ f x
  (G.g (t,f x)).bilinearComp J J

theorem PhysicalGeodesicHistory.quadraticPullback_apply
    (G : PhysicalGeodesicHistory R) (t : ℝ) (c x u v : Coord) :
    G.quadraticPullback t c x u v=G.quadraticPullbackEval t c x u v := rfl

theorem PhysicalGeodesicHistory.quadraticPullback_center_metric
    (G : PhysicalGeodesicHistory R) (t : ℝ) (c : Coord) :
    G.quadraticPullback t c 0=G.g (t,c) := by
  ext u v
  rw [PhysicalGeodesicHistory.quadraticPullback_apply,PhysicalGeodesicHistory.quadraticPullbackEval]
  simp [quadraticMetricChart_differential,symConnectionAt]

theorem PhysicalGeodesicHistory.quadraticPullback_component_smoothAt
    (G : PhysicalGeodesicHistory R) (t : ℝ) (c x u v : Coord) (n : WithTop ℕ∞)
    (base : ContDiffAt ℝ n (fun y=>G.g (t,y)) (quadraticMetricChart (G.Γ (t,c)) c x)) :
    ContDiffAt ℝ n (fun y=>G.quadraticPullbackEval t c y u v) x := by
  let f := quadraticMetricChart (G.Γ (t,c)) c
  let J := fderiv ℝ f
  have hs : ContDiff ℝ n f := quadraticMetricChart_smooth _ _ n
  have hj : ContDiff ℝ n J :=
    (quadraticMetricChart_smooth (G.Γ (t,c)) c (n+1)).fderiv_right (le_refl _)
  have hu : ContDiff ℝ n (fun y=>J y u) := hj.clm_apply contDiff_const
  have hv : ContDiff ℝ n (fun y=>J y v) := hj.clm_apply contDiff_const
  have hb := base.comp x hs.contDiffAt
  exact (hb.clm_apply hu.contDiffAt).clm_apply hv.contDiffAt

theorem PhysicalGeodesicHistory.quadraticPullback_component_true_fderiv_zero
    (G : PhysicalGeodesicHistory R) (t : ℝ) (c u v : Coord)
    (hg : ContDiffAt ℝ 1 (fun y=>G.g (t,y)) c) :
    fderiv ℝ (fun y=>G.quadraticPullbackEval t c y u v) 0=0 := by
  have hb : ContDiffAt ℝ 1 (fun y=>G.g (t,y)) (quadraticMetricChart (G.Γ (t,c)) c 0) := by
    simpa only [quadraticMetricChart_zero] using hg
  have h := (G.quadraticPullback_component_smoothAt t c 0 u v 1 hb).differentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro e
  have line := ((hasDerivAt_id (0:ℝ)).smul_const e)
  have hLine := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  have hZ := G.quadraticPullback_first_jet_zero t c e u v (hg.differentiableAt (by simp))
  change (fderiv ℝ (fun y=>G.quadraticPullbackEval t c y u v) 0) e=(0:ℝ)
  simpa only [one_smul] using hLine.unique hZ

private theorem smaller_closed_ball_of_nhds {U : Set Coord} (hU : U∈𝓝 (0:Coord)) :
    ∃ r>0,closedBall (0:Coord) r⊆U := by
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨d/2,half_pos hd,(closedBall_subset_ball (half_lt_self hd)).trans h⟩

/-- Both original normal-coordinate estimates for each actual physical
metric component. The same constant works on all smaller balls. -/
theorem PhysicalGeodesicHistory.quadraticPullback_component_actual_normal_bounds
    (G : PhysicalGeodesicHistory R) (t : ℝ) (c u v : Coord)
    (hg : ContDiffAt ℝ 2 (fun y=>G.g (t,y)) c) :
    ∃ r>0,∃ K≥0,∀ x∈closedBall (0:Coord) r,
      |G.quadraticPullbackEval t c x u v-G.g (t,c) u v|≤K*‖x‖^2 ∧
      ‖fderiv ℝ (fun y=>G.quadraticPullbackEval t c y u v) x‖≤K*‖x‖ := by
  let f := fun y=>G.quadraticPullbackEval t c y u v
  have hbase : ContDiffAt ℝ 2 (fun y=>G.g (t,y)) (quadraticMetricChart (G.Γ (t,c)) c 0) := by simpa using hg
  have h := G.quadraticPullback_component_smoothAt t c 0 u v 2 hbase
  obtain ⟨U,hU,hS⟩ := h.contDiffOn (le_refl _) (by norm_num)
  obtain ⟨V,hVU,hV,h0⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨r,hr,sub⟩ := smaller_closed_ball_of_nhds (hV.mem_nhds h0)
  let B := closedBall (0:Coord) r
  have hs : ContDiffOn ℝ 2 f V := hS.mono hVU
  have hds := hs.fderiv_of_isOpen hV (by norm_num : (1:WithTop ℕ∞)+1≤2)
  obtain ⟨K,KL⟩ := (hds.mono sub).exists_lipschitzOnWith (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  have h₀ : (0:Coord)∈B := mem_closedBall_self hr.le
  have d0 : fderiv ℝ f 0=0 := G.quadraticPullback_component_true_fderiv_zero t c u v (hg.of_le (by norm_num))
  have hGrad (x : Coord) (hx : x∈B) : ‖fderiv ℝ f x‖≤(K:ℝ)*‖x‖ := by
    have E := KL.dist_le_mul x hx 0 h₀
    simpa only [d0,dist_zero_right] using E
  refine ⟨r,hr,K,K.coe_nonneg,fun x hx=>⟨?_,hGrad x hx⟩⟩
  let C := closedBall (0:Coord) ‖x‖
  have hxc : x∈C := by simp [C]
  have h0c : (0:Coord)∈C := mem_closedBall_self (norm_nonneg _)
  have sm : C⊆B := closedBall_subset_closedBall (by simpa only [mem_closedBall,dist_zero_right] using hx)
  have hh := (convex_closedBall (0:Coord) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (f:=f) (C:=(K:ℝ)*‖x‖)
    (fun y hy=>((hs y (sub (sm hy))).differentiableWithinAt (by simp)).differentiableAt
      (hV.mem_nhds (sub (sm hy))))
    (fun y hy=>(hGrad y (sm hy)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [C,mem_closedBall,dist_zero_right] using hy) K.coe_nonneg))
    h0c hxc
  have hc : f 0=G.g (t,c) u v := by
    rw [show f 0=G.quadraticPullback t c 0 u v from rfl,G.quadraticPullback_center_metric]
  rw [hc] at hh
  simpa only [f,sub_zero,pow_two,mul_assoc,Real.norm_eq_abs] using hh

/-- On a single common neighborhood all sixteen coordinate components
obey the first-order derivative and second-order metric size bounds. -/
theorem PhysicalGeodesicHistory.quadraticPullback_actual_normal_bounds
    (G : PhysicalGeodesicHistory R) (t : ℝ) (c : Coord)
    (hg : ContDiffAt ℝ 2 (fun y=>G.g (t,y)) c) :
    ∃ r>0,∃ K≥0,∀ x∈closedBall (0:Coord) r,∀ i j : Fin 4,
      |G.quadraticPullbackEval t c x (axis i) (axis j)-G.g (t,c) (axis i) (axis j)|≤K*‖x‖^2 ∧
      ‖fderiv ℝ (fun y=>G.quadraticPullbackEval t c y (axis i) (axis j)) x‖≤K*‖x‖ := by
  let F (p : Fin 4×Fin 4) := G.quadraticPullback_component_actual_normal_bounds t c (axis p.1) (axis p.2) hg
  choose r hr K hk h using F
  let I := (Finset.univ : Finset (Fin 4×Fin 4))
  have I0 : I.Nonempty := Finset.univ_nonempty
  let rv := I.inf' I0 r
  let kvar := ∑ p∈I,K p
  refine ⟨rv,?_,kvar,Finset.sum_nonneg (fun p _=>hk p),?_⟩
  · exact (Finset.lt_inf'_iff I0).mpr (fun p _=>hr p)
  · intro x hx i j
    let p : Fin 4×Fin 4 := (i,j)
    have hi : p∈I := Finset.mem_univ _
    have hb := h p x (closedBall_subset_closedBall (Finset.inf'_le r hi) hx)
    have leK : K p≤kvar := Finset.single_le_sum (fun p _=>hk p) hi
    exact ⟨hb.1.trans (mul_le_mul_of_nonneg_right leK (sq_nonneg _)),
      hb.2.trans (mul_le_mul_of_nonneg_right leK (norm_nonneg _))⟩

#print axioms quadraticMetricChart_has_actual_smooth_inverse
#print axioms PhysicalGeodesicHistory.quadraticPullback_center_metric
#print axioms PhysicalGeodesicHistory.quadraticPullback_component_smoothAt
#print axioms PhysicalGeodesicHistory.quadraticPullback_component_true_fderiv_zero
#print axioms PhysicalGeodesicHistory.quadraticPullback_component_actual_normal_bounds
#print axioms PhysicalGeodesicHistory.quadraticPullback_actual_normal_bounds
end SAQG.Sections.Gravity.ReggeInterpolation
