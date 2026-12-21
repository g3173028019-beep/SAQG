import Gravity.ReggeActualQuadraticMetricControl

/-! On compact parameters the actual Koszul-centred family has uniform
normal-coordinate coefficient bounds. This works for the sampled smooth
metric, with joint regularity of its true connection. It does not
identify an arbitrary charted simplicial registry or assert its limit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar GeodesicBVP

abbrev NormalChartParameters := ℝ×Coord
abbrev NormalChartFamily := NormalChartParameters×Coord

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem PhysicalGeodesicHistory.quadraticPullback_joint_component_C2
    (G : PhysicalGeodesicHistory R) (u v : Coord)
    (hg : ContDiff ℝ 2 G.g) (hΓ : ContDiff ℝ 2 G.Γ) :
    ContDiff ℝ 2 (fun p : NormalChartFamily=>G.quadraticPullbackEval p.1.1 p.1.2 p.2 u v) := by
  let γ := fun p : NormalChartFamily=>G.Γ p.1
  let φ := fun p : NormalChartFamily=>quadraticMetricChart (γ p) p.1.2 p.2
  let J (w : Coord) := fun p : NormalChartFamily=>w-symConnectionAt (γ p) p.2 w
  have γs : ContDiff ℝ 2 γ := hΓ.comp contDiff_fst
  have φs : ContDiff ℝ 2 φ :=
    ((contDiff_snd.comp contDiff_fst).add contDiff_snd).sub
      (((γs.clm_apply contDiff_snd).clm_apply contDiff_snd).const_smul (1/2:ℝ))
  have Js (w : Coord) : ContDiff ℝ 2 (J w) :=
    contDiff_const.sub
      (((γs.clm_apply contDiff_snd).clm_apply contDiff_const).add
        ((γs.clm_apply contDiff_const).clm_apply contDiff_snd) |>.const_smul (1/2:ℝ))
  have hs : ContDiff ℝ 2 (fun p : NormalChartFamily=>G.g (p.1.1,φ p)) :=
    hg.comp ((contDiff_fst.comp contDiff_fst).prodMk φs)
  have he : (fun p : NormalChartFamily=>G.quadraticPullbackEval p.1.1 p.1.2 p.2 u v)=
      (fun p=>G.g (p.1.1,φ p) (J u p) (J v p)) := by
    funext p
    simp only [PhysicalGeodesicHistory.quadraticPullbackEval,quadraticMetricChart_differential]
    rfl
  rw [he]
  exact (hs.clm_apply (Js u)).clm_apply (Js v)

private theorem compact_parameter_zero_first_jet_estimates
    (f : NormalChartFamily→ℝ) (hf : ContDiff ℝ 2 f)
    (K : Set NormalChartParameters) (hK : IsCompact K)
    (hz : ∀ a∈K,fderiv ℝ (fun x=>f (a,x)) 0=0) :
    ∃ L≥0,∀ a∈K,∀ x∈closedBall (0:Coord) 1,
      |f (a,x)-f (a,0)|≤L*‖x‖^2 ∧
      ‖fderiv ℝ (fun q=>f (a,q)) x‖≤L*‖x‖ := by
  obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall (0:NormalChartParameters)
  let D := closedBall (0:NormalChartFamily) (max r 1)
  have B (a : NormalChartParameters) (ha : a∈K) (x : Coord) (hx : x∈closedBall (0:Coord) 1) :
      (a,x) ∈ D := by
    change dist (a,x) 0≤max r 1
    have hb : dist a 0≤r := mem_closedBall.mp (hr ha)
    have hxb : dist x 0≤1 := mem_closedBall.mp hx
    change dist (a,x) ((0,0):NormalChartFamily)≤max r 1
    rw [Prod.dist_eq]
    exact max_le_max hb hxb
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨L,hL⟩ := (hd.contDiffOn (s:=D)).exists_lipschitzOnWith (by simp)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  have zB : (0:Coord) ∈ closedBall (0:Coord) 1 := mem_closedBall_self zero_le_one
  have hf' : Differentiable ℝ f := hf.differentiable (by simp)
  have same (a : NormalChartParameters) (x w : Coord) :
      fderiv ℝ (fun y=>f (a,y)) x w = fderiv ℝ f (a,x) (0,w) := by
    have h := (hf' (a,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) a x)
    change fderiv ℝ (f ∘ Prod.mk a) x w = _
    rw [h.fderiv]
    rfl
  have hd' (a : NormalChartParameters) (ha : a∈K) (x : Coord) (hx : x∈closedBall (0:Coord) 1) :
      ‖fderiv ℝ (fun q=>f (a,q)) x‖≤(L:ℝ)*‖x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [same a x w]
    let Δ := fderiv ℝ f (a,x)-fderiv ℝ f (a,0)
    have z : fderiv ℝ f (a,0) (0,w)=0 := by
      rw [←same,hz a ha]
      rfl
    have dx : Δ (0,w)=fderiv ℝ f (a,x) (0,w) := by
      change fderiv ℝ f (a,x) (0,w)-fderiv ℝ f (a,0) (0,w)=_
      rw [z,sub_zero]
    have Dn : ‖Δ‖≤(L:ℝ)*‖x‖ := by
      have en := hL.dist_le_mul (a,x) (B a ha x hx) (a,0) (B a ha 0 zB)
      change dist (fderiv ℝ f (a,x)) (fderiv ℝ f (a,0))≤(L:ℝ)*dist (a,x) (a,0) at en
      rw [Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg x)] at en
      simpa only [Δ,dist_eq_norm] using en
    have Pn : ‖((0:NormalChartParameters),w)‖=‖w‖ := by
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg w)]
    rw [←dx]
    exact (Δ.le_opNorm (0,w)).trans (by rw [Pn]; exact mul_le_mul_of_nonneg_right Dn (norm_nonneg _))
  refine ⟨L,L.coe_nonneg,?_⟩
  intro a ha x hx
  let U := closedBall (0:Coord) ‖x‖
  have xU : x∈U := by simp [U]
  have zU : (0:Coord)∈U := mem_closedBall_self (norm_nonneg _)
  have sU : U⊆closedBall (0:Coord) 1 :=
    closedBall_subset_closedBall (by simpa only [mem_closedBall,dist_zero_right] using hx)
  refine ⟨?_,hd' a ha x hx⟩
  have A (y : Coord) (_ : y∈U) : DifferentiableAt ℝ (fun q=>f (a,q)) y :=
    ((hf' (a,y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜:=ℝ) a y)).differentiableAt
  have E := (convex_closedBall (0:Coord) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    A (fun y hy=>(hd' a ha y (sU hy)).trans
      (mul_le_mul_of_nonneg_left (by simpa [U,mem_closedBall,dist_zero_right] using hy) L.coe_nonneg))
    zU xU
  simpa only [Real.norm_eq_abs,sub_zero,pow_two,mul_assoc] using E

/-- Uniform in the compact chosen physical time/center parameters, with
one constant for all sixteen original metric entries. Restrict the unit
ball to the actual local inverse neighborhood when using as a chart. -/
theorem PhysicalGeodesicHistory.quadraticPullback_uniform_compact_parameters
    (G : PhysicalGeodesicHistory R) (K : Set NormalChartParameters) (hK : IsCompact K)
    (hg : ContDiff ℝ 2 G.g) (hΓ : ContDiff ℝ 2 G.Γ) :
    ∃ C≥0,∀ a∈K,∀ x∈closedBall (0:Coord) 1,∀ i j : Fin 4,
      |G.quadraticPullbackEval a.1 a.2 x (axis i) (axis j)-G.g a (axis i) (axis j)|≤C*‖x‖^2 ∧
      ‖fderiv ℝ (fun y=>G.quadraticPullbackEval a.1 a.2 y (axis i) (axis j)) x‖≤C*‖x‖ := by
  let F (p : Fin 4×Fin 4) := fun a : NormalChartFamily=>
    G.quadraticPullbackEval a.1.1 a.1.2 a.2 (axis p.1) (axis p.2)
  have s (p : Fin 4×Fin 4) : ContDiff ℝ 2 (F p) :=
    G.quadraticPullback_joint_component_C2 _ _ hg hΓ
  have d0 (p : Fin 4×Fin 4) (a : NormalChartParameters) (_ : a∈K) :
      fderiv ℝ (fun y=>F p (a,y)) 0=0 :=
    G.quadraticPullback_component_true_fderiv_zero a.1 a.2 _ _
      (hg.of_le (by norm_num) |>.comp (contDiff_const.prodMk contDiff_id) |>.contDiffAt)
  let B (p : Fin 4×Fin 4) := compact_parameter_zero_first_jet_estimates (F p) (s p) K hK (d0 p)
  choose C hC hB using B
  let D := ∑ p : Fin 4×Fin 4,C p
  refine ⟨D,Finset.sum_nonneg (fun p _=>hC p),?_⟩
  intro a ha x hx i j
  let p : Fin 4×Fin 4 := (i,j)
  have fact := hB p a ha x hx
  have c0 : F p (a,0)=G.g a (axis i) (axis j) := by
    rw [show F p (a,0)=G.quadraticPullback a.1 a.2 0 (axis i) (axis j) from rfl,
      G.quadraticPullback_center_metric]
  have B1 : |G.quadraticPullbackEval a.1 a.2 x (axis i) (axis j)-G.g a (axis i) (axis j)|≤C p*‖x‖^2 := by
    rw [c0] at fact
    exact fact.1
  have leC : C p≤D := Finset.single_le_sum (fun p _=>hC p) (Finset.mem_univ _)
  exact ⟨B1.trans (mul_le_mul_of_nonneg_right leC (sq_nonneg _)),
    fact.2.trans (mul_le_mul_of_nonneg_right leC (norm_nonneg _))⟩

#print axioms PhysicalGeodesicHistory.quadraticPullback_joint_component_C2
#print axioms PhysicalGeodesicHistory.quadraticPullback_uniform_compact_parameters
end SAQG.Sections.Gravity.ReggeInterpolation
