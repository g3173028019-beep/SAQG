import Atlas8Linear

/-! §8. One constant family, uniform in the level, center, frame and
partition. Read the true edge tube at the old hinge scale a₀. The recharted
scale is b a₀, so its speed coefficient is divided by b. This distinction
prevents accidentally assuming that the two meshes have identical sizes. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory AffineStar SimplexStokes GeodesicBVP GeodesicRescaled
open scoped BigOperators Topology ContDiff Function
noncomputable section
set_option maxHeartbeats 9800000
set_option synthInstance.maxSize 840
variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
  {G : PhysicalGeodesicHistory R} {t : ℝ} {T₀ N C b μ : ℝ}
  {φ : Coord→ℝ} {z : ∀ n,H n→Ref 2} {a : ℕ→ℝ}

theorem ActualPartialStarPhysicalData.mono_radius_tolerance
    {n : ℕ} {K : Q n→Prop} {Ξ : Coord→Coord}
    {P : ActualOrientedLocalMesh R n K Ξ} {h : {h : H n // OriginalFullStarRetained R n K h}}
    {g : Coord→EdgeMetric Coord} {x : Coord} {s r d δ : ℝ} {B : ActualPartialPhysicalConstants}
    (Y : ActualPartialStarPhysicalData P G t h g x s r d B) (le : d≤δ) :
    Nonempty (ActualPartialStarPhysicalData P G t h g x s r δ B) :=
  ⟨⟨Y.aPos,Y.star,Y.strict,Y.sign,Y.primitive,Y.coefficient,Y.tangentDet,Y.frozen,
    Y.affine,Y.affineSym,Y.ball.trans le,Y.baseNear,Y.increment,Y.tail,Y.realPath,Y.area,Y.areaD,Y.linear⟩⟩

private theorem fitted_quadratic_budget (W ε : ℝ) (W0 : 0≤W) (ep : 0<ε) :
    ∃ d>0,∀ r>0,r ≤ d → r ≤ 1 ∧ W*r^2≤ε := by
  have p : 0<W+1 := by positivity
  exact ⟨min 1 (ε/(W+1)),lt_min one_pos (div_pos ep p),fun r rp h=>by
    have h1 := h.trans (min_le_left _ _)
    have h2 := (le_div_iff₀ p).1 (h.trans (min_le_right _ _))
    have h3 := mul_le_mul_of_nonneg_left (show r^2≤r by nlinarith only [rp.le,h1]) W0
    exact ⟨h1,by nlinarith only [rp.le,h2,h3]⟩⟩

theorem fitted_star_family
    (A : UniformCausalShape R) (Cp : 0<C) (bp : 0<b) (μp : 0<μ)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C)
    (hz : ∀ n h,z n h∈solid 2)
    (vanish : Tendsto a atTop (𝓝 0)) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (compact : HasCompactSupport φ) (hg : ContDiff ℝ 2 G.g) (hΓ : ContDiff ℝ 2 G.Γ)
    (ht : |t|≤T₀) (W : ActualCommonPrimitiveChart G.Γ G.g T₀ N 1 1)
    (bound : ∀ n q,∀ x∈(R.cell n q).S.physicalSimplex,‖x‖≤N) :
    ∃ B : ActualPartialPhysicalConstants,∀ δ>0,∃ r₀>0,∀ r>0,r≤r₀→
      ∀ c∈tsupport φ,∀ J : Coord≃L[ℝ]Coord,‖(J.symm : Coord→L[ℝ]Coord)‖≤2 →
      G.g (t,c)=chartPullbackEdgeMetric (J : Coord→L[ℝ]Coord) flatPairContinuous →
      ∀ (m D τ : ℝ) (X : ActualNormalizedLocalFields G t c J m D r τ)
        (L : ∀ n,FittedMesh R n c X.Ξ r C b μ),
      ∀ᶠ n in atTop,∀ h : {h : H n // OriginalFullStarRetained R n (originalCellInCollar R n c (r/8)) h},
      Nonempty (ActualPartialStarPhysicalData (L n).P G t h (G.normalizedMasterMetric t c J)
        (X.Ξ (R.hingeSample z n h.1)) (b*(R.registry n).localHingeScale h.1) r δ B) := by
  classical
  let K : Set NormalChartParameters := {t}×ˢtsupport φ
  have kC : IsCompact K := isCompact_singleton.prod compact
  obtain ⟨D,D0,master⟩ := G.normalizedMasterMetric_compact_bounds K kC hg hΓ
  obtain ⟨H₂,H₂0,second⟩ := G.actual_normalized_master_uniform_axis_second K kC hg hΓ
  obtain ⟨lam,lp,lower⟩ := actual_flat_lorentz_bounded_below
  let m₀ := lam/2
  have mp : 0<m₀ := half_pos lp
  have low (v : Coord) : (2*m₀)*‖v‖≤‖flatPairContinuous v‖ := by
    rw [show 2*m₀=lam by unfold m₀; ring]; exact lower v
  obtain ⟨eND,eNDp,nd⟩ := physical_frozen_metric_nondeg_near_flat
  obtain ⟨Cg,γ,Ab,γp,Ab0,primitive⟩ := uniform_retained_primitive A C b μ Cp bp μp shape
  let m1 := μ/(81*C^2)
  let Nn := (Real.sqrt (85/1000:ℝ))⁻¹*(‖tilt‖+(3^2*‖flatPairContinuous‖*‖tilt‖)/m1)
  let Nco := Real.sqrt (3^2/m1)
  let Rest := max 2 (max Nn Nco)
  let Λ := 2/b
  let Rb := Λ+1
  let Ksp := 2*(W.U.A+W.U.R+1)/b
  let KΓ := 3*D/(2*m₀)+2*D
  let M := ‖flatPairContinuous‖+m₀
  have cap : 0≤W.U.A+W.U.R := add_nonneg W.U.A_nonneg W.U.R_nonneg
  have mh : 0<m1 := by unfold m1; positivity
  have hn : 0≤Nn := by unfold Nn; positivity
  have hc : 0≤Nco := by unfold Nco; positivity
  have RS : 0≤Rest := by unfold Rest; positivity
  have hl : 0≤Λ := by unfold Λ; positivity
  have hrb : 0≤Rb := by unfold Rb; positivity
  have hk : 0≤Ksp := by unfold Ksp; positivity
  have hkΓ : 0≤KΓ := by unfold KΓ; positivity
  have hm : 0≤M := by unfold M; positivity
  obtain ⟨ε,ep,δ₀,δ₀p,B,_,_,_,_,pop⟩ := uniform_retained_star_physical_data R A.maxStar Cg γ Ab Rest
    D (D*Rb) (16*H₂*Rb^2) Ksp KΓ M (C*2*b) Nn Nco (16*H₂*Rb) Λ
    γp Ab0 RS D0 (by positivity) (by positivity) hk hkΓ hm (by positivity) hn hc (by positivity) hl
  refine ⟨B,?_⟩
  intro δ δp
  let d := min δ δ₀
  have dp : 0<d := lt_min δp δ₀p
  obtain ⟨r₀,r₀p,small⟩ := fitted_quadratic_budget (D+B.Step) (min d (min ε (min eND m₀)))
    (add_nonneg D0 B.Step0) (lt_min dp (lt_min ep (lt_min eNDp mp)))
  refine ⟨r₀,r₀p,?_⟩
  intro r rp rr c ct J Jinv frame m D' τ X L
  obtain ⟨r1,full⟩ := small r rp rr
  have M1 := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right B.Step0 : D≤D+B.Step) (sq_nonneg r)).trans
    (full.trans (min_le_right _ _))
  have fitε := M1.trans (min_le_left _ _)
  have fitN := (M1.trans (min_le_right _ _)).trans (min_le_left _ _)
  have fitm := (M1.trans (min_le_right _ _)).trans (min_le_right _ _)
  have budget := full.trans (min_le_left _ _)
  let g := G.normalizedMasterMetric t c J
  let Γ' := actualChartConnectionField (G.normalizedMasterChart t c J) (fun x=>G.Γ (t,x))
  have kin : (t,c)∈K := ⟨mem_singleton _,ct⟩
  obtain ⟨cg,_,jet⟩ := master (t,c) kin J Jinv frame
  have control (y : Coord) (hy : y∈closedBall (0:Coord) (r/2)) :
      ‖g y-flatPairContinuous‖≤D*‖y‖^2 ∧ (∀ v,‖fderiv ℝ g y v‖≤D*r*‖v‖) ∧ ‖g y-flatPairContinuous‖≤m₀ := by
    have yn : ‖y‖≤r := by
      have hx : ‖y‖≤r/2 := by simpa only [mem_closedBall_iff_norm,sub_zero] using hy
      linarith only [hx,rp]
    obtain ⟨t1,t2⟩ := jet y (closedBall_subset_closedBall (by linarith only [r1]) hy)
    exact ⟨t1,fun v=>(t2 v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left yn D0) (norm_nonneg _)),
      t1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) yn 2) D0).trans fitm)⟩
  have As : ∀ᶠ n in atTop,a n≤W.δ := vanish.eventually (ge_mem_nhds W.positive)
  have ab : Tendsto (fun n=>b*a n) atTop (𝓝 0) := by simpa only [mul_zero] using vanish.const_mul b
  have Bs : ∀ᶠ n in atTop,b*a n≤r := ab.eventually (ge_mem_nhds rp)
  have Cs : ∀ᶠ n in atTop,Rb*(b*a n)≤r/4 := by
    have h := ab.const_mul Rb
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by positivity))
  have Ds : ∀ᶠ n in atTop,a n*(W.U.A+W.U.R)≤r/8 := by
    have h := vanish.mul_const (W.U.A+W.U.R)
    rw [zero_mul] at h
    exact h.eventually (ge_mem_nhds (by positivity))
  have Es : ∀ᶠ n in atTop,Ksp*(b*a n)*(KΓ*r)≤1 := by
    have h := (ab.const_mul Ksp).mul_const (KΓ*r)
    rw [mul_zero,zero_mul] at h
    exact h.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [As,Bs,Cs,Ds,Es] with n ha hb hc' hd he h
  let P := (L n).P
  let h₀ := h.1
  let a₀ := (R.registry n).localHingeScale h₀
  let s := b*a₀
  let I := P.rechartedIncidence h₀ h.2
  let x := X.Ξ (R.hingeSample z n h₀)
  let patch := closedBall x (Rb*s)
  have a₀p : 0<a₀ := (R.registry n).localHingeScale_pos h₀
  have a₀le : a₀≤a n := (R.face n).localHingeScale_le_global_max (R.registry n) (a n) (hs n) h₀
  have sp : 0<s := mul_pos bp a₀p
  have sle : s≤b*a n := mul_le_mul_of_nonneg_left a₀le bp.le
  have sr : s≤r := sle.trans hb
  have scale (i : Fin (((R.registry n).walk h₀).length)) :
      (I i).after.h=b*((R.registry n).indexedIncidence h₀ i).after.h := by
    rw [P.original_active_incidence_after_chart h₀ h.2 i,(L n).scale,original_active_incidence_after_source h₀ h.2 i]
  have sz (i : Fin (((R.registry n).walk h₀).length)) : (I i).after.h≤s := by
    rw [scale i]
    exact mul_le_mul_of_nonneg_left ((R.registry n).indexedAfter_size_le_hingeScale h₀ i) bp.le
  have ratio (i : Fin (((R.registry n).walk h₀).length)) : s≤C*(I i).after.h := by
    rw [scale i]
    exact (mul_le_mul_of_nonneg_left ((R.registry n).indexedAfter_hinge_scale_ratio (R.face n) C Cp.le
      (shape n) h₀ i) bp.le).trans_eq (by ring)
  obtain ⟨star,_,gram,coeff⟩ := primitive P G h₀ h.2 (L n).scale (L n).coercive (L n).drift
  obtain ⟨det,tan,rest,normal,conormal⟩ := P.actual_rest_population_from_retained_lower_margins h₀ h.2
    s C μ sp Cp μp (L n).coercive sz ratio
  obtain ⟨xB,_,collar,along⟩ := P.actual_active_sample_and_straight_collar G t c J m D' r τ X rp
    h₀ h.2 z (hz n h₀) b (C*2*b) Nn Nco bp (by positivity) hn hc (L n).scale (L n).shape normal conormal
  have ball : patch⊆closedBall (0:Coord) (r/2) := by
    intro y hy
    rw [mem_closedBall_iff_norm,sub_zero]
    have sm := (mul_le_mul_of_nonneg_left sle hrb).trans hc'
    have xy : ‖y-x‖≤Rb*s := mem_closedBall_iff_norm.mp hy
    exact (norm_le_norm_sub_add y x).trans (by linarith only [xy,sm,xB])
  obtain ⟨close,cont,diff,errs⟩ := actual_normal_patch_physical_estimates g cg x s r Rb D H₂ sp.le rp.le hrb D0 H₂0 ball
    (fun y hy=>⟨(control y hy).1,(control y hy).2.1⟩)
    (fun i j y hy=>second (t,c) kin J Jinv i j y (closedBall_subset_closedBall (by linarith only [r1]) hy))
  have tubes (i : Fin (((R.registry n).walk h₀).length)) (j k : Vtx) :
      ActualRetainedEdgeNormalTube P G h₀ h.2 t g Γ' (Ksp*s) (KΓ*r) M i j k := by
    let S := ((R.registry n).indexedIncidence h₀ i).after
    let q := originalActiveIncidenceAfterCarrier h₀ h.2 i
    have old : (R.cell n q.1).S=S := original_active_incidence_after_source h₀ h.2 i
    have v : S.vertex j∈convexHull ℝ (Set.range S.vertex) := subset_convexHull ℝ _ ⟨j,rfl⟩
    have src : S.vertex j∈Metric.ball c (r/8) := q.2 (by rw [old]; exact S.simplex_subset_ball v)
    have bn : ‖S.vertex j‖≤N := bound n q.1 _ (by rw [old,S.physicalSimplex_eq_registeredHull]; exact v)
    have collar : ‖S.vertex j-c‖+a₀*(W.U.A+W.U.R)<r/4 := by
      have h1 : ‖S.vertex j-c‖<r/8 := by simpa only [mem_ball,dist_eq_norm] using src
      linarith only [h1,(mul_le_mul_of_nonneg_right a₀le cap).trans hd]
    have g1 : ContDiff ℝ 1 (fun y=>G.g (t,y)) := (hg.of_le (by norm_num : (1:ℕ∞ω)≤2)).comp
      (contDiff_const.prodMk contDiff_id)
    have tube := actual_original_retained_normalized_tube P G T₀ N W h₀ h.2 t ht i j k c (S.vertex j)
      a₀ r m₀ D a₀p (a₀le.trans ha) rp mp D0 bn ((R.registry n).indexedAfter_size_le_hingeScale h₀ i)
      v collar J X.smooth (fun y hy=>X.inverse y (ball_subset_closedBall hy)) X.lip X.anchor X.tangent g1 cg low
      (fun y hy=>⟨(control y hy).2.2,(control y hy).2.1⟩)
    rw [show Ksp*s=2*(W.U.A+W.U.R+1)*a₀ by
      unfold Ksp s; rw [←mul_assoc,div_mul_cancel₀ _ bp.ne']]
    exact Classical.choice tube
  have fit : D*r^2+B.Step*s*r≤d := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sr B.Step0) rp.le
    nlinarith only [h1,budget]
  have tsmall : (Ksp*s)*(KΓ*r)≤1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left sle hk) (mul_nonneg hkΓ rp.le)).trans he
  obtain ⟨Y⟩ := pop d dp (min_le_right _ _) P G t h g Γ' x s r sp rp.le sr r1 fitε fit star sz gram coeff
    det rest tan cg.continuous (actual_normalized_density_metric_symmetric G t c J) (nd _ (close.trans fitN))
    close (fun i j k u hu=>(errs _ (along i j k u hu)).1)
    (fun i j k u hu=>(errs _ (along i j k u hu)).2.1) tsmall tubes patch (convex_closedBall _ _)
    collar cont (diff x) (fun y _=>diff y) (fun u v y hy=>(errs y hy).2.2 u v)
  exact Y.mono_radius_tolerance (min_le_left _ _)

#print axioms ActualPartialStarPhysicalData.mono_radius_tolerance
#print axioms fitted_star_family
end
end SAQG.Sections.Gravity.ReggeInterpolation
