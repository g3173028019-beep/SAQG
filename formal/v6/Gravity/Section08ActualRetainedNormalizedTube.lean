import Gravity.Section08ActualPartialPhysicalPathPopulation
import Gravity.Section08ActualNormalizedChartConnection
import Gravity.Section08ActualOriginalPrimitiveCurveReadback

/-! Populate the retained original geodesic tube from the actual common
short-BVP, a genuine normalized chart, its verified geometric fields,
and a physical support collar. Target endpoints, straight chord,
connection smallness and normalized speed all refer to the same edge. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP GeodesicEdge GeodesicRescaled
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 720

theorem actual_metricLip_from_directional_norm (g : Coord→EdgeMetric Coord) (C : ContDiff ℝ 1 g)
    (V : Set Coord) (cv : Convex ℝ V) (L : ℝ) (L0 : 0≤L)
    (d : ∀ x∈V,∀ v,‖fderiv ℝ g x v‖≤L*‖v‖) :
    metricLipschitzOn g V L := by
  apply metricLipschitzOn_of_derivative g V L cv L0
  · intro u v x hx
    exact ((C.clm_apply contDiff_const).clm_apply contDiff_const).differentiable (by norm_num) x
  · intro u v x hx
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [←actual_edgeMetric_component_derivative_read g x w u v (C.differentiable (by norm_num) x)]
    calc
      _≤‖(fderiv ℝ g x w) u‖*‖v‖ := ((fderiv ℝ g x w) u).le_opNorm _
      _≤((L*‖w‖)*‖u‖)*‖v‖ := mul_le_mul_of_nonneg_right
        (((fderiv ℝ g x w).le_opNorm _).trans (mul_le_mul_of_nonneg_right (d x hx w) (norm_nonneg _))) (norm_nonneg _)
      _=_ := by ring

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} {n : ℕ}
variable {keep : Q n→Prop} {Ξ : Coord→Coord}

theorem actual_original_retained_normalized_tube
    (P : ActualOrientedLocalMesh R n keep Ξ) (G : PhysicalGeodesicHistory R)
    (time C : ℝ) (B : ActualCommonPrimitiveChart G.Γ G.g time C 1 1)
    (h : H n) (ret : OriginalFullStarRetained R n keep h) (t : ℝ) (ht : |t|≤time)
    (i : Fin (((R.registry n).walk h).length)) (j k : Vtx)
    (center star : Coord) (a r m D : ℝ) (ha : 0<a) (ar : a≤B.δ) (hr : 0<r)
    (hm : 0<m) (D0 : 0≤D) (starNorm : ‖star‖≤C)
    (meshSize : (((R.registry n).indexedIncidence h i).after.h)≤a)
    (starHull : star∈convexHull ℝ (range ((R.registry n).indexedIncidence h i).after.vertex))
    (physicalCollar : ‖((R.registry n).indexedIncidence h i).after.vertex j-center‖+
      a*(B.U.A+B.U.R)<r/4)
    (J : Coord≃L[ℝ]Coord) (sm : ContDiff ℝ ∞ Ξ)
    (left : ∀ x∈ball center (r/4),G.normalizedMasterChart t center J (Ξ x)=x)
    (lips : ∀ x∈closedBall center (r/4),∀ y∈closedBall center (r/4),‖Ξ x-Ξ y‖≤2*‖x-y‖)
    (size : ∀ x∈closedBall center (r/4),‖Ξ x‖≤2*‖x-center‖)
    (derivSize : ∀ x∈ball center (r/4),‖fderiv ℝ Ξ x‖≤2 ∧ Function.Surjective (fderiv ℝ Ξ x))
    (g1 : ContDiff ℝ 1 (fun x=>G.g (t,x)))
    (g'2 : ContDiff ℝ 2 (G.normalizedMasterMetric t center J))
    (low : ∀ v,(2*m)*‖v‖≤‖flatPairContinuous v‖)
    (bounds : ∀ z∈closedBall (0:Coord) (r/2),
      ‖G.normalizedMasterMetric t center J z-flatPairContinuous‖≤m ∧
      ∀ v,‖fderiv ℝ (G.normalizedMasterMetric t center J) z v‖≤D*r*‖v‖) :
    let g' := G.normalizedMasterMetric t center J
    let Γ' := actualChartConnectionField (G.normalizedMasterChart t center J) (fun x=>G.Γ (t,x))
    let K := 2*(B.U.A+B.U.R+1)
    let KΓ := 3*D/(2*m)+2*D
    Nonempty (ActualRetainedEdgeNormalTube P G h ret t g' Γ' (K*a) (KΓ*r) (‖flatPairContinuous‖+m) i j k) := by
  intro g' Γ' K KΓ
  let q := R.incidentCell n h i
  let S := ((R.registry n).indexedIncidence h i).after
  let S' := (P.rechartedIncidence h ret i).after
  let U := actualRetainedOriginalEdge G h i j k
  let patch := closedBall (0:Coord) (r/2)
  have orig : (R.cell n q).S=S := R.incidentCell_matches n h i
  have r0 : 0≤r := hr.le
  have Kr : 0≤KΓ := by unfold KΓ; positivity
  have enter (x : Coord) (hx : x∈ball center (r/4)) : Ξ x∈patch := by
    rw [show patch=closedBall (0:Coord) (r/2) from rfl,mem_closedBall_iff_norm,sub_zero]
    have H : ‖x-center‖<r/4 := by simpa only [mem_ball,dist_eq_norm] using hx
    exact (size x (ball_subset_closedBall hx)).trans (by linarith only [H])
  have geo := G.actual_normalized_master_chart_local_geometric_fields t center J Ξ (ball center (r/4))
    isOpen_ball sm left g1 g'2 m D r hm D0 r0 low (fun x hx=>bounds _ (enter _ hx))
  have phys (s : UnitParam) :
      ‖U.physicalCurve t s-S.vertex j‖≤a*(B.U.A+B.U.R) ∧ ‖U.physicalVelocity t s‖≤a*(B.U.A+B.U.R) := by
    have sz : (R.cell n q).S.h≤a := orig.symm ▸ meshSize
    have st : star∈convexHull ℝ (range (R.cell n q).S.vertex) := orig.symm ▸ starHull
    have BVs := original_registered_curve_velocity_uniform_physical_size G time C B n q j k star a t ha ar ht starNorm sz st s
    change ‖(G.edge n q j k).physicalCurve t s-(R.cell n q).S.vertex j‖≤a*(B.U.A+B.U.R) ∧
      ‖(G.edge n q j k).physicalVelocity t s‖≤a*(B.U.A+B.U.R) at BVs
    rw [orig] at BVs
    exact BVs
  have path (s : UnitParam) : U.physicalCurve t s∈ball center (r/4) := by
    rw [mem_ball,dist_eq_norm,show U.physicalCurve t s-center=
      (U.physicalCurve t s-S.vertex j)+(S.vertex j-center) by abel]
    exact ((norm_add_le _ _).trans (add_le_add (phys s).1 le_rfl)).trans_lt
      (by rwa [add_comm] at physicalCollar)
  have vtx : S.vertex j∈ball center (r/4) ∧ S.vertex k∈ball center (r/4) := by
    have E := G.edge_has_actual_endpoints n q j k t
    rw [orig] at E
    have H := path (⟨0,by simp⟩ : UnitParam)
    have L := path (⟨1,by simp⟩ : UnitParam)
    change (G.edge n q j k).physicalCurve t 0∈_ at H
    change (G.edge n q j k).physicalCurve t 1∈_ at L
    exact ⟨E.1 ▸ H,E.2 ▸ L⟩
  have vertex (l : Vtx) : S'.vertex l=Ξ (S.vertex l) := P.recharted_incidence_after_vertices h ret i l
  have vtg (l : Vtx) (hl : S.vertex l∈ball center (r/4)) : S'.vertex l∈patch := by rw [vertex]; exact enter _ hl
  have sym (y u v : Coord) : g' y u v=g' y v u := by
    change (G.normalizedMasterMetric t center J y) u v=(G.normalizedMasterMetric t center J y) v u
    rw [G.normalizedMasterMetric_literal_pullback,chartPullbackEdgeMetric_apply,chartPullbackEdgeMetric_apply]
    exact G.metric_symm _ _ _
  have lc := actual_metricLip_from_directional_norm g' (g'2.of_le (by norm_num)) patch
    (convex_closedBall _ _) (D*r) (by positivity) (fun y hy=> (bounds y hy).2)
  have start := vtg j vtx.1
  have finish := vtg k vtx.2
  refine ⟨⟨sm.of_le (by simp),g'2.continuous,sym,?_,?_,?_,?_,?_,?_⟩⟩
  · intro s
    let x := U.physicalCurve t s
    have w : x∈ball center (r/4) := path s
    have gg : U.g=G.g := G.metric n q j k
    have cc : U.Γ=G.Γ := G.connection n q j k
    change DifferentiableAt ℝ (fun x=>U.g (t,x)) x ∧ DifferentiableAt ℝ g' (Ξ x) ∧
      (∀ᶠ z in 𝓝 x,U.g (t,z)=chartPullbackEdgeMetric (fderiv ℝ Ξ z) (g' (Ξ z))) ∧
      (∀ b c,g' (Ξ x) b c=g' (Ξ x) c b) ∧ Function.Injective (g' (Ξ x)) ∧
      Function.Surjective (fderiv ℝ Ξ x) ∧ MetricKoszulAt (fun y=>U.g (t,y)) (fun y=>U.Γ (t,y)) x ∧
      MetricKoszulAt g' Γ' (Ξ x)
    rw [gg,cc]
    exact ⟨g1.differentiable (by norm_num) _,g'2.differentiable (by norm_num) _,(geo x w).1,
      sym _,(geo x w).2.1,(derivSize x w).2,G.connection_koszul t _,(geo x w).2.2.1⟩
  · change ‖S'.vertex k-S'.vertex j‖≤K*a
    rw [vertex,vertex]
    have LL : 2*‖S.vertex k-S.vertex j‖≤2*a :=
      mul_le_mul_of_nonneg_left ((S.side_length_le j k).trans meshSize) (by norm_num)
    have AA : 2*a≤K*a := by
      unfold K
      nlinarith only [mul_nonneg ha.le (add_nonneg B.U.A_nonneg B.U.R_nonneg)]
    exact (lips _ (ball_subset_closedBall vtx.2) _ (ball_subset_closedBall vtx.1)).trans (LL.trans AA)
  · change ‖g' (S'.vertex j)‖≤_
    have E : (g' (S'.vertex j)-flatPairContinuous)+flatPairContinuous=g' (S'.vertex j) := by
      ext u v; change g' (S'.vertex j) u v-flatPairContinuous u v+flatPairContinuous u v=_
      ring
    have L := (norm_add_le (g' (S'.vertex j)-flatPairContinuous) flatPairContinuous).trans
      (add_le_add (bounds _ start).1 le_rfl)
    rw [E] at L
    exact L.trans_eq (add_comm _ _)
  · intro s
    change ‖fderiv ℝ Ξ (U.physicalCurve t s) (U.physicalVelocity t s)‖≤K*a
    have F := ((fderiv ℝ Ξ (U.physicalCurve t s)).le_opNorm _).trans
      (mul_le_mul (derivSize _ (path s)).1 (phys s).2 (norm_nonneg _) (by norm_num))
    exact F.trans (by unfold K; linarith only [ha.le])
  · intro s
    change ‖Γ' (Ξ (U.physicalCurve t s))‖≤KΓ*r
    exact ((geo _ (path s)).2.2.2).trans (by
      unfold KΓ
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) r0)
  · intro s
    let γ := Ξ (U.physicalCurve t s)
    let σ := straight (S'.vertex j) (S'.vertex k-S'.vertex j) s
    have γin : γ∈patch := enter _ (path s)
    have σin : σ∈patch := by
      have W := (convex_closedBall (0:Coord) (r/2)).segment_subset start finish
      apply W
      change ∃ α β : ℝ,0≤α ∧ 0≤β ∧ α+β=1 ∧ α • S'.vertex j+β • S'.vertex k=σ
      refine ⟨1-(s:ℝ),s,sub_nonneg.mpr s.property.2,s.property.1,by ring,?_⟩
      dsimp only [σ,straight]
      rw [sub_smul,one_smul,smul_sub]
      abel
    have v₁ : D*r≤KΓ*r/2 := by
      have e : 0≤(3*D/(2*m))*r := by positivity
      unfold KΓ
      nlinarith only [e]
    have v₂ : D*r≤KΓ*r := v₁.trans (half_le_self (by positivity))
    exact ⟨(lc _ start _ γin).trans (mul_le_mul_of_nonneg_right v₁ (norm_nonneg _)),
      (lc _ σin _ γin).trans (mul_le_mul_of_nonneg_right v₂ (norm_nonneg _))⟩

#print axioms actual_metricLip_from_directional_norm
#print axioms actual_original_retained_normalized_tube
end
end SAQG.Sections.Gravity.ReggeInterpolation
