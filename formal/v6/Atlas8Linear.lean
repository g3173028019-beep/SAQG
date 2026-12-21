import Atlas8Mesh

/-! §8. The very same field and star data used for the nonlinear error
give the linear quadrature estimate, on *all* retained stars. Use the
actual normalized inverse for the true sample and the affine triangle
for the quadrature. Their separation vanishes with the local scale. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory AffineStar SimplexStokes GeodesicBVP
open scoped BigOperators Topology ContDiff Function
noncomputable section
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 850
variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
  {G : PhysicalGeodesicHistory R} {t : ℝ} {c : Coord}
  {J : Coord≃L[ℝ]Coord} {m D r τ C b μ δ ρ : ℝ}
  {B : ActualPartialPhysicalConstants} {z : ∀ n,H n→Ref 2}
  {φ : Coord→ℝ} {a : ℕ→ℝ}

theorem registered_linear_from_fitted_stars [∀ n,Fintype (Q n)]
    (P : ActualRegisteredNormalizedFinitePartition G t φ m D r τ) (j : P.I)
    (C0 : 0≤C) (bp : 0<b) (D0 : 0≤D) (rp : 0<r) (hp : 0≤τ)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (a0 : ∀ n,0≤a n) (vanish : Tendsto a atTop (𝓝 0)) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (hz : ∀ n h,z n h∈solid 2)
    (cover : ∀ᶠ n in atTop,
      (closedBall (P.center j) (r/8)⊆R.domain n) ∧
      (∀ v w x,x∈(R.cell n v).S.physicalSimplex→x∈(R.cell n w).S.physicalSimplex→
        x∈convexHull ℝ (Set.range (R.cell n v).S.vertex∩Set.range (R.cell n w).S.vertex)) ∧
      (∀ f : E n,∀ x∈tsupport φ,∀ y∈
        (((R.cell n ((R.face n).occurrence (.inr f)).1).S).boundaryProperParam ((R.face n).occurrence (.inr f)).2).embed '' solid 3,
        r/32≤‖y-x‖))
    (dsmall : let d := (4/3:ℝ)*(τ+‖G.Γ (t,P.center j)‖*r); 4*C*d≤1/2 ∧ d≤1/3)
    (L : ∀ n,FittedMesh R n (P.center j) (P.localField j).Ξ r C b μ)
    (phys : ∀ᶠ n in atTop,∀ h : {h : H n // OriginalFullStarRetained R n
        (originalCellInCollar R n (P.center j) (r/8)) h},
      Nonempty (ActualPartialStarPhysicalData (L n).P G t h (G.normalizedMasterMetric t (P.center j) (P.J j))
        ((P.localField j).Ξ (R.hingeSample z n h.1)) (b*(R.registry n).localHingeScale h.1) r δ B)) :
    Nonempty (ActualRegisteredLocalComparison G t z a r δ b B (P.center j) (P.localField j).Ξ
      (G.normalizedMasterMetric t (P.center j) (P.J j)) (fun x=>P.weight j x*φ x) (P.w j)) := by
  classical
  let c := P.center j
  let X := P.localField j
  let g := G.normalizedMasterMetric t c (P.J j)
  let u := fun x=>P.weight j x*φ x
  let w := P.w j
  let K := fun n=>originalCellInCollar R n c (r/8)
  let d := (4/3:ℝ)*(τ+‖G.Γ (t,c)‖*r)
  have d0 : 0≤d := mul_nonneg (by norm_num) (add_nonneg hp (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) rp.le))
  have sm : ∀ᶠ n in atTop,a n≤r/1024 := vanish.eventually (ge_mem_nhds (by positivity))
  have bz : Tendsto (fun n=>b*a n) atTop (𝓝 0) := by simpa only [mul_zero] using vanish.const_mul b
  have bm : ∀ᶠ n in atTop,b*a n≤r/4 := bz.eventually (ge_mem_nhds (by positivity))
  obtain ⟨N,good⟩ := eventually_atTop.1 (sm.and (bm.and (cover.and phys)))
  have fit (n : ℕ) := good (n+N) (Nat.le_add_left N n)
  have parentSub : tsupport u⊆tsupport φ := by
    apply closure_mono
    intro x hx he
    exact hx (by change P.weight j x*φ x=0; rw [he,mul_zero])
  have occ (n : ℕ) := by
    have nr : 0<r/2 := half_pos rp
    have rk : (r/2)/4=r/8 := by ring
    have rw : (r/2)/8=r/16 := by ring
    have rr : (r/2)/2=r/4 := by ring
    have am : a (n+N)≤(r/2)/32 := by linarith only [(fit n).1,rp]
    have T := original_actual_nested_normal_collar_geometry R (n+N) c (r/2) (a (n+N)) C d nr (a0 _) am C0 d0
      dsmall.1 dsmall.2 (hs _) (shape _)
    rw [rk,rw,rr] at T
    exact T (fit n).2.2.1.1 (fit n).2.2.1.2.1 u w (P.localization j) X.Ξ (P.targetSupport j) X.secant (L (n+N)).P
  have clear (n : ℕ) := original_actual_normalized_halo_and_exterior_clearance G t c (P.J j) m D r τ
    (a (n+N)) X rp (a0 _) (fit n).1 dsmall.2 (hs _) u w (P.localization j) (P.targetSupport j)
    (fun f x hx=>(fit n).2.2.1.2.2 f x (parentSub hx)) (L (n+N)).P
  have existsQ (n : ℕ) : Nonempty {q : Q (n+N) // K (n+N) q} := by
    have hc : c∈R.domain (n+N) := (fit n).2.2.1.1 (mem_closedBall_self (by positivity))
    obtain ⟨q,hq⟩ := mem_iUnion.mp hc
    have hw : c∈closedBall (R.cell (n+N) q).S.base (R.cell (n+N) q).S.h := by
      apply (R.cell (n+N) q).S.simplex_subset_ball
      rwa [←(R.cell (n+N) q).S.physicalSimplex_eq_registeredHull]
    exact ⟨⟨q,original_affine_cell_retained_by_inner_ball c c (r/16) (r/8) (a (n+N))
      (by linarith only [(fit n).1,rp]) _ (hs _ q) (mem_ball_self (by positivity)) hw⟩⟩
  have lip := actual_metricLip_from_directional_norm g (X.metricSmooth.of_le (by norm_num)) (closedBall (0:Coord) (r/2))
    (convex_closedBall _ _) (D*r) (mul_nonneg D0 rp.le) (fun y hy=>(X.metricAxis y hy).2)
  obtain ⟨Lt,Lt0,testLip⟩ := P.lip j
  have pSmooth : ContDiff ℝ 2 (fun y=>g y-flatPairContinuous) := X.metricSmooth.sub contDiff_const
  have sym (x v f : Coord) : (g x-flatPairContinuous) v f=(g x-flatPairContinuous) f v := by
    change g x v f-flatPair v f=g x f v-flatPair f v
    rw [show g x v f=g x f v from actual_normalized_density_metric_symmetric G t c (P.J j) x v f,flatPair_comm]
  have pLip : metricLipschitzOn (fun y=>g y-flatPairContinuous) (closedBall (0:Coord) (r/2)) (D*r) := by
    intro x hx y hy
    rw [show (g y-flatPairContinuous)-(g x-flatPairContinuous)=g y-g x by abel]
    exact lip x hx y hy
  have active : ∀ᶠ n in atTop,∀ h,u (R.hingeSample z n h)≠0→OriginalFullStarRetained R n (K n) h := by
    filter_upwards [sm] with n ha h
    exact original_nonzero_sample_has_full_retained_star R n c (r/16) (r/8) (a n)
      (by linarith only [ha,rp]) (hs n) u (P.localization j) z h (hz n h)
  refine ⟨⟨fun n=>(L n).P,N,?_,active,phys.mono (fun _ hx h _=>hx h)⟩⟩
  refine ⟨fun n=>Classical.choice (existsQ n),fun n=>(occ n).2,fun n=>(occ n).1,
    fun n=>(clear n).1,fun n=>(clear n).2,(P.smooth j).of_le (by simp),P.compact j,pSmooth,sym,
    closedBall (0:Coord) (r/2),D*r,mul_nonneg D0 rp.le,pLip,
    fun n=>b*a (n+N),fun n=>mul_nonneg bp.le (a0 _),bz.comp (tendsto_add_atTop_nat N),
    C*2*b,by positivity,?_,?_,fun n=>(L (n+N)).shape,U,hU,fun _=>scope _,C,C0,
    fun _=>hs _,fun _=>shape _,Lt,Lt0,testLip,B.LinB*b^2,mul_nonneg B.LinB0 (sq_nonneg _),
    2*b,by positivity,4,by norm_num,?_,?_,?_,fun _=>hz _,?_⟩
  · intro n q
    let S := (R.cell (n+N) q.1).S
    let S' := ((L (n+N)).P.cellPath q 1).S
    have base : S'.base=X.Ξ S.base := by
      simpa [AffineCell.vertex,refVertex,actualAffineChartPath] using
        (L (n+N)).P.same_vertices 1 ⟨zero_le_one,le_rfl⟩ q none
    have src : S.base∈ball c (r/8) := q.2 (mem_closedBall_self S.h_nonneg)
    have nb : ‖S'.base‖≤r/4 := by
      rw [base]
      have b0 : ‖S.base-c‖<r/8 := by simpa only [mem_ball,dist_eq_norm] using src
      exact (X.anchor S.base (ball_subset_closedBall (ball_subset_ball (by linarith only [rp]) src))).trans (by linarith only [b0])
    have ht : S'.h≤r/4 := ((L (n+N)).scale q).le.trans
      ((mul_le_mul_of_nonneg_left (hs _ q.1) bp.le).trans (fit n).2.1)
    change closedBall S'.base S'.h⊆closedBall (0:Coord) (r/2)
    intro y hy
    rw [mem_closedBall_iff_norm,sub_zero]
    exact (norm_le_norm_sub_add y S'.base).trans (by linarith only [mem_closedBall_iff_norm.mp hy,nb,ht])
  · intro n q
    exact ((L (n+N)).scale q).le.trans (mul_le_mul_of_nonneg_left (hs _ q.1) bp.le)
  · intro n h
    exact ((L (n+N)).collar_fields X rp bp z hz h.1 h.2).2.1
  · intro n h
    exact ((L (n+N)).collar_fields X rp bp z hz h.1 h.2).2.2
  · intro n h
    obtain ⟨Y⟩ := (fit n).2.2.2 h
    let P' := (L (n+N)).P
    let x := X.Ξ (R.hingeSample z (n+N) h.1)
    change |P'.activeChartDefect 1 (fun y=>g y-flatPairContinuous) h|≤B.LinB*b^2*((R.registry (n+N)).localHingeScale h.1)^2
    rw [P'.actual_partial_constant_cancels h g X.metricSmooth.continuous flatPairContinuous,
        ←P'.actual_partial_constant_cancels h g X.metricSmooth.continuous (g x)]
    exact Y.linear.trans_eq (by ring)
  · intro n h
    have S : R.hingeSample z (n+N) h.1∈ball c (r/4) :=
      ball_subset_ball (by linarith only [rp]) ((L (n+N)).collar_fields X rp bp z hz h.1 h.2).1
    exact (indicator_of_mem S (w ∘ X.Ξ)).symm.trans (congrFun (P.exactWeight j) _)

#print axioms registered_linear_from_fitted_stars
end
end SAQG.Sections.Gravity.ReggeInterpolation
