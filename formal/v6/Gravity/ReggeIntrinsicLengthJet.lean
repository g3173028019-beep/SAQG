import Gravity.ReggeNormalGramJet
import Gravity.ReggeAffineGaugeCancel
import Gravity.ProperCellBoundaryFlux

/-! Recover the cell metric from all ten true signed squared edge
lengths, differentiate it on the original physical affine edges, and
differentiate the strict intrinsic Schur/log wedge itself. This is a
first-jet transfer for actual length data, not an assumed match of
numerical deficit derivatives. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators ContDiff Topology Interval
noncomputable section
set_option maxHeartbeats 900000

def metricFromSquaredEdges (S : AffineCell) (l : Vtx→Vtx→ℝ) (u v : Coord) : ℝ :=
  ∑ i : Fin 4,∑ j : Fin 4, ((l none (some i)+l none (some j)-l (some i) (some j))/2)*
    S.directionCoeffs u i*S.directionCoeffs v j

def AffineCell.flatSquaredEdge (S : AffineCell) (i j : Vtx) : ℝ :=
  flatPair (S.vertex j-S.vertex i) (S.vertex j-S.vertex i)

theorem metricFromSquaredEdges_flat (S : AffineCell) (h : 0<S.h) (u v : Coord) :
    metricFromSquaredEdges S S.flatSquaredEdge u v=flatPair u v := by
  let e := fun k : Fin 4 => S.physicalLinear (refAxis k)
  let coord := S.directionCoeffs
  have hside (i j : Fin 4) : S.vertex (some j)-S.vertex (some i)=e j-e i := by
    change _=S.physicalLinear (refAxis j)-S.physicalLinear (refAxis i)
    rw [←S.physical_spoke,←S.physical_spoke]
    abel
  have hpol (i j : Fin 4) :
      (S.flatSquaredEdge none (some i)+S.flatSquaredEdge none (some j)-
        S.flatSquaredEdge (some i) (some j))/2=flatPair (e i) (e j) := by
    unfold AffineCell.flatSquaredEdge
    rw [hside,S.physical_spoke,S.physical_spoke]
    change (flatPair (e i) (e i)+flatPair (e j) (e j)-flatPair (e j-e i) (e j-e i))/2=_
    simp only [map_sub,LinearMap.sub_apply]
    rw [flatPair_comm (e j) (e i)]
    ring
  unfold metricFromSquaredEdges
  simp_rw [hpol]
  have he (x : Coord) : (∑ i : Fin 4, coord x i • e i)=x := S.direction_expansion h x
  calc
    _=flatPair (∑ i : Fin 4,coord u i • e i) (∑ j : Fin 4,coord v j • e j) := by
      simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _=_ := by rw [he,he]

theorem metricFromSquaredEdges_first_deriv (S : AffineCell) (h : 0<S.h)
    (l : ℝ→Vtx→Vtx→ℝ) (p : Coord→EdgeMetric Coord)
    (edgeJets : ∀ i j, HasDerivAt (fun a => l a i j) (physicalMoment S p i j) 0)
    (u v : Coord) :
    HasDerivAt (fun a => metricFromSquaredEdges S (l a) u v) (interpBilinear S p u v) 0 := by
  have hrow (i j : Fin 4) :
      HasDerivAt (fun a => ((l a none (some i)+l a none (some j)-l a (some i) (some j))/2)*
        S.directionCoeffs u i*S.directionCoeffs v j)
        (((physicalMoment S p none (some i)+physicalMoment S p none (some j)
          -physicalMoment S p (some i) (some j))/2)*S.directionCoeffs u i*S.directionCoeffs v j) 0 := by
    exact (((((edgeJets none (some i)).add (edgeJets none (some j))).sub
      (edgeJets (some i) (some j))).div_const 2).mul_const _).mul_const _
  unfold metricFromSquaredEdges
  have hsum := HasDerivAt.sum (u:=Finset.univ) (fun i (_ : i∈Finset.univ) =>
    HasDerivAt.sum (u:=Finset.univ) (fun j (_ : j∈Finset.univ) => hrow i j))
  convert hsum using 1
  · funext a
    simp [_root_.sum_apply]
  · change interpolant S p u v=_
    unfold interpolant
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [physicalMoment_normalize,AffineCell.directionCoeffs,coefficients]
    field_simp [h.ne']

def PhysicalNormalPlane.actualEdgeSchur (P : PhysicalNormalPlane) (S : AffineCell)
    (l : Vtx→Vtx→ℝ) (u v : NVec ℝ) : ℝ :=
  let H₀ := P.triangle.tangent (refAxis 0)
  let H₁ := P.triangle.tangent (refAxis 1)
  let x := P.physical u
  let y := P.physical v
  let g := metricFromSquaredEdges S l
  scalarSchur (g H₀ H₀) (g H₀ H₁) (g H₁ H₁) (g H₀ x) (g H₁ x)
    (g H₀ y) (g H₁ y) (g x y)

theorem PhysicalNormalPlane.actualEdgeSchur_flat (P : PhysicalNormalPlane) (S : AffineCell)
    (h : 0<S.h) (u v : NVec ℝ) :
    P.actualEdgeSchur S S.flatSquaredEdge u v=eta u v := by
  unfold PhysicalNormalPlane.actualEdgeSchur
  dsimp only
  simp only [metricFromSquaredEdges_flat S h,P.pair_triangle_zero,P.physical_pair,
    scalarSchur,mul_zero,zero_mul,sub_zero,add_zero,zero_div]

theorem PhysicalNormalPlane.actualEdgeSchur_first_deriv (P : PhysicalNormalPlane) (S : AffineCell)
    (h : 0<S.h) (l : ℝ→Vtx→Vtx→ℝ) (p : Coord→EdgeMetric Coord)
    (l0 : l 0=S.flatSquaredEdge)
    (jets : ∀ i j, HasDerivAt (fun a => l a i j) (physicalMoment S p i j) 0)
    (u v : NVec ℝ)
    (hn : let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1);
      flatPair x x*flatPair y y-(flatPair x y)^2≠0) :
    HasDerivAt (fun a => P.actualEdgeSchur S (l a) u v) (perturb (P.metric S p) u v) 0 := by
  rw [P.metric_pair]
  unfold PhysicalNormalPlane.actualEdgeSchur
  dsimp only
  apply scalarSchur_first_deriv
  · exact metricFromSquaredEdges_first_deriv _ h _ _ jets _ _
  · exact metricFromSquaredEdges_first_deriv _ h _ _ jets _ _
  · exact metricFromSquaredEdges_first_deriv _ h _ _ jets _ _
  · exact metricFromSquaredEdges_first_deriv _ h _ _ jets _ _
  · exact metricFromSquaredEdges_first_deriv _ h _ _ jets _ _
  · exact metricFromSquaredEdges_first_deriv _ h _ _ jets _ _
  · exact metricFromSquaredEdges_first_deriv _ h _ _ jets _ _
  · exact metricFromSquaredEdges_first_deriv _ h _ _ jets _ _
  · rw [l0,metricFromSquaredEdges_flat S h,P.pair_triangle_zero]
  · rw [l0,metricFromSquaredEdges_flat S h,P.pair_triangle_zero]
  · rw [l0,metricFromSquaredEdges_flat S h,P.pair_triangle_zero]
  · rw [l0,metricFromSquaredEdges_flat S h,P.pair_triangle_zero]
  · simpa only [l0,metricFromSquaredEdges_flat S h] using hn

def PhysicalNormalPlane.actualEdgeWedge (P : PhysicalNormalPlane) (S : AffineCell)
    (l : Vtx→Vtx→ℝ) (pos : Bool) (u v : NVec ℝ) : ℝ :=
  SignedGramAngle.signedAngle pos (P.actualEdgeSchur S l u u)
    (P.actualEdgeSchur S l v v) (P.actualEdgeSchur S l u v)

theorem PhysicalNormalPlane.actualEdgeWedge_first_deriv (P : PhysicalNormalPlane) (S : AffineCell)
    (h : 0<S.h) (l : ℝ→Vtx→Vtx→ℝ) (p : Coord→EdgeMetric Coord)
    (l0 : l 0=S.flatSquaredEdge)
    (jets : ∀ i j, HasDerivAt (fun a => l a i j) (physicalMoment S p i j) 0)
    (pos : Bool) (u v : NVec ℝ) (hu : 0<eta u u) (hv : 0<eta v v)
    (hs : if pos then 0<SignedGramAngle.orientedArea u v else SignedGramAngle.orientedArea u v<0)
    (hn : let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1);
      flatPair x x*flatPair y y-(flatPair x y)^2≠0) :
    HasDerivAt (fun a => P.actualEdgeWedge S (l a) pos u v)
      (rayRate (metricFrame (1/2) (P.metric S p) v)-
        rayRate (metricFrame (1/2) (P.metric S p) u)) 0 := by
  let frame := metricFrame (1/2) (P.metric S p)
  have hj (x y : NVec ℝ) :
      (flatJetPair (frame x) (frame y)).2=perturb (P.metric S p) x y :=
    congrArg Prod.snd (frame_realizes_metric (1/2) (by norm_num) (P.metric S p) x y)
  have h0 (x y : NVec ℝ) : P.actualEdgeSchur S (l 0) x y=eta x y := by
    rw [l0,P.actualEdgeSchur_flat S h]
  apply signed_gram_angle_of_matching_jet (frame u) (frame v) pos hu hv hs
    (fun a => P.actualEdgeSchur S (l a) u u) (fun a => P.actualEdgeSchur S (l a) v v)
    (fun a => P.actualEdgeSchur S (l a) u v) (h0 u u) (h0 v v) (h0 u v)
  · rw [hj]
    exact P.actualEdgeSchur_first_deriv S h l p l0 jets u u hn
  · rw [hj]
    exact P.actualEdgeSchur_first_deriv S h l p l0 jets v v hn
  · rw [hj]
    exact P.actualEdgeSchur_first_deriv S h l p l0 jets u v hn

/-- The hypotheses on the individual edge jets are met by the already
verified short geodesic first variation at the same physical endpoints.
The result identifies the derivative of the summed intrinsic signed
length angles with the independently computed developed boost defect. -/
theorem indexed_actual_length_wedges_first_deriv {I : Type} [Fintype I] {P : PhysicalNormalPlane}
    (X : I→PlaneIncidence P) (next : Equiv.Perm I) (p : Coord→EdgeMetric Coord)
    (ℓ : AffineCell→ℝ→Vtx→Vtx→ℝ)
    (sameCell : ∀ i,(X i).after=(X (next i)).before)
    (l0 : ∀ i, ℓ (X i).after 0=(X i).after.flatSquaredEdge)
    (jets : ∀ i j k, HasDerivAt (fun a => ℓ (X i).after a j k)
      (physicalMoment (X i).after p j k) 0)
    (pos : I→Bool) (strict : ∀ i, if pos i then
      0<SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
      else SignedGramAngle.orientedArea (X i).ray (X (next i)).ray<0)
    (hn : let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1);
      flatPair x x*flatPair y y-(flatPair x y)^2≠0) :
    HasDerivAt (fun a => ∑ i : I,P.actualEdgeWedge (X i).after (ℓ (X i).after a) (pos i)
        (X i).ray (X (next i)).ray) (-(∑ i : I,(X i).transition p)) 0 := by
  rw [←indexed_wedge_rate_sum X next p sameCell]
  have hEach (i : I) := P.actualEdgeWedge_first_deriv (X i).after (X i).after_size
    (ℓ (X i).after) p (l0 i) (jets i) (pos i) (X i).ray (X (next i)).ray
    (by rw [(X i).ray_unit]; norm_num)
    (by rw [(X (next i)).ray_unit]; norm_num) (strict i) hn
  convert HasDerivAt.sum (u:=Finset.univ) (fun i _ => hEach i) using 1
  funext a
  simp [_root_.sum_apply]

theorem actual_flat_edge_family_energy (E : FlatEdgeFamily Coord) :
    E.energy 0=E.G E.e E.e := by
  have h0 : |(0:ℝ)|<E.r := by simpa using E.positive_r
  have hi (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : (E.data 0).velocity t=E.e := by
    have hn := E.close_velocity 0 h0 t ht
    have hδ : (E.data 0).dδ t=0 := norm_le_zero_iff.mp (by simpa using hn)
    simp [GeodesicEdge.velocity,E.fixed_e,hδ]
  unfold FlatEdgeFamily.energy edgeEnergy
  calc
    _ = ∫ t in (0:ℝ)..1, E.G E.e E.e := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t∈Icc (0:ℝ) 1 := by simpa [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using ht
      dsimp only
      rw [hi t ht',E.fixed_base,E.perturb]
      simp
    _ = _ := by simp

theorem indexed_flat_length_wedges_zero {I : Type} [Fintype I] {P : PhysicalNormalPlane}
    (X : I→PlaneIncidence P) (next : Equiv.Perm I)
    (pos : I→Bool) (strict : ∀ i, if pos i then
      0<SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
      else SignedGramAngle.orientedArea (X i).ray (X (next i)).ray<0) :
    (∑ i : I,P.actualEdgeWedge (X i).after (X i).after.flatSquaredEdge
      (pos i) (X i).ray (X (next i)).ray)=0 := by
  have hread (i : I) :
      P.actualEdgeWedge (X i).after (X i).after.flatSquaredEdge
        (pos i) (X i).ray (X (next i)).ray =
      SignedGramAngle.rayRapidity (X (next i)).ray-SignedGramAngle.rayRapidity (X i).ray := by
    unfold PhysicalNormalPlane.actualEdgeWedge
    simp only [P.actualEdgeSchur_flat _ (X i).after_size]
    apply SignedGramAngle.signed_angle_difference
    · rw [(X i).ray_unit]; norm_num
    · rw [(X (next i)).ray_unit]; norm_num
    · have h := strict i
      cases he : pos i <;> simp only [he, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> exact h.le
  simp only [hread,Finset.sum_sub_distrib]
  rw [Equiv.sum_comp next (fun i => SignedGramAngle.rayRapidity (X i).ray),sub_self]

/-- Use the actual common short-geodesic family and its true endpoint
certificate on each physical cell edge; the derivative of the
intrinsic closed wedge sum then has no separate length-rate hypothesis. -/
theorem indexed_actual_geodesic_wedges_first_deriv {I : Type} [Fintype I] {P : PhysicalNormalPlane}
    (X : I→PlaneIncidence P) (next : Equiv.Perm I) (p : Coord→EdgeMetric Coord)
    (E : AffineCell→Vtx→Vtx→FlatEdgeFamily Coord)
    (sameCell : ∀ i,(X i).after=(X (next i)).before)
    (base : ∀ i j k u v,(E (X i).after j k).G u v=flatPair u v)
    (pert : ∀ i j k,(E (X i).after j k).k=p)
    (start : ∀ i j k,(E (X i).after j k).s=(X i).after.vertex j)
    (dir : ∀ i j k,(E (X i).after j k).e=(X i).after.vertex k-(X i).after.vertex j)
    (pos : I→Bool) (strict : ∀ i, if pos i then
      0<SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
      else SignedGramAngle.orientedArea (X i).ray (X (next i)).ray<0)
    (hn : let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1);
      flatPair x x*flatPair y y-(flatPair x y)^2≠0) :
    HasDerivAt (fun a => ∑ i : I,P.actualEdgeWedge (X i).after
        (fun j k => (E (X i).after j k).energy a) (pos i) (X i).ray (X (next i)).ray)
      (-(∑ i : I,(X i).transition p)) 0 := by
  apply indexed_actual_length_wedges_first_deriv X next p
    (fun S a j k => (E S j k).energy a) sameCell
  · intro i
    funext j k
    rw [actual_flat_edge_family_energy,base i j k,dir i j k]
    rfl
  · intro i j k
    have hJ := physicalMoment_first_variation (X i).after j k (E (X i).after j k)
      (start i j k) (dir i j k)
    simpa only [pert i j k] using hJ
  · exact strict
  · exact hn

end
end SAQG.Sections.Gravity.ReggeInterpolation
