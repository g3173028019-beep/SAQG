import Gravity.Section08MovingFrozenFrame
import Gravity.ReggeUniformFrozenValue

/-! The actual developed star remains flat under one shared vertex
motion at a fixed nearby frozen metric. Every angle reads from the
same projector and the same two quotient axes. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped BigOperators Topology Matrix
noncomputable section
set_option maxHeartbeats 1650000

variable {I : Type} [Fintype I] {P : PhysicalNormalPlane}

def normalizedMovedCircuitData (X : I→PlaneIncidence P) (a : ℝ)
    (g : EdgeMetric Coord) (ξ : Coord→Coord) (s : ℝ) : I→EdgeData :=
  fun i => ((a^2)⁻¹) • (X i).after.movedSquaredEdges (edgeMetricBilinForm g) ξ s

theorem projectedNormal_continuousAt_path (g : EdgeMetric Coord) (x y z : ℝ→Coord)
    (t : ℝ) (hx : ContinuousAt x t) (hy : ContinuousAt y t) (hz : ContinuousAt z t)
    (hd : tangentPairDet (edgeMetricBilinForm g) (x t) (y t)≠0) :
    ContinuousAt (fun s=>projectedNormal (edgeMetricBilinForm g) (x s) (y s) (z s)) t := by
  have c (p q : ℝ→Coord) (hp : ContinuousAt p t) (hq : ContinuousAt q t) :
      ContinuousAt (fun s=>edgeMetricBilinForm g (p s) (q s)) t := by
    simpa only [edgeMetricBilinForm_apply] using
      (continuousAt_const (y:=g)).clm_apply hp |>.clm_apply hq
  have d : ContinuousAt (fun s=>tangentPairDet (edgeMetricBilinForm g) (x s) (y s)) t := by
    unfold tangentPairDet
    exact ((c x x hx hx).mul (c y y hy hy)).sub ((c x y hx hy).pow 2)
  unfold projectedNormal
  exact (hz.sub ((((c y y hy hy).mul (c x z hx hz)).sub ((c x y hx hy).mul (c y z hy hz))).div d hd |>.smul hx)).sub
    ((((c x x hx hx).mul (c y z hy hz)).sub ((c x y hx hy).mul (c x z hx hz))).div d hd |>.smul hy)

theorem actual_frozen_moved_angles_zero_near
    (X : I→PlaneIncidence P) (next : Equiv.Perm I) (pos : I→Bool) (a : ℝ) (ha : a≠0)
    (g : EdgeMetric Coord) (hg : ∀ u v,g u v=g v u) (ξ : Coord→Coord)
    (hGr : P.triangle.gram.det≠0)
    (same : ∀ i,(X i).after=(X (next i)).before)
    (signs : ∀ i, if pos i then 0<SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
      else SignedGramAngle.orientedArea (X i).ray (X (next i)).ray<0)
    (hT : tangentPairDet (edgeMetricBilinForm g)
      (P.triangle.tangent (refAxis 0)) (P.triangle.tangent (refAxis 1))≠0)
    (hCone : let G := edgeMetricBilinForm g
      P.constantSchur G ⟨1,0⟩ ⟨1,0⟩<0 ∧
      0<P.constantSchur G ⟨0,1⟩ ⟨0,1⟩ -
        (P.constantSchur G ⟨1,0⟩ ⟨0,1⟩)^2/P.constantSchur G ⟨1,0⟩ ⟨1,0⟩)
    (hSp : ∀ i,0<P.constantSchur (edgeMetricBilinForm g) (X i).ray (X i).ray) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      actualNormalizedLengthDefect X next pos a (normalizedMovedCircuitData X a g ξ s)=0 := by
  let G := edgeMetricBilinForm g
  have hG (u v : Coord) : G u v=G v u := hg u v
  let x := fun s=>P.triangle.movedTangentAxis ξ s 0
  let y := fun s=>P.triangle.movedTangentAxis ξ s 1
  have hc (j : Fin 2) : Continuous (fun s=>P.triangle.movedTangentAxis ξ s j) := by
    unfold ProperParam.movedTangentAxis movedVertex
    fun_prop
  have A0 (j : Fin 2) : P.triangle.movedTangentAxis ξ 0 j=P.triangle.tangent (refAxis j) := by
    simpa [ProperParam.movedTangentAxis,movedVertex] using P.triangle.vertex_spoke j
  have x0 : x 0=P.triangle.tangent (refAxis 0) := A0 0
  have y0 : y 0=P.triangle.tangent (refAxis 1) := A0 1
  let R := fun i s=>(X i).after.movedLinear ξ s (P.physical (X i).ray)
  have cR (i : I) : Continuous (R i) := by
    simp only [R,AffineCell.movedLinear_apply]
    fun_prop
  have R0 (i : I) : R i 0=P.physical (X i).ray := by simp [R,AffineCell.movedLinear_apply]
  let W := fun i s=>projectedNormal G (x s) (y s) (R i s)
  let U := fun s=>projectedNormal G (x s) (y s) P.n
  let V := fun s=>projectedNormal G (x s) (y s) P.m
  let A := fun s=>G (U s) (U s)
  let B := fun s=>G (U s) (V s)
  let C := fun s=>G (V s) (V s)
  let v := fun i s=>projectedHingeCoordinates P (x s) (y s) (R i s)
  have T0 : tangentPairDet G (x 0) (y 0)≠0 := by rw [x0,y0]; exact hT
  have cW (i : I) : ContinuousAt (W i) 0 :=
    projectedNormal_continuousAt_path g x y (R i) 0 (hc 0).continuousAt (hc 1).continuousAt (cR i).continuousAt T0
  have cU : ContinuousAt U 0 :=
    projectedNormal_continuousAt_path g x y (fun _=>P.n) 0 (hc 0).continuousAt (hc 1).continuousAt continuousAt_const T0
  have cV : ContinuousAt V 0 :=
    projectedNormal_continuousAt_path g x y (fun _=>P.m) 0 (hc 0).continuousAt (hc 1).continuousAt continuousAt_const T0
  have c (u w : ℝ→Coord) (hu : ContinuousAt u 0) (hw : ContinuousAt w 0) :
      ContinuousAt (fun s=>G (u s) (w s)) 0 := by
    simpa only [G,edgeMetricBilinForm_apply] using (continuousAt_const (y:=g)).clm_apply hu |>.clm_apply hw
  have cA : ContinuousAt A 0 := c U U cU cU
  have cB : ContinuousAt B 0 := c U V cU cV
  have cC : ContinuousAt C 0 := c V V cV cV
  have cT : ContinuousAt (fun s=>tangentPairDet G (x s) (y s)) 0 := by
    unfold tangentPairDet
    exact ((c x x (hc 0).continuousAt (hc 0).continuousAt).mul
      (c y y (hc 1).continuousAt (hc 1).continuousAt)).sub
      ((c x y (hc 0).continuousAt (hc 1).continuousAt).pow 2)
  have Q (u w : NVec ℝ) :
      G (projectedNormal G (x 0) (y 0) (P.physical u))
        (projectedNormal G (x 0) (y 0) (P.physical w))=P.constantSchur G u w := by
    rw [x0,y0]
    exact (scalarSchur_eq_projectedPair G hG _ _ _ _ hT).symm
  have Pn : P.physical ⟨1,0⟩=P.n := by simp [PhysicalNormalPlane.physical]
  have Pm : P.physical ⟨0,1⟩=P.m := by simp [PhysicalNormalPlane.physical]
  have a0 : A 0=P.constantSchur G ⟨1,0⟩ ⟨1,0⟩ := by simpa only [Pn] using Q ⟨1,0⟩ ⟨1,0⟩
  have b0 : B 0=P.constantSchur G ⟨1,0⟩ ⟨0,1⟩ := by simpa only [Pn,Pm] using Q ⟨1,0⟩ ⟨0,1⟩
  have c0 : C 0=P.constantSchur G ⟨0,1⟩ ⟨0,1⟩ := by simpa only [Pm] using Q ⟨0,1⟩ ⟨0,1⟩
  have CA : A 0<0 := a0 ▸ hCone.1
  have CC : 0<C 0-(B 0)^2/A 0 := by rw [a0,b0,c0]; exact hCone.2
  have hNearCone := (cA.eventually_lt continuousAt_const CA).and
    (continuousAt_const.eventually_lt (cC.sub ((cB.pow 2).div cA CA.ne)) CC)
  have hNearT := cT.eventually_ne T0
  let M := fun s=>physicalHingeFrame P (x s) (y s)
  have hM : (M 0).det≠0 := by
    change (physicalHingeFrame P (x 0) (y 0)).det≠0
    rw [x0,y0]
    exact physicalHingeFrame_original_det_ne_zero P hGr
  have cM : Continuous M := physicalHingeFrameLocallyContinuous P x y (hc 0) (hc 1)
  have hNearM := cM.matrix_det.continuousAt.eventually_ne hM
  have vi0 (i : I) : v i 0=(X i).ray := by
    change projectedHingeCoordinates P (x 0) (y 0) (R i 0)=_
    rw [x0,y0,R0]
    exact projectedHingeCoordinates_original P hGr _
  have cb (i : I) (k : Fin 4) :
      ContinuousAt (fun s=>(physicalHingeFrameInv (M s)).mulVec (R i s) k) 0 := by
    unfold Matrix.mulVec dotProduct
    have H (j : Fin 4) : ContinuousAt (fun s=>physicalHingeFrameInv (M s) k j*R i s j) 0 :=
      (((continuous_apply_apply k j).continuousAt).comp (physicalHingeFrameInv_continuousAt M cM 0 hM)).mul
        ((continuous_apply j).continuousAt.comp (cR i).continuousAt)
    simp only [Fin.sum_univ_four]
    exact (((H 0).add (H 1)).add (H 2)).add (H 3)
  have hSign i : ∀ᶠ s in 𝓝 (0:ℝ), if pos i then
      0≤SignedGramAngle.orientedArea (v i s) (v (next i) s)
      else SignedGramAngle.orientedArea (v i s) (v (next i) s)≤0 := by
    have O : ContinuousAt (fun s=>SignedGramAngle.orientedArea (v i s) (v (next i) s)) 0 := by
      change ContinuousAt (fun s=>(v i s).axis*(v (next i) s).time-(v i s).time*(v (next i) s).axis) 0
      exact ((cb i 3).mul (cb (next i) 2)).sub ((cb i 2).mul (cb (next i) 3))
    have hi := signs i
    by_cases hi' : pos i=true
    · simp only [hi',ite_true] at hi ⊢
      exact (continuousAt_const.eventually_lt O (by simpa only [vi0] using hi)).mono fun _ e=>e.le
    · simp only [hi',Bool.false_eq_true,ite_false] at hi ⊢
      exact (O.eventually_lt continuousAt_const (by simpa only [vi0] using hi)).mono fun _ e=>e.le
  have hNearSp i : ∀ᶠ s in 𝓝 (0:ℝ),0<G (W i s) (W i s) := by
    apply continuousAt_const.eventually_lt (c (W i) (W i) (cW i) (cW i))
    change 0<G (projectedNormal G (x 0) (y 0) (R i 0)) (projectedNormal G (x 0) (y 0) (R i 0))
    rw [R0,Q]
    exact hSp i
  have NeS : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, if pos i then
      0≤SignedGramAngle.orientedArea (v i s) (v (next i) s)
      else SignedGramAngle.orientedArea (v i s) (v (next i) s)≤0 := by
    exact Filter.eventually_all.mpr hSign
  have NeP : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i,0<G (W i s) (W i s) := Filter.eventually_all.mpr hNearSp
  filter_upwards [hNearCone,hNearT,hNearM,NeS,NeP] with s sg st sm so sp
  have hcoord (i : I) : W i s=(v i s).time • U s+(v i s).axis • V s :=
    hingeProjection_exact_normal_coordinates P G hG (x s) (y s) (R i s) st sm
  have hpair (i j : I) : G (W i s) (W j s)=normalMetricPair (A s) (B s) (C s) (v i s) (v j s) := by
    rw [hcoord i,hcoord j]
    simp only [normalMetricPair,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,hG (V s) (U s),A,B,C]
    ring
  have hread (i : I) : a^2 • normalizedMovedCircuitData X a g ξ s i=
      (X i).after.movedSquaredEdges G ξ s := by
    unfold normalizedMovedCircuitData
    rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ha),one_smul]
  let E := fun i => (X i).after.movedSquaredEdges G ξ s
  have H (i : I) :
      (P.actualEdgeSchur (X i).after (E i) (X i).ray (X i).ray,
        P.actualEdgeSchur (X i).after (E i) (X (next i)).ray (X (next i)).ray,
        P.actualEdgeSchur (X i).after (E i) (X i).ray (X (next i)).ray)=
      (G (W i s) (W i s),G (W (next i) s) (W (next i) s),G (W i s) (W (next i) s)) :=
    indexed_actualMovedSchur_commonRays X next same G hG ξ s st i
  have rR (i : I) : P.actualEdgeSchur (X i).after (E i) (X i).ray (X i).ray=
      normalMetricPair (A s) (B s) (C s) (v i s) (v i s) :=
    (congrArg Prod.fst (H i)).trans (hpair i i)
  have rS (i : I) : P.actualEdgeSchur (X i).after (E i) (X (next i)).ray (X (next i)).ray=
      normalMetricPair (A s) (B s) (C s) (v (next i) s) (v (next i) s) :=
    (congrArg (fun z : ℝ×ℝ×ℝ=>z.2.1) (H i)).trans (hpair (next i) (next i))
  have rQ (i : I) : P.actualEdgeSchur (X i).after (E i) (X i).ray (X (next i)).ray=
      normalMetricPair (A s) (B s) (C s) (v i s) (v (next i) s) :=
    (congrArg (fun z : ℝ×ℝ×ℝ=>z.2.2) (H i)).trans (hpair i (next i))
  have he (i : I) : a^2 • normalizedMovedCircuitData X a g ξ s i=E i := hread i
  unfold actualNormalizedLengthDefect
  simp only [he,PhysicalNormalPlane.actualEdgeWedge,rR,rS,rQ]
  exact common_normal_metric_angle_sum_zero next pos (fun i=>v i s) _ _ _ sg.1 sg.2
    (fun i=>(hpair i i) ▸ sp i) so

#print axioms actual_frozen_moved_angles_zero_near
end
end SAQG.Sections.Gravity.ReggeInterpolation
