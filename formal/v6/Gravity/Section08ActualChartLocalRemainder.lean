import Gravity.Section08ActualPointwiseHingeRemainder
import Gravity.Section08ActualRechartedHingeResponse

/-! The localized pointwise error of the original action uses its own
hinge scale: the true recharted maximum incident scale is exactly the
affine chart factor times the original registered maximum. This
supplies the correct input to physical weighted owner-volume packing. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes GeodesicRescaled
open scoped Topology
noncomputable section
set_option maxHeartbeats 1650000

variable {Q T E H : ℕ→Type} {R R' : PhysicalFiniteRefinement Q T E H}

theorem PhysicalChartedHingeRegistry.actual_registered_local_scale
    {n : ℕ} {h : H n} {Ψ : Coord→Coord} (C : PhysicalChartedHingeRegistry R R' n h Ψ) :
    (R'.registry n).localHingeScale h=C.B*(R.registry n).localHingeScale h := by
  let D := R.registry n
  let D' := R'.registry n
  have H (i : actualHingeCircuitIndex R n h) :
      (D'.indexedIncidence h (C.mapIndex i)).after.h=C.B*(D.indexedIncidence h i).after.h := by
    exact congrArg AffineCell.h (C.transported i)
  have i' : C.mapIndex (C.mapIndex.symm (D'.maxIncidentIndex h))=D'.maxIncidentIndex h :=
    C.mapIndex.apply_symm_apply _
  apply le_antisymm
  · change (D'.indexedIncidence h (D'.maxIncidentIndex h)).after.h≤_
    rw [←i',H]
    exact mul_le_mul_of_nonneg_left (D.indexedAfter_size_le_hingeScale h _) C.posB.le
  · have X := D'.indexedAfter_size_le_hingeScale h (C.mapIndex (D.maxIncidentIndex h))
    rw [H] at X
    exact X

theorem actual_chart_local_hinge_remainder
    (G : PhysicalGeodesicHistory R) (G' : PhysicalGeodesicHistory R')
    (Ashape : UniformCausalShape R')
    (t : ℝ) (Ψ : Coord→Coord) (Ω : Set Coord)
    (K : SamePhysicalChartControl G G' Ψ Ω t)
    (reg : ∀ n h,PhysicalChartedHingeRegistry R R' n h Ψ)
    (vertex : ∀ n q i,(R'.cell n q).S.vertex i=Ψ ((R.cell n q).S.vertex i))
    (L B : ℝ) (hL : 0≤L) (hB : 0≤B)
    (speed : ∀ n q i j,SamePhysicalChartEdgeSize (G.edge n q i j) (G'.edge n q i j) Ψ Ω t L B)
    (orient : ∀ n h i,G'.pos n h ((reg n h).mapIndex i)=G.pos n h i)
    (strict : ∀ n h i,(actualHingePlane R n h).edgeTangentDet (actualHingeIncidence R n h i).after
      (G.squaredEdges n (R.incidentCell n h i) t)≠0)
    (z : ∀ n,H n→Ref 2) (Cshape Step RefB Rem Geo AreaB AreaDelta LinB : ℝ)
    (hCshape : 0<Cshape) (hStep : 0≤Step) (hRef : 0≤RefB)
    (hRem : 0≤Rem) (hGeo : 0≤Geo) (hArea : 0≤AreaB) (hDel : 0≤AreaDelta) (hLin : 0≤LinB)
    (shape : ∀ n q,‖((R'.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤Cshape)
    (hg : Differentiable ℝ (fun x=>G'.g (t,x))) :
    ∃ ε>0,∃ δ>0,∃ M≥0,∀ r≥0,∀ n,
      (∀ h,‖G'.g (t,R'.hingeSample z n h)-flatPairContinuous‖≤ε) →
      PhysicalCircuitSizeInputs G' z n t r δ Step RefB Rem Geo AreaB AreaDelta LinB →
      ∀ h, |2*G.hingeArea n h t*G.hingeDefect n h t-2*R'.taylorFlatArea n h*
        (R'.registry n).defect (G'.taylorPerturbation t (R'.hingeSample z n h)) h|≤
        (M*r^2)*((reg n h).B*(R.registry n).localHingeScale h)^4 := by
  obtain ⟨ε,hε,δ,hδ,M,hM,W⟩ := physical_geodesic_pointwise_weighted_taylor_from_actual_cancellations
    Ashape G' z (fun _=>1) t Cshape 1 Step RefB Rem Geo AreaB AreaDelta LinB hCshape zero_le_one
    hStep hRef hRem hGeo hArea hDel hLin shape (by intro n h; norm_num) hg
  refine ⟨ε,hε,δ,hδ,M,hM,fun r hr n near V h=>?_⟩
  have J := G.actual_recharted_hingeArea_and_defect G' n h t Ψ Ω K (reg n h) (vertex n)
    L B hL hB (speed n) (orient n h) (strict n h)
  have E := W r hr n near V h
  simpa only [mul_one,(reg n h).actual_registered_local_scale,J.1,J.2] using E

#print axioms PhysicalChartedHingeRegistry.actual_registered_local_scale
#print axioms actual_chart_local_hinge_remainder
end
end SAQG.Sections.Gravity.ReggeInterpolation
