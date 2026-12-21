import Gravity.Section09HamiltonPackedDonorLocalSlope

/-! The original packed interior correction is read on every lattice
representative. Outside all expanded physical charts its actual
physical derivative vanishes, even if the output window is nonzero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
open Set Filter Metric
open scoped Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual

namespace ValidPackedDonor

private theorem nativeSliceWeight_zero (D : ValidPackedDonor) (a : TorusCover)
    (outside : a∉closedBall D.center D.radius) : D.wgt (hNormalizedSite a)=0 := by
  by_contra N
  have M := D.support (D.projection (hNormalizedSite a) (subset_tsupport _ N))
  change spacetimeChart (spacetimeChart.symm a)∈closedBall D.center D.radius at M
  exact outside (by simpa only [spacetimeChart.apply_symm_apply] using M)

def originalPeriodicDonorWeight (D : ValidPackedDonor) : PhysicalTargetWeight where
  value := fun a=>periodize (fun z : ℝ×TorusCover=>D.wgt (hNormalizedSite z.2)) (0,a)
  smooth := by
    have S : ContDiff ℝ ∞ hNormalizedSite := spacetimeChart.symm.contDiff.prodMk contDiff_const
    exact (periodize_smooth _ _ _
      (D.smoothWeight.comp (S.comp contDiff_snd))
      (fun _ a h=>D.nativeSliceWeight_zero a h)).comp (contDiff_const.prodMk contDiff_id)
  periodic := fun a j=>periodize_periodic _ j 0 a

theorem original_periodic_donor_weight_at_padded (D : ValidPackedDonor) (a : TorusCover)
    (A : a∈ball D.center D.paddedRadius) :
    D.originalPeriodicDonorWeight.value a=D.wgt (hNormalizedSite a) := by
  have S : D.paddedRadius<1/2 := by
    unfold paddedRadius
    linarith [D.small]
  have R : D.radius≤D.paddedRadius :=
    (le_add_of_nonneg_right D.slackNonneg).trans D.radius_lt_pad.le
  change periodize (fun z : ℝ×TorusCover=>D.wgt (hNormalizedSite z.2)) (0,a)=_
  simpa only [latticeVector_zero,sub_zero] using
    (periodize_chart_readback (fun z : ℝ×TorusCover=>D.wgt (hNormalizedSite z.2)) S
      (fun _ y h=>D.nativeSliceWeight_zero y (fun J=>h (closedBall_subset_closedBall R J)))
      0 a 0 (by simpa only [latticeVector_zero,sub_zero] using ball_subset_closedBall A))

theorem original_periodic_donor_weight_off_translates (D : ValidPackedDonor) (a : TorusCover)
    (A : a∉translates D.center (D.radius+D.slack)) : D.originalPeriodicDonorWeight.value a=0 :=
  periodize_zero_exterior (fun z : ℝ×TorusCover=>D.wgt (hNormalizedSite z.2)) D.center D.radius
    (fun _ y h=>D.nativeSliceWeight_zero y h) 0 a (fun ⟨j,J⟩=>A ⟨j,closedBall_subset_closedBall (le_add_of_nonneg_right D.slackNonneg) J⟩)

theorem original_packed_donor_off_translates_slope
    (D : ValidPackedDonor) (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (Xref ψref : MovingInput→MovingInput) (χ : PhysicalTargetWeight)
    (B : MovingInput→MaterialSmallMatrix×ℝ) (x : E) (k : F) (a : TorusCover)
    (deck : ∀ y j,D.Ψ (y+torusLattice j)=D.Ψ y+torusLattice j)
    (outside : a∉translates D.center (D.radius+D.slack))
    (ψeq : actualPackedCoordinates S ψref x=hActualAxialMap D.Ψ) :
    let q := hNormalizedSite a
    let r := D.correction S T k
    (χ.value a≠0 → ∀ᶠ t : ℝ in 𝓝 (0:ℝ),
      HamiltonHorizontalPathRegular D.L.p (actualPackedImmersion S Xref (x+t • r))
        (actualPackedImmersion S Xref x) (actualPackedCoordinates S ψref (x+t • r))
        (actualPackedCoordinates S ψref x) q) →
    ∀ j : HamiltonPhysicalRow,
      HasDerivAt (fun t : ℝ=>encodeHamiltonPhysical
        (actualPackedHamiltonOutput S D.L.p Xref ψref
          (fun y=>χ.value (packedNativeIndex y)) B (x+t • r) q) j) 0 0 := by
  intro q r reg j
  let ψ:=actualPackedCoordinates S ψref x
  let X:=actualPackedImmersion S Xref x
  let H:=fun y=>χ.value (packedNativeIndex y)
  have Q : ψ q=hNormalizedSite (D.Ψ a) := by
    change actualPackedCoordinates S ψref x (hNormalizedSite a)=_
    rw [ψeq,original_Hamilton_normalized_moved_site]
  have Hq : H q=χ.value a := congrArg χ.value (spacetimeChart.apply_symm_apply a)
  have G := D.original_periodic_donor_off_translates_slice_germs S T k a deck outside
  have E : encodeHamiltonPhysical (0,0)=0 := by funext j; cases j <;> rfl
  have zeroW : fullHamiltonMaterialLine X (fun _=>0) = fun _=>X := by
    funext t y
    simp [fullHamiltonMaterialLine]
  have zeroA (t : ℝ) : materialAxialRetreat d (fun _=>0) t ∘ ψ=ψ := by
    funext y
    simp [materialAxialRetreat,materialAxialVelocity]
  have P := original_packed_physical_slice_filled_line_germ S D.L.p Xref ψref X (fun _=>0) H B
    (fun _=>0) (fun _=>0) (fun _=>0) x r q (original_hamilton_normalized_site_mem_slice _)
    (by rw [show actualPackedCoordinates S ψref x q=ψ q from rfl,Q]; exact original_hamilton_normalized_site_mem_slice _)
    (fun _=>EventuallyEq.rfl) (fun _=>EventuallyEq.rfl)
    (fun _=>G.1.mono (fun y h=>h.trans (map_zero (packedMaterialLinear (packedNativeIndex y))).symm))
    (fun _=>by
      change ∀ᶠ y in 𝓝[hamiltonPhysicalSlice] (ψ q), _
      rw [Q]
      exact G.2.1.mono (fun y h=>h.trans (map_zero (packedMaterialLinear (packedNativeIndex y))).symm))
    (fun _=>G.2.2.mono (fun _ h=>h.trans (map_zero packedAxialLinear).symm))
    (fun hc=>(reg (Hq ▸ hc)).mono fun t ht=>by
      change HamiltonHorizontalPathRegular D.L.p _ (fullHamiltonMaterialLine X (fun _=>0) t) _
        (materialAxialRetreat d (fun _=>0) t ∘ ψ) q
      rw [zeroW,zeroA]
      exact ht)
    ((D.original_periodic_donor_exterior_read_zero S T k q).trans E.symm) (fun _ _=>rfl)
  apply (hasDerivAt_const (0:ℝ)
    (encodeHamiltonPhysical (actualPackedHamiltonOutput S D.L.p Xref ψref H B x q) j)).congr_of_eventuallyEq
  filter_upwards [P] with t h
  apply congrArg (fun y=>encodeHamiltonPhysical y j)
  change actualPackedHamiltonOutput S D.L.p Xref ψref H B (x+t • r) q=_
  rw [h]
  unfold fullHamiltonFilledLine actualPackedHamiltonOutput
  rw [zeroW,zeroA]
  simp only [smul_zero,mul_zero,add_zero]
  rfl

/-- All representatives of the literally packed, preweighted original
piece. The forward hypothesis is its steady-field identity, not a
derivative, and both nonlinear maps and their regularity stay fixed
throughout the path. -/
theorem original_actual_periodic_packed_donor_forward_slope
    (D : ValidPackedDonor) (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (U : Set E) (oU : IsOpen U) (Fwd : E→F)
    (Xref ψref : MovingInput→MovingInput) (χ : PhysicalTargetWeight)
    (B : MovingInput→MaterialSmallMatrix×ℝ)
    (nativeRead : ∀ x∈U,∀ a,T.read (Fwd x) a =
      encodeHamiltonPhysical (actualPackedHamiltonOutput S D.L.p Xref ψref
        (fun y=>χ.value (packedNativeIndex y)) B x (hNormalizedSite a)))
    (x : E) (hx : x∈U) (k : F)
    (deck : ∀ y j,D.Ψ (y+torusLattice j)=D.Ψ y+torusLattice j)
    (coord : D.L.d=d) (dual : D.dual=e)
    (ψeq : actualPackedCoordinates S ψref x=hActualAxialMap D.Ψ)
    (sΨ : ContDiff ℝ ∞ (hActualAxialMap D.Ψ))
    (plane : ∀ a,RespectsMaterialCoordinatePlane (hActualAxialMap D.Ψ) d e (hNormalizedSite a))
    (sym : ∀ a i j,D.H T k (hNormalizedSite (D.Ψ a)) i j=D.H T k (hNormalizedSite (D.Ψ a)) j i)
    (base : ∀ a∈ball D.center D.paddedRadius,χ.value a≠0 →
      actualPackedImmersion S Xref x =ᶠ[𝓝[hamiltonPhysicalSlice] (hNormalizedSite a)] D.L.X)
    (moved : ∀ a∈ball D.center D.paddedRadius,χ.value a≠0 →
      actualPackedImmersion S Xref x =ᶠ[𝓝[hamiltonPhysicalSlice] (hNormalizedSite (D.Ψ a))] D.L.X)
    (reg : ∀ a∈ball D.center D.paddedRadius,χ.value a≠0 → ∀ᶠ t : ℝ in 𝓝 (0:ℝ),
      HamiltonHorizontalPathRegular D.L.p
        (actualPackedImmersion S Xref (x+t • D.correction S T k))
        (fullHamiltonMaterialLine D.L.X (D.W T k) t)
        (actualPackedCoordinates S ψref (x+t • D.correction S T k))
        (materialAxialRetreat d (D.ξ T k) t ∘ hActualAxialMap D.Ψ) (hNormalizedSite a))
    (regOff : ∀ a∉translates D.center (D.radius+D.slack),χ.value a≠0 →
      ∀ᶠ t : ℝ in 𝓝 (0:ℝ), HamiltonHorizontalPathRegular D.L.p
        (actualPackedImmersion S Xref (x+t • D.correction S T k))
        (actualPackedImmersion S Xref x)
        (actualPackedCoordinates S ψref (x+t • D.correction S T k))
        (actualPackedCoordinates S ψref x) (hNormalizedSite a)) :
    ∀ a j,HasDerivAt (fun t : ℝ=>T.read (Fwd (x+t • D.correction S T k)) a j)
      (χ.value a*(D.originalPeriodicDonorWeight.value a*T.read k a j)) 0 := by
  let v:=D.correction S T k
  let H:=fun y=>χ.value (packedNativeIndex y)
  let : IsTopologicalAddGroup E := S.graded.topologicalAdd
  let : ContinuousSMul ℝ E := S.graded.continuousSMul
  let ray:=fun t : ℝ=>x+t • v
  have rc : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have r0 : ray 0=x := by simp [ray]
  have U0 : U∈𝓝 (ray 0) := by rw [r0]; exact oU.mem_nhds hx
  have near : ∀ᶠ t in 𝓝 (0:ℝ),ray t∈U := rc.continuousAt.tendsto U0
  have actual (a : TorusCover) (j : HamiltonPhysicalRow) :
      (fun t : ℝ=>T.read (Fwd (ray t)) a j) =ᶠ[𝓝 (0:ℝ)]
        fun t=>encodeHamiltonPhysical (actualPackedHamiltonOutput S D.L.p Xref ψref H B
          (ray t) (hNormalizedSite a)) j :=
    near.mono (fun t ht=>congrFun (nativeRead (ray t) ht a) j)
  intro a j
  by_cases G : a∈translates D.center (D.radius+D.slack)
  · obtain ⟨l,L⟩:=G
    let b:=a-latticeVector l
    have bEq : b+torusLattice l=a := sub_add_cancel _ _
    have bIn : b∈ball D.center D.paddedRadius :=
      mem_ball.mpr ((mem_closedBall.mp L).trans_lt D.radius_lt_pad)
    have K : H (hNormalizedSite b)=χ.value b := congrArg χ.value (spacetimeChart.apply_symm_apply b)
    have P := D.original_packed_donor_padded_native_slope S T Xref ψref H B x k b deck bIn
      coord dual ψeq sΨ (fun h=>base b bIn (K ▸ h)) (fun h=>moved b bIn (K ▸ h))
      (fun h=>reg b bIn (K ▸ h)) (fun _=>plane b) (fun _=>sym b) j
    have cQ : χ.value a=χ.value b := bEq ▸ χ.periodic b l
    have wQ : D.originalPeriodicDonorWeight.value a=D.wgt (hNormalizedSite b) :=
      (bEq ▸ D.originalPeriodicDonorWeight.periodic b l).trans (D.original_periodic_donor_weight_at_padded b bIn)
    have kQ : T.read k a=T.read k b := bEq ▸ T.periodic k b l
    rw [cQ,wQ,kQ,←mul_assoc,←K]
    refine (P.congr_of_eventuallyEq (actual b j)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun t=>congrFun (bEq ▸ T.periodic (Fwd (ray t)) b l) j
  · have N := D.original_packed_donor_off_translates_slope S T Xref ψref χ B x k a deck G ψeq
      (regOff a G) j
    rw [D.original_periodic_donor_weight_off_translates a G,zero_mul,mul_zero]
    exact N.congr_of_eventuallyEq (actual a j)

#print axioms original_periodic_donor_weight_at_padded
#print axioms original_periodic_donor_weight_off_translates
#print axioms original_packed_donor_off_translates_slope
#print axioms original_actual_periodic_packed_donor_forward_slope
end ValidPackedDonor
end SAQG.Sections.Gravity.Hamilton09
