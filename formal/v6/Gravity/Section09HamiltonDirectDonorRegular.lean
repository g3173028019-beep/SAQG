import Gravity.Section09HamiltonDirectDonorSlope

/-! Ordinary differentiability of the native compared paths from the
same guarded packed sites and actual zero-extended computed direction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter Metric
open scoped Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
local notation "d" => originalMaterialSpacetimeDirections

theorem original_direct_packed_coordinates_smooth (S : RealTorusCinf PackedSectionSlot E)
    (b : E) : ContDiff ℝ ∞ (actualPackedCoordinates S id b) := by
  rw [original_direct_native_packed_axial]
  exact original_hActualAxialMap_smooth _ (contDiff_id.add
    (packedForwardAxisRead.toContinuousLinearMap.contDiff.comp (S.smooth b)))

private theorem near_ray_stays (S : RealTorusCinf PackedSectionSlot E)
    (U : Set E) (oU : IsOpen U) (x v : E) (hx : x∈U) :
    ∀ᶠ t : ℝ in 𝓝 (0:ℝ),x+t • v∈U := by
  let : IsTopologicalAddGroup E := S.graded.topologicalAdd
  let : ContinuousSMul ℝ E := S.graded.continuousSMul
  let ray:=fun t : ℝ=>x+t • v
  have rc : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have r0 : ray 0=x := by simp [ray]
  have U0 : U∈𝓝 (ray 0) := by rw [r0]; exact oU.mem_nhds hx
  exact rc.continuousAt.tendsto U0

/-- Both packed states are tested at the actual common moved point of
the off-support branch, not at an arbitrary raw representative. -/
theorem original_direct_packed_off_path_regular
    (S : RealTorusCinf PackedSectionSlot E) (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (x v : E) (U : Set E) (oU : IsOpen U) (hx : x∈U) (q : MovingInput)
    (R : E→MovingInput→CorrectionBackgroundProfile) (V : Set MovingInput)
    (valid : ∀ b∈U,(currentPackedForwardSite p X₀ (S.read b) (R b)).Valid V)
    (site : q∈V) (moved : actualPackedCoordinates S id x q∈V) :
    ∀ᶠ t : ℝ in 𝓝 (0:ℝ),
      HamiltonHorizontalPathRegular p (actualPackedImmersion S X₀ (x+t • v))
        (actualPackedImmersion S X₀ x) (actualPackedCoordinates S id (x+t • v))
        (actualPackedCoordinates S id x) q := by
  filter_upwards [near_ray_stays S U oU x v hx] with t ht
  let b:=x+t • v
  let y:=actualPackedCoordinates S id x q
  have A:=((valid b ht).2 q site).1
  have B:=((valid x hx).2 q site).1
  have C:=((valid b ht).2 y moved).1
  have D:=((valid x hx).2 y moved).1
  exact ⟨(original_direct_packed_coordinates_smooth S b).differentiable (by simp) _,
    (original_direct_packed_coordinates_smooth S x).differentiable (by simp) _,
    A.sx.differentiableAt (by simp),B.sx.differentiableAt (by simp),
    C.sx.differentiableAt (by simp),D.sx.differentiableAt (by simp),
    fun i=>(C.chart.lab i).differentiableAt,C.chart.compact.differentiableAt⟩

namespace ValidPackedDonor

theorem original_actual_packed_donor_native_directions_smooth
    (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) :
    ContDiff ℝ ∞ (D.W T k) ∧ ContDiff ℝ ∞ (D.ξ T k) := by
  classical
  exact D.valid.original_target_split_correction_smooth (hActualAxialMap D.Φ)
    D.smoothΦ.continuous D.dual D.wgt (actualNativeElevenMetric T k) (actualNativeElevenMark T k)
    D.inside (fun y _=>D.Hsmooth T k y) (fun y _=>(D.Msmooth T k).contDiffAt)

theorem original_actual_packed_donor_prepared_metric_symm
    (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) (q : MovingInput) (i j : Fin 4) :
    D.H T k q i j=D.H T k q j i := by
  unfold H actualPreparedDonorMetric
  simp only [actualMaterialTensorPullback,Matrix.of_apply]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have E (u : MovingInput) :
      targetMetricShare D.wgt (actualNativeElevenMetric T k) u a b =
      targetMetricShare D.wgt (actualNativeElevenMetric T k) u b a := by
    simp only [targetMetricShare,Matrix.smul_apply,actualNativeElevenMetric]
    rw [original_Hamilton_decoded_output_metric_symmetric (T.read k (spacetimeChart u.1)) a b]
  rw [E]
  ring

theorem original_direct_packed_donor_padded_path_regular
    (D : ValidPackedDonor) (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (X₀ : MovingInput→MovingInput) (U : Set E) (oU : IsOpen U) (x : E) (hx : x∈U) (k : F)
    (a : TorusCover) (here : a∈ball D.center D.paddedRadius)
    (deck : ∀ y j,D.Ψ (y+torusLattice j)=D.Ψ y+torusLattice j)
    (ψeq : actualPackedCoordinates S id x=hActualAxialMap D.Ψ)
    (same : D.L.X=actualPackedImmersion S X₀ x)
    (R : E→MovingInput→CorrectionBackgroundProfile) (V : Set MovingInput)
    (valid : ∀ b∈U,(currentPackedForwardSite D.L.p X₀ (S.read b) (R b)).Valid V)
    (site : hNormalizedSite a∈V)
    (moved : ∀ b∈U,actualPackedCoordinates S id b (hNormalizedSite a)∈V) :
    let q:=hNormalizedSite a
    let v:=D.correction S T k
    ∀ᶠ t : ℝ in 𝓝 (0:ℝ), HamiltonHorizontalPathRegular D.L.p
      (actualPackedImmersion S X₀ (x+t • v)) (fullHamiltonMaterialLine D.L.X (D.W T k) t)
      (actualPackedCoordinates S id (x+t • v))
      (materialAxialRetreat d (D.ξ T k) t ∘ hActualAxialMap D.Ψ) q := by
  intro q v
  have aux := D.original_periodic_donor_padded_slice_germs S T k a deck here
  have ax := aux.2.2.eq_of_nhdsWithin (original_hamilton_normalized_site_mem_slice a)
  have ax' : packedAxialRead S v q=packedAxialLinear (D.ξ T k (actualPackedCoordinates S id x q)) := by
    rw [ψeq]
    exact ax
  have sm:=D.original_actual_packed_donor_native_directions_smooth T k
  filter_upwards [near_ray_stays S U oU x v hx] with t ht
  let b:=x+t • v
  let φ:=materialAxialRetreat d (D.ξ T k) t ∘ hActualAxialMap D.Ψ
  have Y : actualPackedCoordinates S id b q=φ q := by
    have L := original_packed_native_axial_line S id x v q (D.ξ T k) t ax'
    rwa [ψeq] at L
  have yV : φ q∈V := Y ▸ moved b ht
  have phys := ((valid b ht).2 (φ q) yV).1
  have D₀ : DifferentiableAt ℝ D.L.X q := by
    rw [same,original_direct_native_packed_immersion]
    exact ((valid x hx).2 q site).1.sx.differentiableAt (by simp)
  have D₁ : DifferentiableAt ℝ D.L.X (φ q) := by
    rw [same,original_direct_native_packed_immersion]
    exact ((valid x hx).2 _ yV).1.sx.differentiableAt (by simp)
  have Hξ : Differentiable ℝ (materialAxialRetreat d (D.ξ T k) t) := by
    have A : Differentiable ℝ (materialAxialVelocity d (D.ξ T k)) := by
      unfold materialAxialVelocity
      exact (ContDiff.sum (fun i _=>
        (((contDiff_apply ℝ (fun _ : Fin 4=>ℝ) i).comp sm.2).smul contDiff_const))).differentiable (by simp)
    unfold materialAxialRetreat
    exact differentiable_id.sub (A.const_smul t)
  have A₀ := ((valid b ht).2 q site).1.sx.differentiableAt (by simp)
  have P := (original_hActualAxialMap_smooth _ D.smoothΨ).differentiable (by simp)
  exact ⟨(original_direct_packed_coordinates_smooth S b).differentiable (by simp) _,
    (Hξ.comp P) q,A₀,D₀.add ((sm.1.differentiable (by simp) q).const_smul t),
    phys.sx.differentiableAt (by simp),D₁.add ((sm.1.differentiable (by simp) (φ q)).const_smul t),
    fun i=>(phys.chart.lab i).differentiableAt,phys.chart.compact.differentiableAt⟩

#print axioms original_direct_packed_coordinates_smooth
#print axioms original_direct_packed_off_path_regular
#print axioms original_actual_packed_donor_native_directions_smooth
#print axioms original_actual_packed_donor_prepared_metric_symm
#print axioms original_direct_packed_donor_padded_path_regular
end ValidPackedDonor
end SAQG.Sections.Gravity.Hamilton09
