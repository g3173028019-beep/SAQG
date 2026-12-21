import Gravity.Section09HamiltonNormalizedDonorKernel
import Gravity.Section09HamiltonPackedDonorReferenceGuard

/-! Direct active-site readback of the packed finite jet coefficient.
This is the actual independent native X/R reconstruction; the material
angle is from the fixed registered input location. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency true
open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask

theorem hDecode_material_of_zero_chart (w : MovingInput) :
    hDecode (packedMaterialTangent 0 w)=w := by
  apply Prod.ext
  · rcases w with ⟨⟨a,b,c,d⟩,v⟩
    rfl
  · funext j
    fin_cases j <;> simp [hDecode,packedMaterialTangent,packedMaterialAngle,
      originalRotateRegisteredOffsets]

namespace FixedDonorChartReference
attribute [local irreducible] PhysicalDonorKernelCharts.order PhysicalDonorKernelCharts.rowLayout
  PhysicalDonorKernelCharts.rowKernel PhysicalDonorKernelCharts.rawJointRead
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]


theorem original_native_output_route_exact (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F)
    (x : TorusCover) :
    packedNativeOutputRouting x (D.nativeRawRead T k (hNormalizedSite x)) =
      packedNativeDonorLocal id (D.W T k) (D.ξ T k) x := by
  have E := hDecode_material_of_zero_chart (D.W T k (hNormalizedSite x))
  change packedInteriorLinear x
    (hDecode (packedMaterialTangent 0 (D.W T k (hNormalizedSite x))),D.ξ T k (hNormalizedSite x))=_
  rw [E]
  rfl


theorem original_operator_application_on_exact_native_jets
    (B : FixedDonorChartReference) (r : ℕ)
    (R : CorrectionJet OriginalCorrectionOutputState r→NativePreparedJet r→L[ℝ](RawNativeDonorRow→ℝ))
    (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) (x : TorusCover)
    (j : StateJet r) (u : NativePreparedJet r)
    (state : B.chartJet r (j,x)=actualCorrectionDirectionalJet D.L.d r D.rawOutputState (hNormalizedSite x))
    (force : normalizeActualJet r u=
      actualCorrectionDirectionalJet D.L.d r (D.nativeForceSlots T k) (hNormalizedSite x))
    (read : R (actualCorrectionDirectionalJet D.L.d r D.rawOutputState (hNormalizedSite x))
      (actualCorrectionDirectionalJet D.L.d r (D.nativeForceSlots T k) (hNormalizedSite x))=
      D.nativeRawRead T k (hNormalizedSite x)) :
    B.packedKernelAt R (j,x) u=packedNativeDonorLocal id (D.W T k) (D.ξ T k) x := by
  rw [packedKernelAt_apply,state,force,read]
  exact original_native_output_route_exact D T k x

/-- At every genuine normalized physical site in its fixed chart,
the guarded finite coefficient gives the exact actual donor packed
displacement. Neither site nor state coefficient depends on forcing. -/
theorem original_packed_native_joint_kernel_reads_actual_donor
    (B : FixedDonorChartReference) (D : ValidPackedDonor) (C : PhysicalDonorKernelCharts D.L.p)
    (axes : D.L.d=originalMaterialSpacetimeDirections)
    (guard : MapsTo D.L.physicalFourthJet D.region
      (ringWholeProfileGuard D.L.p C.profile C.decoder C.mark))
    (w : TorusCover→HamiltonCoord→ℝ) {U : Set TorusCover} (oU : IsOpen U)
    (Usite : U⊆B.sites) (validSite : MapsTo hNormalizedSite U D.region)
    (sw : ContDiffOn ℝ ∞ w U)
    (currentX : EqOn (D.L.X ∘ hNormalizedSite)
      (fun x=>B.base x+unpackMaterialTangent x (w x)) U)
    (currentR : EqOn (D.L.R ∘ hNormalizedSite) B.normals U)
    (T : PhysicalTarget F) (k : F) (x : TorusCover) (hx : x∈U) :
    let a := actualCorrectionDirectionalJet coverAxis C.order w x
    (a,x)∈B.packedKernelDomain C ∧
    B.packedKernelAt C.rawJointRead (a,x)
      (actualCorrectionDirectionalJet coverAxis C.order (D.preparedDonorCoverForcing T k) x) =
      packedNativeDonorLocal id (D.W T k) (D.ξ T k) x := by
  intro a
  have physical := B.original_packed_chart_jet_reads_native_at_order
    D axes C.order w oU Usite validSite sw currentX currentR x hx
  have raw := D.original_guarded_current_raw_donor_kernel C guard T
  have Q := validSite hx
  have insideRaw : B.chartJet C.order (a,x)∈C.jointDomain :=
    physical.2.symm ▸ raw.1 Q
  refine ⟨⟨physical.1,insideRaw⟩,?_⟩
  have smForce : ContDiffOn ℝ ∞ (D.nativeForceSlots T k) D.region := by
    apply contDiffOn_pi.mpr
    intro j
    cases j with
    | none => exact (D.Msmooth T k).contDiffOn
    | some j => exact fun q _=>(D.Hsmooth T k q j.1 j.2).contDiffWithinAt
  have fEq : normalizeActualJet C.order
      (actualCorrectionDirectionalJet coverAxis C.order (D.preparedDonorCoverForcing T k) x) =
      actualCorrectionDirectionalJet D.L.d C.order (D.nativeForceSlots T k) (hNormalizedSite x) := by
    rw [axes]
    exact (original_native_jet_equals_scaled_cover_jet (D.nativeForceSlots T k)
      D.valid.1 smForce C.order x Q).symm
  exact B.original_operator_application_on_exact_native_jets C.order C.rawJointRead D T k x a _
    physical.2 fEq (raw.2 k _ Q)

#print axioms original_native_output_route_exact
#print axioms original_operator_application_on_exact_native_jets
#print axioms original_packed_native_joint_kernel_reads_actual_donor
end FixedDonorChartReference
end SAQG.Sections.Gravity.Hamilton09

