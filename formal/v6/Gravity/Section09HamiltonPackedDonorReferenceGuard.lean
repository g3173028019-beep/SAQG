import Gravity.Section09HamiltonGuardedRawDonor
import Gravity.Section09HamiltonNormalizedDonorKernel

/-! Concrete reference-domain membership for the state-only compact
cutoff. Site x stays a lifted native variable; only the ordinary
periodic packed displacement is differentiated as a periodic section. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 5000
open Set
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask

namespace FixedDonorChartReference
attribute [local irreducible] PhysicalDonorKernelCharts.order PhysicalDonorKernelCharts.jointDomain
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]

theorem original_packed_chart_jet_reads_native_at_order
    (B : FixedDonorChartReference) (D : ValidPackedDonor)
    (axes : D.L.d=originalMaterialSpacetimeDirections)
    (n : ℕ) (w : TorusCover→HamiltonCoord→ℝ) {U : Set TorusCover} (oU : IsOpen U)
    (Usite : U⊆B.sites) (validSite : MapsTo hNormalizedSite U D.region)
    (sw : ContDiffOn ℝ ∞ w U)
    (currentX : EqOn (D.L.X ∘ hNormalizedSite) (fun x=>B.base x+unpackMaterialTangent x (w x)) U)
    (currentR : EqOn (D.L.R ∘ hNormalizedSite) B.normals U)
    (x : TorusCover) (hx : x∈U) :
    let a := actualCorrectionDirectionalJet coverAxis n w x
    (a,x)∈B.jetOpen n ∧
    B.chartJet n (a,x)=actualCorrectionDirectionalJet D.L.d n D.rawOutputState (hNormalizedSite x) := by
  intro a
  have sX : ContDiffOn ℝ ∞ D.L.X D.region := fun q hq=>(D.valid.2 q hq).1.sx.contDiffWithinAt
  have sR : ContDiffOn ℝ ∞ D.L.R D.region := contDiffOn_pi.mpr fun i q hq=>
    ((D.valid.2 q hq).1.sr i).contDiffWithinAt
  have sD : ContDiffOn ℝ ∞ D.rawOutputState D.region := (sX.prodMk sR).prodMk contDiffOn_const
  let X : TorusCover→LocalInput := fun y=>(y,w y)
  have Xsm : ContDiffOn ℝ ∞ X U := contDiff_id.contDiffOn.prodMk sw
  have Xin : MapsTo X U B.chartDomain := fun _ h=>Usite h
  have Xread : EqOn (D.rawOutputState ∘ hNormalizedSite) (B.rawChart ∘ X) U := by
    intro y hy
    change ((D.L.X (hNormalizedSite y),D.L.R (hNormalizedSite y)),(0,(0,(1,1)))) =
      (rebuildFixedBaseCorrectionProfile (packedMaterialAngle y,B.base y,hDecode (w y),B.normals y),_)
    have Xeq : D.L.X (hNormalizedSite y)=B.base y+unpackMaterialTangent y (w y) := currentX hy
    have Req : D.L.R (hNormalizedSite y)=B.normals y := currentR hy
    rw [original_fixed_base_coefficient_profile_readback,Xeq,Req]
  have add : addSiteJet n (a,x)=actualCorrectionDirectionalJet coverAxis n X x :=
    original_add_site_jet_exact n w oU sw x hx
  have frontJet : addSiteJet n (a,x)∈correctionNativeChartJetDomain B.chartDomain n := by
    rw [add]
    exact original_actual_native_chart_jet_domain coverAxis X Xin n hx
  refine ⟨Set.mem_preimage.mpr frontJet,?_⟩
  have H := original_actual_native_chart_jet_exact coverAxis X (D.rawOutputState ∘ hNormalizedSite)
    B.rawChart B.chartDomain_open B.rawChart_smooth oU Xsm Xin Xread n hx
  have qV := validSite hx
  rw [axes,original_native_jet_equals_scaled_cover_jet D.rawOutputState D.valid.1 sD n x qV]
  unfold chartJet
  apply congrArg (normalizeActualJet n)
  rw [add]
  exact H.symm

theorem original_current_profile_enters_packed_coefficient_guard
    (B : FixedDonorChartReference) (D : ValidPackedDonor) (C : PhysicalDonorKernelCharts D.L.p)
    (axes : D.L.d=originalMaterialSpacetimeDirections)
    (guard : MapsTo D.L.physicalFourthJet D.region
      (ringWholeProfileGuard D.L.p C.profile C.decoder C.mark))
    (w : TorusCover→HamiltonCoord→ℝ) {U : Set TorusCover} (oU : IsOpen U)
    (Usite : U⊆B.sites) (validSite : MapsTo hNormalizedSite U D.region)
    (sw : ContDiffOn ℝ ∞ w U)
    (currentX : EqOn (D.L.X ∘ hNormalizedSite) (fun x=>B.base x+unpackMaterialTangent x (w x)) U)
    (currentR : EqOn (D.L.R ∘ hNormalizedSite) B.normals U)
    (T : PhysicalTarget F) :
    ∀ x∈U,(actualCorrectionDirectionalJet coverAxis C.order w x,x)∈B.packedKernelDomain C := by
  have raw := (D.original_guarded_current_raw_donor_kernel C guard T).1
  intro x hx
  have E := B.original_packed_chart_jet_reads_native_at_order D axes C.order
    w oU Usite validSite sw currentX currentR x hx
  exact ⟨E.1,show B.chartJet C.order (actualCorrectionDirectionalJet coverAxis C.order w x,x)∈C.jointDomain
    from E.2.symm ▸ raw (validSite hx)⟩

end FixedDonorChartReference

#print axioms FixedDonorChartReference.original_packed_chart_jet_reads_native_at_order
#print axioms FixedDonorChartReference.original_current_profile_enters_packed_coefficient_guard
end SAQG.Sections.Gravity.Hamilton09
