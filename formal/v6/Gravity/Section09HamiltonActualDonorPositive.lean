import Gravity.Section09HamiltonActualDonorGuardWindow
import Gravity.Section09HamiltonNormalizedDonorReadback

/-! Actual positive-site input to the cited right-family composition:
every active source site belongs to the common compact state range
and evaluates the exact native, already-preweighted donor operator. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2800
open Set Metric
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder

variable {Ix E F : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

attribute [local irreducible] PhysicalDonorKernelCharts.order PhysicalDonorKernelCharts.jointDomain
  PhysicalDonorKernelCharts.rowLayout PhysicalDonorKernelCharts.rowKernel PhysicalDonorKernelCharts.rawJointRead
  FixedDonorChartReference.packedKernelAt

private theorem nativePositiveAtActualParameter
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (B : FixedDonorChartReference) (D : ValidPackedDonor) (C : PhysicalDonorKernelCharts D.L.p)
    (axes : D.L.d=originalMaterialSpacetimeDirections)
    (guard : MapsTo D.L.physicalFourthJet D.region (ringWholeProfileGuard D.L.p C.profile C.decoder C.mark))
    (a : E) (k : F) (X₀ : MovingInput→MovingInput)
    {V : Set TorusCover} (oV : IsOpen V) (site : V⊆B.sites)
    (validSite : MapsTo hNormalizedSite V D.region)
    (sameX : EqOn D.L.X (actualPackedImmersion S X₀ a) D.region)
    (sameBase : EqOn B.base (X₀ ∘ hNormalizedSite) V)
    (sameR : EqOn (D.L.R ∘ hNormalizedSite) B.normals V)
    (x : TorusCover) (hx : x∈V) :
    let v := actualCorrectionDirectionalJet coverAxis C.order
      (fun y i=>S.read a y (.inl (.inl i))) x
    B.packedKernelAt C.rawJointRead (v,x)
      (actualCorrectionDirectionalJet coverAxis C.order (D.preparedDonorCoverForcing T k) x) =
      packedNativeDonorLocal id (D.W T k) (D.ξ T k) x := by
  let w : TorusCover→HamiltonCoord→ℝ := fun y i=>S.read a y (.inl (.inl i))
  have sm : ContDiffOn ℝ ∞ w V :=
    (packedForwardMaterialRead.toContinuousLinearMap.contDiff.comp (S.smooth a)).contDiffOn
  have xEq : EqOn (D.L.X ∘ hNormalizedSite) (fun y=>B.base y+unpackMaterialTangent y (w y)) V := by
    intro y hy
    have aSite : packedNativeIndex (hNormalizedSite y)=y := spacetimeChart.apply_symm_apply y
    have Xeq : D.L.X (hNormalizedSite y)=actualPackedImmersion S X₀ a (hNormalizedSite y) :=
      sameX (validSite hy)
    have base : B.base y=X₀ (hNormalizedSite y) := sameBase hy
    change D.L.X (hNormalizedSite y)=B.base y+unpackMaterialTangent y (w y)
    rw [Xeq,base]
    unfold actualPackedImmersion packedMaterialRead
    rw [aSite]
  have H := B.original_packed_native_joint_kernel_reads_actual_donor
    D C axes guard w oV site validSite sm xEq sameR T k x hx
  exact H.2

private theorem nativePositiveAtFixedParameter {p : ChartParameters}
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (B : FixedDonorChartReference) (D : ValidPackedDonor) (C : PhysicalDonorKernelCharts p)
    (sameP : D.L.p=p) (axes : D.L.d=originalMaterialSpacetimeDirections)
    (guard : MapsTo D.L.physicalFourthJet D.region (ringWholeProfileGuard p C.profile C.decoder C.mark))
    (a : E) (k : F) (X₀ : MovingInput→MovingInput)
    {V : Set TorusCover} (oV : IsOpen V) (site : V⊆B.sites)
    (validSite : MapsTo hNormalizedSite V D.region)
    (sameX : EqOn D.L.X (actualPackedImmersion S X₀ a) D.region)
    (sameBase : EqOn B.base (X₀ ∘ hNormalizedSite) V)
    (sameR : EqOn (D.L.R ∘ hNormalizedSite) B.normals V)
    (x : TorusCover) (hx : x∈V) :
    let v := actualCorrectionDirectionalJet coverAxis C.order
      (fun y i=>S.read a y (.inl (.inl i))) x
    B.packedKernelAt C.rawJointRead (v,x)
      (actualCorrectionDirectionalJet coverAxis C.order (D.preparedDonorCoverForcing T k) x) =
      packedNativeDonorLocal id (D.W T k) (D.ξ T k) x := by
  cases sameP
  exact nativePositiveAtActualParameter S T B D C axes guard a k X₀ oV site validSite
    sameX sameBase sameR x hx

theorem original_actual_current_donor_positive_on_common_window {p : ChartParameters}
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (B : Ix→FixedDonorChartReference) (D : E→Ix→ValidPackedDonor) (C : PhysicalDonorKernelCharts p)
    (U : Set E) (K : Ix→Set (CorrectionJet (HamiltonCoord→ℝ) C.order×TorusCover))
    (V : Ix→Set TorusCover) (oV : ∀ i,IsOpen (V i)) (site : ∀ i,V i⊆(B i).sites)
    (center : Ix→TorusCover) (radius : Ix→ℝ)
    (ballIn : ∀ i,closedBall (center i) (radius i)⊆V i)
    (X₀ : MovingInput→MovingInput)
    (sameP : ∀ a∈U,∀ i,(D a i).L.p=p)
    (axes : ∀ a∈U,∀ i,(D a i).L.d=originalMaterialSpacetimeDirections)
    (guard : ∀ a∈U,∀ i,MapsTo (D a i).L.physicalFourthJet (D a i).region
      (ringWholeProfileGuard p C.profile C.decoder C.mark))
    (sameX : ∀ a∈U,∀ i,EqOn (D a i).L.X (actualPackedImmersion S X₀ a) (D a i).region)
    (base : ∀ i,EqOn (B i).base (X₀ ∘ hNormalizedSite) (V i))
    (sameR : ∀ a∈U,∀ i,∀ y∈V i,hNormalizedSite y∈(D a i).region →
      (D a i).L.R (hNormalizedSite y)=(B i).normals y)
    (hit : ∀ a∈U,∀ i x,(D a i).activeSite x →
      x∈closedBall (center i) (radius i) ∧
      (actualCorrectionDirectionalJet coverAxis C.order (fun y j=>S.read a y (.inl (.inl j))) x,x)∈K i) :
    ∀ i,∀ z : E×F,z.1∈U→∀ x,(D z.1 i).activeSite x→
      let v := actualCorrectionDirectionalJet coverAxis C.order (fun y j=>S.read z.1 y (.inl (.inl j))) x
      (v,x)∈K i ∧ (B i).packedKernelAt C.rawJointRead (v,x)
        (actualCorrectionDirectionalJet coverAxis C.order ((D z.1 i).preparedDonorCoverForcing T z.2) x)=
        packedNativeDonorLocal id ((D z.1 i).W T z.2) ((D z.1 i).ξ T z.2) x := by
  intro i z hz x active
  have H := hit z.1 hz i x active
  let W := V i ∩ hNormalizedSite ⁻¹' (D z.1 i).region
  have hcont : Continuous hNormalizedSite :=
    spacetimeChart.symm.continuous.prodMk continuous_const
  have wOpen : IsOpen W := (oV i).inter ((D z.1 i).valid.1.preimage hcont)
  have xW : x∈W := ⟨ballIn i H.1,(D z.1 i).inside active⟩
  have wSite : MapsTo hNormalizedSite W (D z.1 i).region := fun _ h=>h.2
  have wR : EqOn ((D z.1 i).L.R ∘ hNormalizedSite) (B i).normals W :=
    fun y hy=>sameR z.1 hz i y hy.1 hy.2
  exact ⟨H.2,nativePositiveAtFixedParameter S T (B i) (D z.1 i) C
    (sameP z.1 hz i) (axes z.1 hz i) (guard z.1 hz i) z.1 z.2 X₀
    wOpen (inter_subset_left.trans (site i)) wSite (sameX z.1 hz i)
    ((base i).mono inter_subset_left) wR x xW⟩

#print axioms original_actual_current_donor_positive_on_common_window
end SAQG.Sections.Gravity.Hamilton09
