import Gravity.Section09HamiltonPackedDonorReferenceGuard
import Gravity.Section09HamiltonPreparedTupleWeightGerm

/-! The state-only compact input is the material projection of the
actual prepared tuple, leaves every request arbitrary, and enters
the same finite native coefficient guard on the physical chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500
open Set Metric
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder

variable {E F A J M P : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup J] [Module ℝ J] [UniformSpace J]
  [AddCommGroup M] [Module ℝ M] [UniformSpace M]
  [AddCommGroup P] [Module ℝ P] [UniformSpace P]

attribute [local irreducible] PhysicalDonorKernelCharts.order PhysicalDonorKernelCharts.jointDomain

theorem original_actual_prepared_reference_enters_native_coefficient_guard
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (P₀ : RealTorusCinf PreparedPackedRow P)
    (B : FixedDonorChartReference) (D : ValidPackedDonor) (C : PhysicalDonorKernelCharts D.L.p)
    (axes : D.L.d=originalMaterialSpacetimeDirections)
    (guard : MapsTo D.L.physicalFourthJet D.region
      (ringWholeProfileGuard D.L.p C.profile C.decoder C.mark))
    (ref : E) (X₀ : MovingInput→MovingInput) (weight : PhysicalTargetWeight)
    {U : Set TorusCover} (oU : IsOpen U) (Usite : U⊆B.sites)
    (validSite : MapsTo hNormalizedSite U D.region)
    (sameX : EqOn D.L.X (actualPackedImmersion S X₀ ref) D.region)
    (sameBase : EqOn B.base (X₀ ∘ hNormalizedSite) U)
    (sameR : EqOn (D.L.R ∘ hNormalizedSite) B.normals U) :
    ∀ k x,x∈U →
      let b := actualPeriodicPreparedDonorTuple S T A₀ J₀ M₀ P₀ weight (ref,k)
      (preparedTupleMaterialJetRoute C.order
        (actualCorrectionDirectionalJet coverAxis C.order (P₀.read b) x),x)∈B.packedKernelDomain C := by
  let w : TorusCover→HamiltonCoord→ℝ := fun x i=>S.read ref x (.inl (.inl i))
  have sm : ContDiffOn ℝ ∞ w U :=
    (packedForwardMaterialRead.toContinuousLinearMap.contDiff.comp (S.smooth ref)).contDiffOn
  have xEq : EqOn (D.L.X ∘ hNormalizedSite) (fun x=>B.base x+unpackMaterialTangent x (w x)) U := by
    intro x hx
    have site : packedNativeIndex (hNormalizedSite x)=x := spacetimeChart.apply_symm_apply x
    have eq : D.L.X (hNormalizedSite x)=actualPackedImmersion S X₀ ref (hNormalizedSite x) :=
      sameX (validSite hx)
    have base : B.base x=X₀ (hNormalizedSite x) := sameBase hx
    change D.L.X (hNormalizedSite x)=B.base x+unpackMaterialTangent x (w x)
    rw [eq,base]
    unfold actualPackedImmersion packedMaterialRead
    rw [site]
  have H := B.original_current_profile_enters_packed_coefficient_guard D C axes guard
    w oU Usite validSite sm xEq sameR T
  intro k x hx b
  have E := original_prepared_periodic_tuple_material_jet_exact
    S T A₀ J₀ M₀ P₀ (ref,k) weight C.order x
  change preparedTupleMaterialJetRoute C.order
    (actualCorrectionDirectionalJet coverAxis C.order (P₀.read b) x) =
    actualCorrectionDirectionalJet coverAxis C.order w x at E
  rw [E]
  exact H x hx

#print axioms original_actual_prepared_reference_enters_native_coefficient_guard
end SAQG.Sections.Gravity.Hamilton09
