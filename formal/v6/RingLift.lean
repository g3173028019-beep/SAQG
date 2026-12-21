import ResolvedLift
import Gravity.Section09HamiltonPhysicalOutputCutoff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set Filter Metric
open scoped Topology BigOperators ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.Smooth9.RingMask

variable {ι E F A J M Z Q : Type*} {O : ι→Set Spacetime}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup J] [Module ℝ J] [UniformSpace J]
  [AddCommGroup M] [Module ℝ M] [UniformSpace M]
  [AddCommGroup Z] [Module ℝ Z] [UniformSpace Z]
  [AddCommGroup Q] [Module ℝ Q] [UniformSpace Q]

open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
variable {MS : Type*} [AddCommGroup MS] [Module ℝ MS] [UniformSpace MS]
set_option maxHeartbeats 390000
set_option maxRecDepth 4000
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site

def physicalCharts (p : ChartParameters) : PhysicalDonorKernelCharts p :=
  ⟨exactAnalyticReferenceTarget p,exactAnalyticReferenceTarget p,exactAnalyticReferenceMark p,
    exact_analytic_reference_target_open p,exact_analytic_reference_target_open p,exact_analytic_reference_mark_open p,
    exact_analytic_reference_target_smooth p,fun _ h=>h,exact_analytic_reference_mark_smooth p⟩

theorem zeroImmersion (S : RealTorusCinf PackedSectionSlot E) (X₀ : MovingInput→MovingInput) :
    packedNativeImmersion X₀ (S.read (0:E))=X₀ := by
  funext q
  rw [map_zero]
  change X₀ q + unpackMaterialLinear (packedNativeChart q) (packedForwardMaterialRead 0) = _
  rw [map_zero,map_zero,add_zero]

def TubeLift (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput) : Prop :=
  ∀ U₀ : Set E, IsOpen U₀→(0:E)∈U₀→
  ∃ ρ>0, ∃ b:F,
    (∀ q∈ball (0:Lateral) ρ ×ˢ initialAngularPeriod,
      T.read b (normalizedPhysicalSite q)=encodeHamiltonPhysical
        (packedActualPhysicalPair p X₀ (S.read 0) (normalizedPhysicalSite q))) ∧
    ∀ᶠ wanted in 𝓝 b,∃ x∈U₀,∀ q∈ball (0:Lateral) ρ ×ˢ initialAngularPeriod,
      packedActualPhysicalPair p X₀ (S.read x) (normalizedPhysicalSite q)=
        decodePhysicalTargetField T wanted (normalizedPhysicalSite q)

theorem lift_of_guarded_ring
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (Z₀ : RealTorusCinf PreparedPackedRow Z)
    (std : OrdinaryPeriodicRightRules S T A₀ J₀ M₀ Z₀)
    (Q₀ : RealTorusCinf (JetSlot PackedSectionSlot) Q)
    (jet : StandardPeriodicFirstJet S Q₀) (line : StandardLinearTorusRoute S A₀)
    (comp : StandardDeckComposition Q₀ A₀)
    (pair : StandardTamePair S.grade Q₀.grade A₀.grade)
    (chain : StandardTameChain S.grade (productGrade Q₀.grade A₀.grade) Q₀.grade)
    (finish : StandardTamePair S.grade Q₀.grade Q₀.grade)
    (compose : StandardTameChain S.grade (productGrade Q₀.grade Q₀.grade) T.grade)
    (superpose : StandardPeriodicBasePairSuperposition Q₀ T)
    (H : HamiltonIII113 S.graded T.graded)
    (classicalLinear : StandardBastianiLinearDifferential S.graded T.graded)
    (MS₀ : RealTorusCinf HamiltonCoord MS) (route : StandardLinearTorusRoute S MS₀)

    (fixed : StandardFixedElevenTargetMultiplication T.graded T)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (R₀ : MovingInput→CorrectionBackgroundProfile)
    (Ω K : Set MovingInput) (oΩ : IsOpen Ω) (kC : IsCompact K) (kIn : K⊆Ω)
    (sx₀ : ContDiffOn ℝ ∞ X₀ Ω) (sr : ContDiffOn ℝ ∞ R₀ Ω)
    (phys : ∀ q∈Ω,∀ j,skewTraceless ((R₀ q j).2))
    (deck : ∀ q∈Ω,X₀ (q+angularPhysicalTranslation)=registeredDeck (X₀ q))
    (refJet : MapsTo (Site.mk p X₀ R₀ originalMaterialSpacetimeDirections).physicalFourthJet K
      (ringWholeProfileGuard p (exactAnalyticReferenceTarget p) (exactAnalyticReferenceTarget p) (exactAnalyticReferenceMark p)))
    (inc : ∀ y ∈ initialAngularPeriod, (registeredPhysicalSite (0,y),(0:FieldOffsets)) ∈ interior K) :
    TubeLift S T p X₀ := by
  intro U₀ o₀ h₀
  let A : Unit→Set Spacetime := fun _=>{q | (q,(0:FieldOffsets))∈interior K}
  have ao : ∀ i,IsOpen (A i) := fun _=>isOpen_interior.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨N,hN,_⟩:=original_centered_physical_ring_partition A ao (fun y hy=>⟨(),inc y hy⟩)
  obtain ⟨χ,ρ,hρ,rep,_,onTube⟩:=original_fixed_output_window_from_actual_full_ring (physicalChartDomains A) N
  let W := normalizedPhysicalSite '' (ball (0:Lateral) ρ ×ˢ initialAngularPeriod)
  have one : ∀ q∈W,χ.value q=1 := by
    rintro _ ⟨q,hq,rfl⟩
    exact (onTube q hq).2
  have inner : W⊆⋃ c∈N.charts,c.inner (physicalChartDomains A) := by
    rintro _ ⟨q,hq,rfl⟩
    exact (onTube q hq).1
  have eq : currentPackedForwardSite p X₀ (S.read (0:E)) R₀=
      Site.mk p X₀ R₀ originalMaterialSpacetimeDirections := by
    unfold currentPackedForwardSite
    rw [zeroImmersion]
  rw [←eq] at refJet
  obtain ⟨V,Fwd,_,hv,sub,read,sol⟩:=actual_collar_to_physical_lift
    S T A₀ J₀ M₀ Z₀ std Q₀ jet line comp pair chain finish compose superpose H classicalLinear MS₀ route
    N (fun i=>hN i.1 i.2) p (physicalCharts p) X₀ R₀ Ω K oΩ kC kIn U₀ o₀ h₀ sx₀ sr phys deck refJet
    (fun i _ h=>i.1.closed_in_native h) χ (fun x hx=>rep x (subset_closure hx)) fixed W one inner
  refine ⟨ρ,hρ,Fwd 0,fun q hq=>read 0 hv _ ⟨q,hq,rfl⟩,?_⟩
  filter_upwards [sol] with wanted hw
  obtain ⟨x,hx,h⟩:=hw
  exact ⟨x,sub hx,fun q hq=>h _ ⟨q,hq,rfl⟩⟩
#print axioms lift_of_guarded_ring
end SAQG.Sections.Gravity.Hamilton09
