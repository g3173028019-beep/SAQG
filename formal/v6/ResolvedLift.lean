import GuardPackage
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
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark PhysicalDonorKernelCharts.order
attribute [local irreducible] PhysicalDonorKernelCharts.jointDomain
  PhysicalDonorKernelCharts.rowLayout PhysicalDonorKernelCharts.rowKernel PhysicalDonorKernelCharts.rawJointRead
  FixedDonorChartReference.packedKernelAt
theorem actual_collar_to_physical_lift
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
    (N : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (center : ∀ i : N.charts,i.1.center∈normalizedRing)
    (p : ChartParameters) (C : PhysicalDonorKernelCharts p)
    (X₀ : MovingInput→MovingInput) (R₀ : MovingInput→CorrectionBackgroundProfile)
    (Ω K : Set MovingInput) (oΩ : IsOpen Ω) (kC : IsCompact K) (kIn : K⊆Ω)
    (U₀ : Set E) (o₀ : IsOpen U₀) (h₀ : (0:E)∈U₀)
    (sx₀ : ContDiffOn ℝ ∞ X₀ Ω) (sr : ContDiffOn ℝ ∞ R₀ Ω)
    (phys : ∀ q∈Ω,∀ j,skewTraceless ((R₀ q j).2))
    (deck : ∀ q∈Ω,X₀ (q+angularPhysicalTranslation)=registeredDeck (X₀ q))
    (refJet : MapsTo (currentPackedForwardSite p X₀ (S.read (0:E)) R₀).physicalFourthJet K
      (ringWholeProfileGuard p C.profile C.decoder C.mark))
    (seed : ∀ i : N.charts,MapsTo hNormalizedSite
      (closedBall i.1.center i.1.bump.rOut) (interior K))
    (χ : PhysicalTargetWeight)
    (χrep : ∀ x,χ.value x≠0→∃ k : Lattice,x-latticeVector k∈⋃ C∈N.charts,C.inner (physicalChartDomains O))
    (fixed : StandardFixedElevenTargetMultiplication T.graded T)
    (smaller : Set TorusCover) (one : ∀ q∈smaller,χ.value q=1)
    (inner : smaller⊆⋃ C∈N.charts,C.inner (physicalChartDomains O)) :
    let part : ∀ a,χ.value a≠0→∑ C∈N.charts,atlasWeight (physicalChartDomains O) N C a=1 :=
      fun a h=>original_direct_forward_periodic_partition_of_representative (physicalChartDomains O) N a (χrep a h)
    ∃ (V : Set E) (Fwd : E→F), IsOpen V ∧ (0:E)∈V ∧ V⊆U₀ ∧
      (∀ b∈V,∀ a∈smaller,T.read (Fwd b) a=encodeHamiltonPhysical (packedActualPhysicalPair p X₀ (S.read b) a)) ∧
      ∀ᶠ wanted in 𝓝 (Fwd (0:E)),∃ x∈V,∀ q∈smaller,
        packedActualPhysicalPair p X₀ (S.read x) q=decodePhysicalTargetField T wanted q := by
  intro part
  obtain ⟨P⟩ := original_actual_ambient_atlas_projection_data S A₀ line N center p C X₀ R₀ Ω K oΩ kC kIn U₀ o₀ h₀ sx₀ sr phys deck refJet seed
  obtain ⟨U,base,R,oU,hU,sub,inside,active,sR,pos⟩ :=
    actual_guard_package S T A₀ J₀ M₀ Z₀ MS₀ route N C X₀ R₀ Ω K U₀ χ P
  obtain ⟨V,Fwd,oV,hV,sV,read,sol⟩ := native_section09_finite_smooth_lift_from_same_valid_window
    S T A₀ J₀ M₀ Z₀ std Q₀ jet line comp pair chain finish compose superpose H classicalLinear (physicalChartDomains O) N χ χrep p X₀ U oU 0 hU Ω C.profile C.mark oΩ C.profileOpen C.markOpen sx₀ C.chart C.markSmooth
    (fun c h=>P.forwardRef ⟨c,h⟩) (fun c h=>center ⟨c,h⟩) (fun _ _=>R₀) (fun _=>interior K)
    (fun a ha c h=>P.valid a (sub ha) ⟨c,h⟩) (fun a ha c h=>P.sites a (sub ha) ⟨c,h⟩)
    (fun a ha c h q hq=>by
      have hh:=P.sites a (sub ha) ⟨c,h⟩ q hq
      exact ⟨P.deckGerm _ hh.1,P.deckGerm _ hh.2⟩) P.D
    (fun a ha=>P.sameP a (sub ha))
    (fun a ha=>P.sameD a (sub ha))
    (fun a ha=>P.dual a (sub ha))
    (fun a ha=>P.sameX a (sub ha))
    (fun a ha=>P.sameΨ a (sub ha))
    (fun a ha=>P.sameΦ a (sub ha))
    (fun a ha=>P.smallAxial a (sub ha))
    (fun a ha=>P.sameCenter a (sub ha))
    (fun a ha=>P.weight a (sub ha))
    (fun a ha=>P.padCenter a (sub ha))
    (fun a ha=>P.padRadius a (sub ha))
    (fun _ _=>R₀) (fun _=>interior K) (fun a ha=>P.valid a (sub ha))
    (fun a ha i b hb q hq _=>P.padSites a (sub ha) i b (sub hb) q hq)
    (fun a ha i b hb q hq=>by
      have hh:=P.padSites a (sub ha) i b (sub hb) q hq
      exact ⟨P.deckGerm _ hh.1,P.deckGerm _ hh.2⟩)
    C.order (fun i=>(P.B i).packedKernelDomain C) (fun i=>(P.B i).packedKernelDomain_open C)
    (fun i=>(P.B i).packedKernelAt R) (fun i=>(P.B i).original_symbolic_packed_kernel_smooth R C.jointDomain sR)
    base (fun i=>(inside i).1) P.outer P.small (fun i=>(inside i).2)
    active pos fixed smaller one inner
  refine ⟨V,Fwd,oV,hV,sV.trans (sub.trans P.sub),?_,sol⟩
  intro b hb q hq
  have per : Function.Periodic (S.read b) angularCoverTranslation := by
    have eq : angularCoverTranslation=torusLattice angularLattice := by
      funext i
      by_cases h : i=3 <;> simp [angularCoverTranslation,torusLattice,angularLattice,h]
    rw [eq]
    exact fun x=>S.periodic b x angularLattice
  have hbp:=sub (sV hb)
  exact original_actual_forward_readback_on_smaller_native_tube (physicalChartDomains O) N χ part p X₀ (S.read b)
    q (one q hq) (inner hq) (fun c h=>center ⟨c,h⟩) per (S.smooth b) (fun _=>R₀) (fun _=>interior K)
    (fun c h=>P.valid b hbp ⟨c,h⟩) (fun c h=>P.sites b hbp ⟨c,h⟩)
    (fun c h z hz=>by
      have hh:=P.sites b hbp ⟨c,h⟩ z hz
      exact ⟨P.deckGerm _ hh.1,P.deckGerm _ hh.2⟩) (T.read (Fwd b) q) (read b hb q)
#print axioms actual_collar_to_physical_lift
end SAQG.Sections.Gravity.Hamilton09
