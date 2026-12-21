import NativeJetLift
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

theorem actual_guard_package {p : ChartParameters} 
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (Z₀ : RealTorusCinf PreparedPackedRow Z)
    (MS₀ : RealTorusCinf HamiltonCoord MS) (route : StandardLinearTorusRoute S MS₀)
    (N : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (C : PhysicalDonorKernelCharts p)
    (X₀ : MovingInput→MovingInput) (R₀ : MovingInput→CorrectionBackgroundProfile)
    (Ω K : Set MovingInput) (U₀ : Set E) (χ : PhysicalTargetWeight)
    (P : ActualAmbientAtlasProjectionData S A₀ N p C X₀ R₀ Ω K U₀) :
    ∃ (U : Set E) (base : N.charts→Set (CorrectionJet (HamiltonCoord→ℝ) C.order×TorusCover))
      (R : CorrectionJet OriginalCorrectionOutputState C.order→NativePreparedJet C.order→L[ℝ](RawNativeDonorRow→ℝ)),
      IsOpen U ∧ (0:E)∈U ∧ U⊆P.U ∧
      (∀ i,IsCompact (base i) ∧ base i⊆(P.B i).packedKernelDomain C ∩ Prod.snd ⁻¹' ball i.1.center (P.outer i)) ∧
      (∀ a∈U,∀ (i : N.charts) x,(P.D a i).activeSite x→x∈closedBall i.1.center (P.outer i)) ∧
      ContDiffOn ℝ ∞ R C.jointDomain ∧
      ∀ i,∀ z : E×F,z.1∈U→∀ x,(P.D z.1 i).activeSite x→
        let v := actualCorrectionDirectionalJet coverAxis C.order (fun y j=>S.read z.1 y (.inl (.inl j))) x
        (v,x)∈base i ∧ (P.B i).packedKernelAt R (v,x)
          (actualCorrectionDirectionalJet coverAxis C.order ((P.D z.1 i).preparedDonorCoverForcing T z.2) x)=
          packedNativeDonorLocal id ((P.D z.1 i).W T z.2) ((P.D z.1 i).ξ T z.2) x := by
  obtain ⟨U,base,oU,hU,sub,inside,hit⟩ := original_common_actual_donor_guard_window S T A₀ J₀ M₀ Z₀ MS₀ route P.B P.D C (0:E) X₀ (fun _=>χ) P.U P.openU P.zeroU P.nativeV P.vOpen P.basisIn (fun i:N.charts=>i.1.center) P.core P.outer P.margin P.coreIn P.sameCenter P.donorWidth (P.sameP 0 P.zeroU) (P.sameD 0 P.zeroU) (P.guard 0 P.zeroU) P.seedSites (fun i _ _=>congrFun (P.sameX 0 P.zeroU i) _) P.base (fun i y hy=> P.normals 0 P.zeroU i y hy (P.seedSites i hy))
  have pos := original_actual_current_donor_positive_on_common_window S T P.B P.D C U base P.nativeV P.vOpen P.basisIn (fun i:N.charts=>i.1.center) P.core P.coreIn X₀ (fun a ha=>P.sameP a (sub ha)) (fun a ha=>P.sameD a (sub ha)) (fun a ha=>P.guard a (sub ha)) (fun a ha i y _=>congrFun (P.sameX a (sub ha) i) y) P.base (fun a ha=>P.normals a (sub ha)) hit

  exact ⟨U,base,C.rawJointRead,oU,hU,sub,inside,
    fun a ha i q hq=>closedBall_subset_closedBall (P.margin i).le (hit a ha i q hq).1,
    C.rawJointRead_smooth,pos⟩
#print axioms actual_guard_package
end SAQG.Sections.Gravity.Hamilton09
