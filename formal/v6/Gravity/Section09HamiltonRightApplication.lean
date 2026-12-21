import Gravity.Section09HamiltonPreparedTupleTame
import Gravity.Section09HamiltonConcreteRightFamily

/-! Apply the cited ordinary tame operations to the exact native
packed donor. The true prepared-tuple tame premise is constructed
here, rather than passed through as an assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Metric
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.Smooth9.RingMask

variable {E F A J M Z : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup J] [Module ℝ J] [UniformSpace J]
  [AddCommGroup M] [Module ℝ M] [UniformSpace M]
  [AddCommGroup Z] [Module ℝ Z] [UniformSpace Z]

/-- Only ordinary finite-section-space rules. No input involves a
physical state, a donor, a chart, or a reference. -/
structure OrdinaryPeriodicRightRules
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (Z₀ : RealTorusCinf PreparedPackedRow Z) : Prop where
  state : StandardLinearTorusPairRoute S T S
  req : StandardLinearTorusPairRoute S T T
  axis : StandardLinearTorusRoute S A₀
  inv : StandardDeckInversion A₀
  chainAxis : StandardTameChain (productGrade S.grade T.grade) S.grade A₀.grade
  chainInv : StandardTameChain (productGrade S.grade T.grade) A₀.grade A₀.grade
  pairRequest : StandardTamePair (productGrade S.grade T.grade) T.grade A₀.grade
  weight : StandardFixedElevenTargetMultiplication S.graded T
  projInv : StandardLinearTorusPairRoute T A₀ A₀
  jet : StandardPeriodicFirstJet A₀ J₀
  composeRequest : StandardDeckComposition T A₀
  before : StandardTameChain (productGrade T.grade A₀.grade) A₀.grade J₀.grade
  pairPrepared : StandardTamePair (productGrade T.grade A₀.grade) J₀.grade T.grade
  after : StandardTameChain (productGrade T.grade A₀.grade) (productGrade J₀.grade T.grade) M₀.grade
  contract : StandardGlobalFiniteSuperposition J₀ T M₀
  matMark : StandardLinearTorusPairRoute S T Z₀
  metricRoute : StandardLinearTorusRoute M₀ Z₀
  chainMetric : StandardTameChain (productGrade S.grade T.grade) (productGrade T.grade A₀.grade) M₀.grade
  chainPack : StandardTameChain (productGrade S.grade T.grade) M₀.grade Z₀.grade
  chainWeight : StandardTameChain (productGrade S.grade T.grade) (productGrade S.grade T.grade) Z₀.grade
  finite : StandardRightFiniteJetTame Z₀ S
  axisRoute : StandardLinearTorusPairRoute S T A₀
  composeMove : StandardDeckComposition S A₀
  routeOut : StandardLinearTorusPairRoute S S S
  fixedChain : StandardTameChain (productGrade S.grade T.grade) Z₀.grade S.grade
  movePair : StandardTamePair (productGrade S.grade T.grade) S.grade A₀.grade
  moveChain : StandardTameChain (productGrade S.grade T.grade) (productGrade S.grade A₀.grade) S.grade
  outPair : StandardTamePair (productGrade S.grade T.grade) S.grade S.grade
  outChain : StandardTameChain (productGrade S.grade T.grade) (productGrade S.grade S.grade) S.grade

theorem original_actual_joint_tame_right_correction_from_native_window
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (Z₀ : RealTorusCinf PreparedPackedRow Z)
    (std : OrdinaryPeriodicRightRules S T A₀ J₀ M₀ Z₀)
    (w : PhysicalTargetWeight) (U : Set E) (oU : IsOpen U)
    (smallAxial : ∀ a∈U,commonPackedAxialState S A₀ a∈packedAxialSmallSet A₀)
    (D : E→ValidPackedDonor) (n : ℕ)
    (dom : Set (CorrectionJet (HamiltonCoord→ℝ) n×TorusCover)) (oDom : IsOpen dom)
    (G : (CorrectionJet (HamiltonCoord→ℝ) n×TorusCover)→
      CorrectionJet (PreparedForcingRow→ℝ) n→L[ℝ](PackedSectionSlot→ℝ))
    (smoothG : ContDiffOn ℝ ∞ G dom)
    (base : Set (CorrectionJet (HamiltonCoord→ℝ) n×TorusCover)) (baseC : IsCompact base)
    (center : TorusCover) (radius : ℝ) (small : radius<1/2)
    (inside : base⊆dom ∩ Prod.snd ⁻¹' ball center radius)
    (ψ : ∀ a∈U,(D a).Ψ=commonPackedAxialAdvance S A₀ a)
    (hΦ : ∀ a∈U,(D a).Φ=commonPackedAxialInverse S A₀ a)
    (hd : ∀ a∈U,(D a).L.d=originalMaterialSpacetimeDirections)
    (he : ∀ a∈U,(D a).dual=originalMaterialSpacetimeDual)
    (cent : ∀ a∈U,(D a).center=center)
    (weight : ∀ a∈U,(D a).originalPeriodicDonorWeight=w)
    (activeWithin : ∀ a∈U,∀ x,(D a).activeSite x→x∈closedBall center radius)
    (positive : ∀ z : E×F,z.1∈U→∀ x,(D z.1).activeSite x→
      let v := actualCorrectionDirectionalJet coverAxis n
        (fun y i=>S.read z.1 y (.inl (.inl i))) x
      (v,x)∈base ∧ G (v,x)
        (actualCorrectionDirectionalJet coverAxis n ((D z.1).preparedDonorCoverForcing T z.2) x)=
        packedNativeDonorLocal id ((D z.1).W T z.2) ((D z.1).ξ T z.2) x) :
    SmoothTameOn (productGrade S.grade T.grade) S.grade (U×ˢuniv)
      (fun z : E×F=>(D z.1).correction S T z.2) := by
  have inT := original_prepared_periodic_inverse_inputs_tame S T A₀ U oU smallAxial
    std.state std.req std.axis std.inv std.chainAxis std.chainInv std.pairRequest
  have prepT := original_actual_periodic_prepared_donor_tuple_jointly_tame S T A₀ J₀ M₀ Z₀ w U oU
    inT std.weight std.projInv std.jet std.composeRequest std.before std.pairPrepared std.after
    std.contract std.matMark std.metricRoute std.chainMetric std.chainPack std.chainWeight
  exact original_concrete_periodic_right_family_of_native_checks S T A₀ J₀ M₀ Z₀ w U oU D n
    dom oDom G smoothG base baseC center radius small inside ψ hΦ hd he cent weight activeWithin
    positive prepT std.finite std.axisRoute std.composeMove std.routeOut std.fixedChain std.movePair
    std.moveChain std.outPair std.outChain

#print axioms original_actual_joint_tame_right_correction_from_native_window
end SAQG.Sections.Gravity.Hamilton09
