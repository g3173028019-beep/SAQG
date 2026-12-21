import Gravity.Section09HamiltonActualDonorTameJoin
import Gravity.Section09HamiltonPreparedTupleWeightGerm

/-! The actual weighted tuple and the actual state-only smooth kernel
produce the joint tame correction, with no supplied finite feature.
The model inputs are exact chart-domain/response and germ readbacks.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Metric
open scoped ContDiff Topology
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

attribute [local irreducible] actualPeriodicPreparedDonorTuple ValidPackedDonor.fixedRaw
  packedNativeDonorLocal commonPackedAxialAdvance commonPackedAxialInverse
  ValidPackedDonor.originalPeriodicDonorWeight ValidPackedDonor.preparedDonorCoverForcing
set_option backward.isDefEq.respectTransparency true

theorem original_concrete_periodic_right_family_of_native_checks
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (Z₀ : RealTorusCinf PreparedPackedRow Z)
    (w : PhysicalTargetWeight) (U : Set E) (oU : IsOpen U)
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
        packedNativeDonorLocal id ((D z.1).W T z.2) ((D z.1).ξ T z.2) x)
    (prepTame : SmoothTameOn (productGrade S.grade T.grade) Z₀.grade (U×ˢuniv)
      (actualPeriodicPreparedDonorTuple S T A₀ J₀ M₀ Z₀ w))
    (finiteTame : StandardRightFiniteJetTame Z₀ S)
    (axisRoute : StandardLinearTorusPairRoute S T A₀)
    (deckCompose : StandardDeckComposition S A₀)
    (outRoute : StandardLinearTorusPairRoute S S S)
    (fixedChain : StandardTameChain (productGrade S.grade T.grade) Z₀.grade S.grade)
    (movePair : StandardTamePair (productGrade S.grade T.grade) S.grade A₀.grade)
    (moveChain : StandardTameChain (productGrade S.grade T.grade) (productGrade S.grade A₀.grade) S.grade)
    (outPair : StandardTamePair (productGrade S.grade T.grade) S.grade S.grade)
    (outChain : StandardTameChain (productGrade S.grade T.grade) (productGrade S.grade S.grade) S.grade) :
    SmoothTameOn (productGrade S.grade T.grade) S.grade (U×ˢuniv)
      (fun z : E×F=>(D z.1).correction S T z.2) := by
  let prep := actualPeriodicPreparedDonorTuple S T A₀ J₀ M₀ Z₀ w
  have extract := original_periodic_fixed_donor_kernel_readback Z₀ S T univ isOpen_univ U D prep
    n (preparedTupleMaterialJetRoute n).toContinuousLinearMap
    (preparedTupleForcingJetRoute n).toContinuousLinearMap
    G dom base oDom baseC center radius small inside smoothG
  have f (z : E×F) (hz : z.1∈U) (x : TorusCover) (hx : x∈closedBall center radius) :
      preparedTupleForcingJetRoute n
        (actualCorrectionDirectionalJet coverAxis n (Z₀.read (prep z)) x)=
      actualCorrectionDirectionalJet coverAxis n ((D z.1).preparedDonorCoverForcing T z.2) x := by
    have site : x∈closedBall (D z.1).center radius := by rwa [cent z.1 hz]
    have t := original_prepared_periodic_tuple_force_jet_on_donor_chart
      S T A₀ J₀ M₀ Z₀ z (D z.1) (hΦ z.1 hz) (hd z.1 hz) (he z.1 hz) n radius small x site
    simpa only [weight z.1 hz] using t
  obtain ⟨law,⟨feature⟩,fixRead⟩ := extract (by
      intro z hz x hx
      let j := actualCorrectionDirectionalJet coverAxis n (Z₀.read (prep z)) x
      change (preparedTupleMaterialJetRoute n j,x)∈base ∧
        G (preparedTupleMaterialJetRoute n j,x)
          (preparedTupleForcingJetRoute n j)=
            packedNativeDonorLocal id ((D z.1).W T z.2) ((D z.1).ξ T z.2) x
      have sm : preparedTupleMaterialJetRoute n j =
        actualCorrectionDirectionalJet coverAxis n (fun y i=>S.read z.1 y (.inl (.inl i))) x :=
        original_prepared_periodic_tuple_material_jet_exact S T A₀ J₀ M₀ Z₀ z w n x
      have ff : preparedTupleForcingJetRoute n j =
        actualCorrectionDirectionalJet coverAxis n ((D z.1).preparedDonorCoverForcing T z.2) x :=
        f z hz.1 x (activeWithin z.1 hz.1 x hx)
      rw [sm,ff]
      exact positive z hz.1 x hx)
    (fun z hz x hx=>f z hz.1 x hx)
  exact original_tame_packed_donor_of_verified_periodic_feature S T Z₀ A₀ U oU D prep
    prepTame n law feature fixRead ψ finiteTame axisRoute deckCompose outRoute
    fixedChain movePair moveChain outPair outChain

#print axioms original_concrete_periodic_right_family_of_native_checks
end SAQG.Sections.Gravity.Hamilton09
