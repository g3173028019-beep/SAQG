import Gravity.MaterialCKSeedCompletion
import Gravity.MaterialCKRemainderDeck
import Gravity.MaterialNativeLabTangents

/-! The actual physical chart, measured mark, and decoded connection
neighborhood premises needed by the three CK seam theorems follow
from pointwise two-sided analytic admissibility and nonzero decoder
rank. Genuine nearby measured ranks follow from analytic row
dependence; no openness of a preexisting solution is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix Filter Set
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.MaterialGramProjection

private theorem continuous_actual_registered_deck : Continuous registeredDeck := by
  have h : registeredDeck=(fun q : MovingInput=>literalDeckRateCLM q+(((0,0,0,2*Real.pi),0):MovingInput)) := by
    funext q
    apply Prod.ext
    · change (ct q,cx q,cz q,cy q+2*Real.pi)=q.1+(0,0,0,2*Real.pi)
      simp [ct,cx,cz,cy,Prod.add_def]
    · change registeredDeckOffsets q.2=registeredDeckOffsets q.2+0
      exact (add_zero _).symm
  rw [h]
  exact literalDeckRateCLM.continuous.add continuous_const

private theorem continuous_mark_deck : Continuous markDeckPoint :=
  (continuous_actual_registered_deck.comp continuous_fst).prodMk
    (literalDeckRateCLM.continuous.comp continuous_snd)

private theorem near_registered_straight {P : MovingInput→Prop} {q v : MovingInput}
    (h : ∀ᶠ u in 𝓝 q, P u) : ∀ᶠ s in 𝓝 (0:ℝ), P (straight q v s) := by
  have hh := (quiet_native_straight_deriv q v).continuousAt
  have hq : straight q v 0=q := by simp [straight]
  rw [ContinuousAt,hq] at hh
  exact hh.eventually h

theorem original_actual_three_stages_local_deck_admissibility
    (c : ChartParameters) (j : LowerCKJet)
    (hF : AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c) j.point)
    (hFd : AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c) (registeredDeck j.point))
    (hM : AnalyticAt ℝ (movingActualMark c) (j.point,j.spatialRate 2))
    (hMd : AnalyticAt ℝ (movingActualMark c) (markDeckPoint (j.point,j.spatialRate 2)))
    (hD : (offsetDecodedMatrix c j.point).det≠0)
    (hDd : (offsetDecodedMatrix c (registeredDeck j.point)).det≠0) :
    DeckLowerAdmissibility c j ∧
      ∀ v : MovingInput, ActualConnectionDeckNeighborhood c (j.point,v) := by
  let P (q : MovingInput) :=
    AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c) q ∧
    AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c) (registeredDeck q)
  have hf : ∀ᶠ q in 𝓝 j.point, P q :=
    hF.eventually.and (continuous_actual_registered_deck.continuousAt.eventually hFd.eventually)
  have hcurve {q v : MovingInput} (hP : ∀ᶠ x in 𝓝 q, P x) :
      ∀ᶠ s in 𝓝 (0:ℝ),
        AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c) (straight q v s) ∧
        AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c)
          (straight (registeredDeck q) (registeredDeckRate v) s) := by
    filter_upwards [near_registered_straight (v:=v) hP] with s hs
    rw [←registered_deck_on_line]
    exact hs
  have hd : ∀ᶠ q in 𝓝 j.point, (offsetDecodedMatrix c q).det≠0 ∧
      (offsetDecodedMatrix c (registeredDeck q)).det≠0 :=
    (actual_decoded_matrix_unit_near c j.point hF hD).and
      (continuous_actual_registered_deck.continuousAt.eventually
        (actual_decoded_matrix_unit_near c _ hFd hDd))
  have hdU : ∀ᶠ u in 𝓝 j.point, DifferentiableAt ℝ (movingU c) u ∧
      DifferentiableAt ℝ (movingU c) (registeredDeck u) :=
    hf.mono fun _ h=>⟨h.1.compact.differentiableAt,h.2.compact.differentiableAt⟩
  have hcF : ContinuousAt (fun z : MovingInput×MovingInput=>z.1) (j.point,j.spatialRate 2) :=
    continuous_fst.continuousAt
  have hpairs : ∀ᶠ z : MovingInput×MovingInput in 𝓝 (j.point,j.spatialRate 2),
      DifferentiableAt ℝ (movingU c) z.1 ∧ DifferentiableAt ℝ (movingU c) (registeredDeck z.1) :=
    hcF.eventually hdU
  have hmarked : ActualMarkSmoothAroundDeck c (j.point,j.spatialRate 2) :=
    hM.eventually_analyticAt.and
      ((continuous_mark_deck.continuousAt.eventually hMd.eventually_analyticAt).and
        (eventually_eventually_nhds.mpr hpairs))
  refine ⟨⟨hF,hFd,fun i=>hcurve (v:=j.spatialRate i) hf,hmarked⟩,?_⟩
  intro v
  constructor
  have hcont : ContinuousAt (fun w : MovingInput×MovingInput=>w.1) (j.point,v) := continuous_fst.continuousAt
  have hField : ∀ᶠ w : MovingInput×MovingInput in 𝓝 (j.point,v),
      (∀ᶠ q in 𝓝 w.1, P q) ∧ ((offsetDecodedMatrix c w.1).det≠0 ∧
      (offsetDecodedMatrix c (registeredDeck w.1)).det≠0) :=
    hcont.eventually ((eventually_eventually_nhds.mpr hf).and hd)
  filter_upwards [hField] with w hw
  have h := hw.1.self_of_nhds
  exact ⟨h.1,h.2,hw.2.1,hw.2.2,hcurve (v:=w.2) hw.1⟩

theorem original_actual_three_registered_stage_ranks_persist_near
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    (c : ChartParameters) {j : X→LowerCKJet} {N : X→Tangent}
    (hj : AnalyticCKJetAt j x) (hN : AnalyticTangent N x)
    (hF : AnalyticFieldAt (movingLaboratory c) (movingU c) (movingInv c) (j x).point)
    (hM : AnalyticAt ℝ (movingActualMark c) ((j x).point,(j x).spatialRate 2))
    (hD : (analyticCKMatrix c (j x) (N x)).det≠0) :
    ∀ᶠ q in 𝓝 x, (analyticCKMatrix c (j q) (N q)).det≠0 ∧
      (originalZCompleted c (j q) (N q)).det≠0 ∧ (originalXCompleted c (j q) (N q)).det≠0 := by
  have hRows := original_CK_actual_common_rows_joint_analytic c hj hN hF hM
  have hn := hRows.det.continuousAt.eventually_ne hD
  exact hn.mono fun q hq=>⟨hq,original_spatial_stage_completions_nonsingular c (j q) (N q) hq⟩

#print axioms original_actual_three_stages_local_deck_admissibility
#print axioms original_actual_three_registered_stage_ranks_persist_near
end SAQG.Sections.Gravity.MaterialGramConnection
