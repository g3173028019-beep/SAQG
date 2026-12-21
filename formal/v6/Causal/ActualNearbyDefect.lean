import Causal.ActualSubdivisionExcess
import Causal.ActualNearbyCutWindows
import Causal.ActualAllHeightInterior

/-! The strict subdivision defect persists on an open set of genuine
registered triples. This is a continuity argument for the actual length
Hessians, not an extrapolation of three scalar interval values. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

def measuredPairPoleRow (s : ActualChronologicalSpan) (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (p : ℝ×ℝ) (k : Fin 3) : ℝ :=
  fderiv ℝ (actualPoleMap c a) (heightRegistration p.1 p.2) (chronControl s k)

def measuredPairSchur (s : ActualChronologicalSpan) (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (p : ℝ×ℝ) : ℝ :=
  -(measuredPairPoleRow s c a p 1*measuredPairPoleRow s c a p 2)/measuredPairPoleRow s c a p 0

def measuredPairInterval (s : ActualChronologicalSpan) (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (p : ℝ×ℝ) : ℝ := -(1:ℝ)/(p.1*p.2*measuredPairSchur s c a p)

def measuredPairCenter (s : ActualChronologicalSpan) : ℝ×ℝ := (chronOld s,chronNew s)

theorem measured_pair_center_rows (s : ActualChronologicalSpan) (c : ℝ) (a : RegisteredOpenHinge→ℝ) (k : Fin 3) :
    measuredPairPoleRow s c a (measuredPairCenter s) k=actualChronologicalPoleRow s c k := by
  unfold measuredPairPoleRow measuredPairCenter
  rw [actual_height_registration_reads_concrete]
  exact exact_actual_chronological_pole_rows s c a k

private theorem first_chron_rows (c : ℝ) (k : Fin 3) :
    actualChronologicalPoleRow .first c k=actualPoleRowAtRef c k := by
  norm_num [actualChronologicalPoleRow,actualPoleRowAtRef,chronologicalPoleCoefficient,
    chronVolumeSqRat,chronOld,chronNew,referenceCellVolumeSquare]

theorem measured_pair_center_schur (s : ActualChronologicalSpan) (c : ℝ) (hc : 0<c) (a : RegisteredOpenHinge→ℝ) :
    measuredPairSchur s c a (measuredPairCenter s)=(actualChronologicalSource s c hc).mixed := by
  unfold measuredPairSchur
  simp only [measured_pair_center_rows]
  cases s with
  | first =>
    obtain ⟨ψ,Z,C,S,_⟩ := actual_stationary_pole_section c a hc
    simp only [first_chron_rows,actualChronologicalSource]
    exact (actual_stationary_reduced_uv_mixed c a hc ψ Z C S).symm.trans
      (exact_actual_reduced_source_mixed c a hc ψ Z C S)
  | second =>
    obtain ⟨ψ,Z,C,S,_⟩ := second_stationary_pole_section c a hc
    exact (second_stationary_reduced_uv_mixed c a hc ψ Z C S).symm.trans
      (exact_actual_second_source_mixed c a hc ψ Z C S)
  | direct =>
    obtain ⟨ψ,Z,C,S,_⟩ := direct_stationary_pole_section c a hc
    exact (direct_stationary_reduced_uv_mixed c a hc ψ Z C S).symm.trans
      (exact_actual_direct_source_mixed c a hc ψ Z C S)

theorem measured_pair_center_interval (s : ActualChronologicalSpan) (c : ℝ) (hc : 0<c) (a : RegisteredOpenHinge→ℝ) :
    measuredPairInterval s c a (measuredPairCenter s)=(actualChronologicalSource s c hc).tau := by
  unfold measuredPairInterval
  rw [measured_pair_center_schur s c hc a]
  cases s <;> norm_num [measuredPairCenter,chronOld,chronNew,actualChronologicalSource,StepGeometry.tau,
    sourceReferenceStep,secondSourceStep,directSourceStep]

private theorem measured_row_continuous_at_base (s : ActualChronologicalSpan) (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (k : Fin 3) : ContinuousAt (fun p : ℝ×ℝ => measuredPairPoleRow s c a p k) (measuredPairCenter s) := by
  let G (p : ℝ×ℝ) := heightRegistration p.1 p.2
  let F (d : NorthLengthVariation) := fderiv ℝ (actualPoleMap c a) d (chronControl s k)
  have HD : G (measuredPairCenter s)=chronReference s := actual_height_registration_reads_concrete s
  have C : ContDiffAt ℝ 2 (actualRegisteredTotal c a) (chronReference s) :=
    actual_registered_total_smooth 2 _ (actual_chronological_closed_branch s) (actual_chronological_exterior_branch s) c a
  have P : ContDiffAt ℝ 1 (actualPoleMap c a) (chronReference s) :=
    (C.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have D : ContinuousAt F (G (measuredPairCenter s)) := by
    rw [HD]
    exact ((P.fderiv_right (m:=0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
  have GG : Continuous G := actual_height_registration_continuous
  show ContinuousAt (F ∘ G) (measuredPairCenter s)
  exact D.comp GG.continuousAt

theorem measured_pair_center_interval_continuous (s : ActualChronologicalSpan) (c : ℝ) (hc : 0<c)
    (a : RegisteredOpenHinge→ℝ) : ContinuousAt (measuredPairInterval s c a) (measuredPairCenter s) := by
  have R : measuredPairPoleRow s c a (measuredPairCenter s) 0≠0 := by
    rw [measured_pair_center_rows]
    cases s
    · rw [first_chron_rows]; exact actual_pole_row_nondegenerate c hc
    · exact second_pole_row_nondegenerate c hc
    · exact direct_pole_row_nondegenerate c hc
  have S : ContinuousAt (measuredPairSchur s c a) (measuredPairCenter s) :=
    ((measured_row_continuous_at_base s c a 1).mul (measured_row_continuous_at_base s c a 2)).neg.div
      (measured_row_continuous_at_base s c a 0) R
  have N : (measuredPairCenter s).1*(measuredPairCenter s).2*
      measuredPairSchur s c a (measuredPairCenter s)≠0 := by
    rw [measured_pair_center_schur s c hc a]
    have P : (measuredPairCenter s).1*(measuredPairCenter s).2≠0 := by cases s <;> norm_num [measuredPairCenter,chronOld,chronNew]
    exact mul_ne_zero P (actualChronologicalSource s c hc).mixed_neg.ne
  exact continuousAt_const.div ((continuous_fst.continuousAt.mul continuous_snd.continuousAt).mul S) N

def measuredTriplePair (s : ActualChronologicalSpan) (p : HeightTriple) : ℝ×ℝ :=
  match s with
  | .first => (p.1,p.2.1)
  | .second => (p.2.1,p.2.2)
  | .direct => (p.1,p.2.2)

private theorem measuredTriplePair_continuous (s : ActualChronologicalSpan) : Continuous (measuredTriplePair s) := by
  have X : Continuous (fun q : HeightTriple => q.1) := continuous_fst
  have Y : Continuous (fun q : HeightTriple => q.2.1) := (continuous_snd : Continuous (@Prod.snd ℝ (ℝ×ℝ))).fst
  have Z : Continuous (fun q : HeightTriple => q.2.2) := (continuous_snd : Continuous (@Prod.snd ℝ (ℝ×ℝ))).snd
  cases s
  · exact X.prodMk Y
  · exact Y.prodMk Z
  · exact X.prodMk Z

private theorem measuredTriplePair_center (s : ActualChronologicalSpan) :
    measuredTriplePair s ((1,2,3):HeightTriple)=measuredPairCenter s := by
  cases s <;> norm_num [measuredTriplePair,measuredPairCenter,chronOld,chronNew]

def measuredTripleExcess (c : ℝ) (a b w : RegisteredOpenHinge→ℝ) (p : HeightTriple) : ℝ :=
  measuredPairInterval .first c a (measuredTriplePair .first p)+
    measuredPairInterval .second c b (measuredTriplePair .second p)-
    measuredPairInterval .direct c w (measuredTriplePair .direct p)

theorem actual_nearby_measured_defect_positive (c : ℝ) (hc : 0<c) (a b w : RegisteredOpenHinge→ℝ) :
    ∃ r : ℝ, 0<r ∧ ∀ p∈Metric.ball ((1,2,3):HeightTriple) r,
      p∈nearbyActualCutTriple ∧ 0<measuredTripleExcess c a b w p ∧
      0<measuredPairInterval .first c a (measuredTriplePair .first p) ∧
      0<measuredPairInterval .second c b (measuredTriplePair .second p) ∧
      0<measuredPairInterval .direct c w (measuredTriplePair .direct p) := by
  let p : HeightTriple := (1,2,3)
  have F (s : ActualChronologicalSpan) (a : RegisteredOpenHinge→ℝ) :
      ContinuousAt (fun q : HeightTriple => measuredPairInterval s c a (measuredTriplePair s q)) p := by
    have T : ContinuousAt (measuredPairInterval s c a) (measuredTriplePair s p) := by
      rw [measuredTriplePair_center]
      exact measured_pair_center_interval_continuous s c hc a
    exact T.comp (measuredTriplePair_continuous s).continuousAt
  have H : ContinuousAt (measuredTripleExcess c a b w) p :=
    ((F .first a).add (F .second b)).sub (F .direct w)
  have P : 0<measuredTripleExcess c a b w p := by
    unfold measuredTripleExcess
    simp only [p,measuredTriplePair_center,measured_pair_center_interval _ c hc,actualChronologicalSource]
    linarith [actual_chronological_subdivision_defect c hc]
  have P' (s : ActualChronologicalSpan) (a : RegisteredOpenHinge→ℝ) :
      0<measuredPairInterval s c a (measuredTriplePair s p) := by
    rw [show measuredTriplePair s p=measuredPairCenter s from measuredTriplePair_center s,
      measured_pair_center_interval s c hc a]
    exact (actualChronologicalSource s c hc).tau_pos
  let near : Set HeightTriple := {q | q∈nearbyActualCutTriple ∧ 0<measuredTripleExcess c a b w q ∧
      0<measuredPairInterval .first c a (measuredTriplePair .first q) ∧
      0<measuredPairInterval .second c b (measuredTriplePair .second q) ∧
      0<measuredPairInterval .direct c w (measuredTriplePair .direct q)}
  have U : ∀ᶠ q in 𝓝 p, q∈nearbyActualCutTriple :=
    nearby_actual_cut_triple_isOpen.mem_nhds actual_center_triple_is_strict
  have N : near∈𝓝 p :=
    U.and
      ((H.eventually (eventually_gt_nhds P)).and
        (((F .first a).eventually (eventually_gt_nhds (P' .first a))).and
          (((F .second b).eventually (eventually_gt_nhds (P' .second b))).and
            ((F .direct w).eventually (eventually_gt_nhds (P' .direct w))))))
  obtain ⟨r,hr,K⟩ := Metric.mem_nhds_iff.1 N
  exact ⟨r,hr,K⟩

#print axioms measured_pair_center_interval
#print axioms measured_pair_center_interval_continuous
#print axioms actual_nearby_measured_defect_positive
end
end SAQG.Causal.FacetTransport
