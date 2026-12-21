import Gravity.Section09HamiltonActualAngularOverlap
import Gravity.Section09HamiltonDirectForwardPhysical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Operator Matrix
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
private def periodicTraceRate : MovingInput→L[ℝ]MovingInput :=
  (ContinuousLinearMap.id ℝ Spacetime).prodMap
    (LinearMap.toContinuousLinearMap {
      toFun := registeredDeckOffsets
      map_add' := by
        intro v w
        funext i
        fin_cases i <;> simp [registeredDeckOffsets,Pi.add_apply,add_comm]
      map_smul' := by
        intro c v
        funext i
        fin_cases i <;> simp [registeredDeckOffsets,Pi.smul_apply] })
private theorem periodic_trace_rate_square (q : MovingInput) :
    periodicTraceRate (periodicTraceRate q)=q := by
  apply Prod.ext
  · rfl
  · funext i
    change registeredDeckOffsets (registeredDeckOffsets q.2) i=q.2 i
    fin_cases i <;> simp [registeredDeckOffsets]
private theorem periodic_trace_rate_angle :
    periodicTraceRate angularPhysicalTranslation=angularPhysicalTranslation := by
  apply Prod.ext
  · rfl
  · funext i
    change registeredDeckOffsets (0:FieldOffsets) i=0
    fin_cases i <;> simp [registeredDeckOffsets]
private theorem periodic_trace_deck_affine (q : MovingInput) :
    registeredDeck q=periodicTraceRate q+angularPhysicalTranslation := by
  rcases q with ⟨⟨t,x,z,y⟩,v⟩
  simp [registeredDeck,periodicTraceRate,angularPhysicalTranslation,ct,cx,cz,cy,Prod.add_def]

theorem actual_overlap_compact_differentiable_on_deck
    (p : ChartParameters) (q : MovingInput) (h : DifferentiableAt ℝ (movingU p) q) :
    DifferentiableAt ℝ (movingU p) (registeredDeck q) := by
  let I := fun z=>periodicTraceRate z-angularPhysicalTranslation
  have right (z : MovingInput) : registeredDeck (I z)=z := by
    rw [periodic_trace_deck_affine]
    unfold I
    rw [map_sub,periodic_trace_rate_square,periodic_trace_rate_angle,sub_add_cancel]
  have left (z : MovingInput) : I (registeredDeck z)=z := by
    unfold I
    rw [periodic_trace_deck_affine,map_add,periodic_trace_rate_square,periodic_trace_rate_angle,add_sub_cancel_right]
  have F : movingU p = fun z=>movingU p (I z)*Ws := by
    funext z
    exact (congrArg (movingU p) (right z).symm).trans (literal_registered_field_right_return p (I z)).2
  let Rmul : M3→L[ℝ]M3 := (ContinuousLinearMap.mul ℝ M3).flip Ws
  have E : DifferentiableAt ℝ I (registeredDeck q) := periodicTraceRate.differentiableAt.sub_const _
  have H : DifferentiableAt ℝ (movingU p) (I (registeredDeck q)) := by rwa [left]
  rw [F]
  exact Rmul.differentiableAt.comp _ (H.comp _ E)

theorem actual_packed_overlap_axial_smooth (f : PackedForwardField) (sf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (hActualAxialMap (packedNativeAxialCover f)) := by
  have H : ContDiff ℝ ∞ (packedNativeAxialCover f) :=
    contDiff_id.add (packedForwardAxisRead.toContinuousLinearMap.contDiff.comp sf)
  exact (spacetimeChart.symm.contDiff.comp (H.comp packedNativeChart.contDiff)).prodMk contDiff_snd

theorem actual_packed_overlap_trace_guard_from_same_valid_sites
    (p : ChartParameters) (X₀ : MovingInput→MovingInput) (f : PackedForwardField)
    (R : MovingInput→CorrectionBackgroundProfile) (x : TorusCover) (O : Set MovingInput)
    (V : (currentPackedForwardSite p X₀ f R).Valid O) (sf : ContDiff ℝ ∞ f)
    (q : hNormalizedSite x∈O)
    (r : hActualAxialMap (packedNativeAxialCover f) (hNormalizedSite x)∈O)
    (fixed : ∀ᶠ q in 𝓝 (hNormalizedSite x), X₀ (q+angularPhysicalTranslation)=registeredDeck (X₀ q))
    (moved : ∀ᶠ q in 𝓝 (hActualAxialMap (packedNativeAxialCover f) (hNormalizedSite x)),
      X₀ (q+angularPhysicalTranslation)=registeredDeck (X₀ q)) :
    PackedActualAngularTraceAt p X₀ f x := by
  have D := (V.2 _ q).1
  have E := (V.2 _ r).1
  exact ⟨fixed,moved,(actual_packed_overlap_axial_smooth f sf).differentiable (by simp) _,
    D.sx.differentiableAt (by simp),E.sx.differentiableAt (by simp),D.chart.compact.differentiableAt,
    actual_overlap_compact_differentiable_on_deck p _ D.chart.compact.differentiableAt,
    E.chart.compact.differentiableAt⟩
#print axioms actual_overlap_compact_differentiable_on_deck
#print axioms actual_packed_overlap_axial_smooth
#print axioms actual_packed_overlap_trace_guard_from_same_valid_sites
end SAQG.Sections.Gravity.Hamilton09
