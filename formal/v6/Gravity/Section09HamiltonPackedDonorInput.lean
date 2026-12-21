import Gravity.Section09HamiltonPackedDonor
import Gravity.Section09HamiltonNativeLinearity

/-! Literal fixed-window metric and mark preparation on the actual
eleven measured output slots. The closed support is attached to
the partition factor, not to a derivative of a completed correction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter Metric Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
open MaterialLinearExpression

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]

def actualNativeElevenMetric (T : PhysicalTarget F) (k : F) (q : MovingInput) : MaterialSmallMatrix :=
  (decodeHamiltonPhysical (T.read k (spacetimeChart q.1))).1

def actualNativeElevenMark (T : PhysicalTarget F) (k : F) (q : MovingInput) : ℝ :=
  T.read k (spacetimeChart q.1) none

theorem original_actual_native_eleven_metric_smooth (T : PhysicalTarget F) (k : F)
    (i j : Fin 4) : ContDiff ℝ ∞ (fun q=>actualNativeElevenMetric T k q i j) := by
  have H : ∀ r : HamiltonPhysicalRow,ContDiff ℝ ∞ (fun q : MovingInput=>T.read k (spacetimeChart q.1) r) :=
    fun r=>(contDiff_apply ℝ (fun _ : HamiltonPhysicalRow=>ℝ) r).comp
      ((T.smooth k).comp (spacetimeChart.contDiff.comp contDiff_fst))
  fin_cases i <;> fin_cases j <;> exact H _

theorem original_actual_native_eleven_mark_smooth (T : PhysicalTarget F) (k : F) :
    ContDiff ℝ ∞ (actualNativeElevenMark T k) :=
  (contDiff_apply ℝ (fun _ : HamiltonPhysicalRow=>ℝ) none).comp
    ((T.smooth k).comp (spacetimeChart.contDiff.comp contDiff_fst))

def actualPreparedDonorMetric (T : PhysicalTarget F) (Φ : TorusCover→TorusCover)
    (d : Fin 4→MovingInput) (e : Fin 4→MovingInput→L[ℝ]ℝ) (wgt : MovingInput→ℝ) (k : F) :
    MovingInput→MaterialSmallMatrix :=
  actualMaterialTensorPullback (hActualAxialMap Φ) d e (targetMetricShare wgt
    (actualNativeElevenMetric T k))

def actualPreparedDonorMark (T : PhysicalTarget F) (wgt : MovingInput→ℝ) (k : F) :
    MovingInput→ℝ :=
  targetMarkShare wgt (actualNativeElevenMark T k)

theorem original_prepared_donor_metric_smooth (T : PhysicalTarget F) (Φ : TorusCover→TorusCover)
    (sΦ : ContDiff ℝ ∞ (hActualAxialMap Φ)) (d : Fin 4→MovingInput) (e : Fin 4→MovingInput→L[ℝ]ℝ)
    (wgt : MovingInput→ℝ) (swgt : ContDiff ℝ ∞ wgt) (k : F) (q : MovingInput) :
    MaterialSmoothRows (actualPreparedDonorMetric T Φ d e wgt k) q := by
  intro i j
  let h := targetMetricShare wgt (actualNativeElevenMetric T k)
  have G (i j : Fin 4) : ContDiff ℝ ∞ (fun x=>h x i j) :=
    swgt.mul
      (original_actual_native_eleven_metric_smooth T k i j)
  let A := actualMaterialPullbackExpression (hActualAxialMap Φ) d e i j
  have sc := original_actual_material_pullback_coefficient_smooth (hActualAxialMap Φ) d e i j
    isOpen_univ sΦ.contDiffOn
  have sm := A.eval_smooth (fun a=>actualMetricJetSlots h a ∘ hActualAxialMap Φ)
    isOpen_univ sc (fun a=>((G a.1 a.2).comp sΦ).contDiffOn)
  have E : eval (fun a=>actualMetricJetSlots h a ∘ hActualAxialMap Φ) A =
      (fun x=>actualPreparedDonorMetric T Φ d e wgt k x i j) :=
    funext fun x=>original_actual_material_tensor_pullback_expression_exact (hActualAxialMap Φ) d e h x i j
  rw [←E]
  exact sm.contDiffAt (by simp)

theorem original_prepared_donor_mark_smooth (T : PhysicalTarget F) (wgt : MovingInput→ℝ)
    (swgt : ContDiff ℝ ∞ wgt) (k : F) : ContDiff ℝ ∞ (actualPreparedDonorMark T wgt k) :=
  swgt.mul
    (original_actual_native_eleven_mark_smooth T k)

theorem original_actual_native_eleven_metric_combine (T : PhysicalTarget F)
    (a : ℝ) (k l : F) (q : MovingInput) :
    actualNativeElevenMetric T (a • k+l) q =
      a • actualNativeElevenMetric T k q+actualNativeElevenMetric T l q := by
  ext i j
  simp only [actualNativeElevenMetric,map_add,map_smul]
  fin_cases i <;> fin_cases j <;> rfl

theorem original_prepared_donor_metric_combine (T : PhysicalTarget F) (Φ : TorusCover→TorusCover)
    (d : Fin 4→MovingInput) (e : Fin 4→MovingInput→L[ℝ]ℝ) (wgt : MovingInput→ℝ) (a : ℝ) (k l : F) :
    actualPreparedDonorMetric T Φ d e wgt (a • k+l) =
      fun x=>a • actualPreparedDonorMetric T Φ d e wgt k x+actualPreparedDonorMetric T Φ d e wgt l x := by
  funext q
  ext i j
  simp only [actualPreparedDonorMetric,actualMaterialTensorPullback,Matrix.of_apply,Matrix.add_apply,
    Matrix.smul_apply,targetMetricShare,original_actual_native_eleven_metric_combine,smul_eq_mul,
    Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem original_prepared_donor_mark_combine (T : PhysicalTarget F) (wgt : MovingInput→ℝ)
    (a : ℝ) (k l : F) :
    actualPreparedDonorMark T wgt (a • k+l) =
      fun x=>a*actualPreparedDonorMark T wgt k x+actualPreparedDonorMark T wgt l x := by
  funext q
  simp only [actualPreparedDonorMark,targetMarkShare,actualNativeElevenMark,map_add,map_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem original_prepared_donor_zero (T : PhysicalTarget F) (Φ : TorusCover→TorusCover)
    (d : Fin 4→MovingInput) (e : Fin 4→MovingInput→L[ℝ]ℝ) (wgt : MovingInput→ℝ) :
    actualPreparedDonorMetric T Φ d e wgt 0=0 ∧ actualPreparedDonorMark T wgt 0=0 := by
  have H : actualNativeElevenMetric T 0=0 := by
    funext q
    ext i j
    simp only [actualNativeElevenMetric,map_zero]
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨?_,?_⟩
  · funext q
    ext i j
    simp [actualPreparedDonorMetric,H,targetMetricShare,actualMaterialTensorPullback]
  · funext q
    simp [actualPreparedDonorMark,targetMarkShare,actualNativeElevenMark]

#print axioms original_prepared_donor_metric_smooth
#print axioms original_prepared_donor_mark_smooth
#print axioms original_prepared_donor_metric_combine
#print axioms original_prepared_donor_mark_combine
#print axioms original_prepared_donor_zero
end SAQG.Sections.Gravity.Hamilton09

