import Gravity.Section09ActualPairedCutJets
import Gravity.Section09PhysicalTemporalSecondFormJet
/-! The temporal slice of the actual ambient covariant B_tt equals the
intrinsic one-variable restriction. It is an equality on the full open
time interval, so its two derivatives also agree. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
variable {W A : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

private theorem actual_slice_first_jet (I : Set ℝ) (IO : IsOpen I)
    (x : W) (f : TX W→A) (h : ∀ t∈I,AnalyticAt ℝ f (t,x)) :
    EqOn (deriv (fun t=>f (t,x))) (fun t=>fderiv ℝ f (t,x) eₜ) I := by
  intro t ht
  rw [←iteratedDeriv_one]
  exact (iteratedDeriv_time_line I IO x f h 1 ht).trans
    (jet_fderiv_time eₜ 0 (h t ht).contDiffAt).symm

theorem actual_slice_double_jet (I : Set ℝ) (IO : IsOpen I)
    (x : W) (f : TX W→A) (h : ∀ t∈I,AnalyticAt ℝ f (t,x)) :
    EqOn (iteratedDeriv 2 (fun t=>f (t,x)))
      (fun t=>fderiv ℝ (fun q=>fderiv ℝ f q eₜ) (t,x) eₜ) I := by
  intro t ht
  let E : (TX W→L[ℝ]A)→L[ℝ]A := ContinuousLinearMap.apply ℝ A eₜ
  have a : ∀ s∈I,AnalyticAt ℝ (fun q=>fderiv ℝ f q eₜ) (s,x) :=
    fun s hs=>(E.analyticAt _).comp (h s hs).fderiv
  have R : deriv (fun t=>f (t,x))=ᶠ[𝓝 t](fun s=>fderiv ℝ f (s,x) eₜ) :=
    mem_of_superset (IO.mem_nhds ht) (actual_slice_first_jet I IO x f h)
  rw [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,R.deriv_eq]
  exact actual_slice_first_jet I IO x (fun q=>fderiv ℝ f q eₜ) a ht

theorem original_actual_pure_Btt_equals_time_slice
    (I : Set ℝ) (IO : IsOpen I) (x : W)
    (F : TX W→Laboratory) (U Ui : TX W→M3)
    (h : ∀ t∈I,AnalyticFieldAt F U Ui (t,x)) :
    EqOn (fun t=>secondForm F U Ui eₜ eₜ (t,x))
      (secondForm (fun t=>F (t,x)) (fun t=>U (t,x)) (fun t=>Ui (t,x)) 1 1) I := by
  intro t ht
  apply Prod.ext
  · funext i
    have J := actual_slice_double_jet I IO x (fun q=>F q i) (fun s hs=>(h s hs).lab i) ht
    have R := congrFun (actual_pure_temporal_lab_second_form_read (fun t=>F (t,x))
      (fun t=>U (t,x)) (fun t=>Ui (t,x)) i) t
    exact J.symm.trans R.symm
  · have L : EqOn (fun t=>Ui (t,x)*deriv (fun s=>U (s,x)) t)
      (fun t=>lieRate U Ui eₜ (t,x)) I := by
      intro s hs
      have J := actual_slice_first_jet I IO x U (fun t ht=>(h t ht).compact) hs
      change Ui (s,x)*deriv (fun t=>U (t,x)) s=Ui (s,x)*fderiv ℝ U (s,x) eₜ
      exact congrArg (fun y : M3=>Ui (s,x)*y) J
    have C : ∀ s∈I,AnalyticAt ℝ (lieRate U Ui eₜ) (s,x) :=
      fun s hs=>lieRate_analytic (h s hs).compact (h s hs).inverse eₜ
    have R := congrFun (actual_pure_temporal_second_form_read (fun t=>F (t,x))
      (fun t=>U (t,x)) (fun t=>Ui (t,x))) t
    change compactCovRate (lieRate U Ui eₜ (t,x)) (lieRate U Ui eₜ (t,x))
      (fderiv ℝ (lieRate U Ui eₜ) (t,x) eₜ)=_
    unfold compactCovRate bracket
    have LL : (fun s=>Ui (s,x)*deriv (fun t=>U (t,x)) s)=ᶠ[𝓝 t]
        (fun s=>lieRate U Ui eₜ (s,x)) := mem_of_superset (IO.mem_nhds ht) L
    rw [sub_self,smul_zero,add_zero]
    exact (actual_slice_first_jet I IO x (lieRate U Ui eₜ) C ht).symm.trans
      (LL.deriv_eq.symm.trans R.symm)

theorem material_second_time_partial_eq_slice
    (I : Set ℝ) (IO : IsOpen I) (x : W) (f : TX W→ℝ)
    (h : ∀ t∈I,AnalyticAt ℝ f (t,x)) {t : ℝ} (ht : t∈I) :
    materialD₂ f eₜ eₜ (t,x)=iteratedDeriv 2 (fun s=>f (s,x)) t :=
  (actual_slice_double_jet I IO x f h ht).symm

#print axioms original_actual_pure_Btt_equals_time_slice
#print axioms material_second_time_partial_eq_slice
end
end SAQG.Sections.Gravity.MaterialGramConnection
