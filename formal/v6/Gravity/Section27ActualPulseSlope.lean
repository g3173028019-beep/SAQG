import Gravity.Section27ActualNonuniformPulseComparison
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Actual after-pulse slope of the same compatible closed product screen.
The source mean is produced by the measured screen profile and sewn
tensor equation at each time, not entered as a scalar forcing law.
Long manuscript 7534–7563, before any caustic. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
namespace SAQG.Full.Gravity.ProductScreen

/-- Keep the same quiet chart point and axial label; advance only the
retarded coordinate, so integration is across the same screen. -/
def Point.atPulseTime (p : Point) (u : ℝ) : Point := {p with u := u}

theorem original_actual_closed_nonuniform_pulse_leaves_negative_slope {X I : Type}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [Fintype I] (μ : Measure X) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (hμ : 0<quietArea μ) (D : X→Fields) (p : X→Point) (A : ℝ→ℝ)
    (u₀ u₁ F : ℝ) (hu : u₀<u₁) (hF : 0<F) (ρ P : X→Point→ℝ)
    (commonA : ∀ x,(D x).A=A)
    (jointP : Continuous (fun q : ℝ×X=>P q.2 ((p q.2).atPulseTime q.1)))
    (positive : ∀ u∈Icc u₀ u₁,∀ x,0≤P x ((p x).atPulseTime u))
    (active : ∃ u∈Ioo u₀ u₁,∃ x,0<P x ((p x).atPulseTime u))
    (initialRest : deriv A u₀=0)
    (quiet : ∀ u∈Ioo u₀ u₁,∀ x,
      ρ x ((p x).atPulseTime u)=2*F*quietGaussian (D x) ((p x).atPulseTime u))
    (law : ∀ u∈Ioo u₀ u₁,∀ x,
      fieldEquation (D x) F (ρ x) (P x) ((p x).atPulseTime u) 0 0)
    (hLap : ∀ u∈Ioo u₀ u₁,
      Integrable (fun x=>screenLaplacian (D x) ((p x).atPulseTime u)) μ)
    (tiles : ℝ→I→FluxBox)
    (atlas : ∀ u∈Ioo u₀ u₁,
      (∫ x,screenLaplacian (D x) ((p x).atPulseTime u) ∂μ)=∑ i,(tiles u i).integralDiv)
    (seam : (I×Fin 4) ≃ (I×Fin 4))
    (cancel : ∀ u∈Ioo u₀ u₁,∀ e : I×Fin 4,
      (tiles u (seam e).1).face (seam e).2=-(tiles u e.1).face e.2) :
    let mean := fun u=>quietMean μ (fun x=>P x ((p x).atPulseTime u))
    deriv A u₁= -(1/(4*F))*(∫ u in u₀..u₁,mean u/A u) ∧ deriv A u₁<0 := by
  let readout := fun (u : ℝ) (x : X)=>P x ((p x).atPulseTime u)
  let mean := fun u=>quietMean μ (readout u)
  have cProfile (u : ℝ) : Continuous (readout u) := by
    exact jointP.comp (continuous_const.prodMk continuous_id)
  have cIntegral : Continuous (fun u=>∫ x,readout u x ∂μ) := by
    have h := continuous_parametric_integral_of_continuous
      (μ:=μ) (f:=readout) jointP (s:=univ) isCompact_univ
    simpa only [Measure.restrict_univ] using h
  have cMean : Continuous mean := cIntegral.div_const (quietArea μ)
  obtain ⟨activeTime,hActiveTime,activePoint,hActivePoint⟩ := active
  have hApos (u : ℝ) : 0<A u := by
    simpa only [commonA activePoint] using (D activePoint).A_pos u
  have hA : ContDiff ℝ 2 A := by
    simpa only [commonA activePoint] using (D activePoint).A_smooth
  have cDA : ContDiff ℝ 1 (deriv A) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) A from hA)).2.2
  have nMean (u : ℝ) (hu' : u∈Icc u₀ u₁) : 0≤mean u :=
    div_nonneg (integral_nonneg (positive u hu')) hμ.le
  have hit : 0<mean activeTime := by
    have hArea : 0<μ.real univ := by simpa only [quietArea,Measure.real] using hμ
    have hI : Integrable (readout activeTime) μ :=
      (cProfile activeTime).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact actual_open_positive_mean_of_nonzero_pulse μ (readout activeTime) hArea
      (cProfile activeTime) hI (positive activeTime (Ioo_subset_Icc_self hActiveTime)) hActivePoint
  have meanEq (u : ℝ) (hu' : u∈Ioo u₀ u₁) : -4*F*A u*deriv (deriv A) u=mean u :=
    (original_actual_finitely_sewn_closed_pulse μ hμ D (fun x=>(p x).atPulseTime u)
      A u F ρ P commonA (fun _=>rfl) (quiet u hu') (law u hu') (hLap u hu')
      (tiles u) (atlas u hu') seam (cancel u hu')).1
  exact original_nontrivial_pulse_exact_slope_memory F A mean u₀ u₁ hu hF
    (fun u _=>hApos u) hA.continuous.continuousOn cMean.continuousOn cDA.continuous.continuousOn
    (fun u _=>cDA.differentiable (by decide) u) nMean
    ⟨activeTime,Ioo_subset_Icc_self hActiveTime,hit⟩ meanEq initialRest

#print axioms original_actual_closed_nonuniform_pulse_leaves_negative_slope
end SAQG.Full.Gravity.ProductScreen
