import Release.ActualIncomingProfiles
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The exact two incident continuum vectors from rev:profiles. The
numerical B₀ in the strict kinetic margin is their actual Hilbert norm
squared, not a supplied extra vector normalization. -/
namespace SAQG.Release.ActualIncomingProfiles
open MeasureTheory Set
open SAQG.Release.ProfileThreshold
open scoped ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000

abbrev incidentMeasure : Measure ℝ := volume.restrict (Ici 0)
abbrev Wave := Lp ℂ 2 incidentMeasure
abbrev IncomingPair := WithLp 2 (Wave × Wave)

private theorem wave_norm_square (v : Wave) :
    ‖v‖^2 = ∫ s, ‖v s‖^2 ∂incidentMeasure := by
  calc
    ‖v‖^2 = (inner ℂ v v).re := by simp [← Complex.ofReal_pow]
    _ = (∫ s, (‖v s‖^2 : ℝ) ∂incidentMeasure) := by
      rw [MeasureTheory.L2.inner_def]
      have h : (fun s => inner ℂ (v s) (v s)) = (fun s => ((‖v s‖^2 : ℝ) : ℂ)) := by
        funext s
        exact (inner_self_eq_norm_sq_to_K (v s)).trans (Complex.ofReal_pow _ _).symm
      rw [h,integral_complex_ofReal,Complex.ofReal_re]

theorem actual_two_incident_profiles (F b : ℝ) (H : ℝ→ℝ) (hF : 0<F) (hb : 0≤b)
    (hH : Measurable H) (hHi : IntegrableOn (fun s => H s^2) (Ici 0)) :
    ∃ v : IncomingPair,
      (fun s => ‖(WithLp.ofLp v).1 s‖^2) =ᵐ[incidentMeasure] gravWeight F H ∧
      (fun s => ‖(WithLp.ofLp v).2 s‖^2) =ᵐ[incidentMeasure] scalarWeight b F H ∧
      ‖v‖^2 = ∫ s in Ici (0:ℝ), gravWeight F H s+scalarWeight b F H s := by
  have hgM : Measurable (gravWeight F H) := by unfold gravWeight; fun_prop
  have hpM : Measurable (scalarWeight b F H) := by unfold scalarWeight; fun_prop
  have hgI := gravWeight_integrable F H hHi
  have hpI := scalarWeight_integrable b F H hb hF hH hHi
  have hgN : ∀ᵐ s ∂incidentMeasure, 0≤gravWeight F H s := by
    filter_upwards with s
    unfold gravWeight
    positivity
  have hpN : ∀ᵐ s ∂incidentMeasure, 0≤scalarWeight b F H s := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ici (0:ℝ)) measurableSet_Ici] with s hs
    have hs₀ : 0≤s := hs
    unfold scalarWeight
    exact mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
      (div_nonneg (sq_nonneg _) (by positivity))
  obtain ⟨g,_,hg⟩ := canonicalAmplitude_l2 incidentMeasure _ hgM hgI hgN
  obtain ⟨u,_,hu⟩ := canonicalAmplitude_l2 incidentMeasure _ hpM hpI hpN
  refine ⟨WithLp.toLp 2 (g,u),hg,hu,?_⟩
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖g‖^2+‖u‖^2=_
  rw [wave_norm_square g,wave_norm_square u,integral_congr_ae hg,integral_congr_ae hu]
  exact (integral_add hgI hpI).symm

#print axioms actual_two_incident_profiles
end
end SAQG.Release.ActualIncomingProfiles
