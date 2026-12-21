import Quantum.CurvatureProperTime
import Gravity.Section27Material

/-! Org:copies: connect the actual same-support curvature/line work
normalization to the integrated smooth round product equation. The
material geometry and no-other-axial-work premise are kept distinct
from the Clifford count. -/
noncomputable section
open Set Filter MeasureTheory Matrix
namespace SAQG.Quantum.Section05
open SAQG.Quantum.CurvatureProperTime SAQG.Quantum.MicroscopicHeat
open SAQG.Full.Gravity.ProductScreen
variable {ι : Type*} {I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]

theorem actual_positive_guide_work (H : Matrix ι ι ℝ) (PH : H.PosDef) (e : ι→ℝ)
    (he : ∑ i,e i^2=1) (x a b : ℝ) (hx : 0≤x) (ha : 0<a) (hb : 0<b) :
    0<(SpectralPort.fromSupport H PH e he).guideJ x a b := by
  let S := SpectralPort.fromSupport H PH e he
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let f := mixedLog S x a b
  have HI : Integrable f μ := (actual_curvature_proper_time H PH e he x a b hx ha.le hb.le).1
  have HP : ∀ᵐ l ∂μ,0<f l := by
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioi (a:=(0:ℝ)))] with l hl
    have ht : 0<S.T l := by rw [← S.moment_one l hl.le]; exact S.moment_pos 1 l hl.le
    exact mixedLog_pos (S.T l) x a b ht hx ha hb
  have HS : Function.support f =ᵐ[μ] (univ : Set ℝ) :=
    HP.mono fun l h=>by simp [Function.mem_support,h.ne']
  have P : 0<∫ l,f l ∂μ := (integral_pos_iff_support_of_nonneg_ae (HP.mono fun _ h=>h.le) HI).2
    (by rw [measure_congr HS]; simp [μ,Real.volume_Ioi])
  change 0<(∫ l,f l ∂μ)/(8*Real.pi)
  exact div_pos P (by positivity)

theorem actual_spherical_calibration_copy_count (H : Matrix ι ι ℝ) (PH : H.PosDef)
    (e : ι→ℝ) (he : ∑ i,e i^2=1) (M hbar x a b : ℝ)
    (hM : 0<M) (hh : 0<hbar) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (r deficit : I→ℝ) (round : (∑ i,deficit i)=4*Real.pi) :
    let S := SpectralPort.fromSupport H PH e he
    let F := M*hbar/2*(∫ t in Ioi 0,bulkCurvatureDensity H e x a b t)
    let J := hbar*S.guideJ x a b
    (∀ i,2*F*deficit i=J*r i) →
      (∀ i,deficit i=actualCoreDeficit M (r i)) ∧ ∑ i,r i=2*M := by
  intro S F J axial
  have j : 0<J := mul_pos hh (actual_positive_guide_work H PH e he x a b hx ha hb)
  have scale : F=M*J/(4*Real.pi) :=
    (physical_curvature_calibration H PH e he M hbar x a b hx ha.le hb.le).2.2
  have D (i : I) := physical_deficit_from_measured_fixed_material M J F (r i) (deficit i)
    hM.ne' j.ne' scale (axial i)
  refine ⟨D,physical_total_copy_count M hM.ne' r ?_⟩
  simp_rw [← D]
  exact round

#print axioms actual_positive_guide_work
#print axioms actual_spherical_calibration_copy_count
end SAQG.Quantum.Section05
