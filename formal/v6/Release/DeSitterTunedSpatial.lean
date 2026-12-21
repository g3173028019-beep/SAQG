import Release.MinkowskiSphericalFourier
import Release.DeSitterSpatialCone
import Release.DeSitterScalarGreen

/-! Tuned massive (m²=2) actual de Sitter spatial propagation.
The finite-speed comparison is proved for the inverse Fourier Green
operator on real-space data, by exact equality with the causal
spherical formula; it is not inferred from time support of modes. -/
namespace SAQG.Release.ConformalScalarKG
open MeasureTheory Set SAQG.Release.MinkowskiSphere
open SAQG.Release.MinkowskiCausalVolterra SAQG.Release.ScalarRetardedOscillator
open scoped FourierTransform Real
noncomputable section
set_option maxHeartbeats 1300000

def tunedSpatial (f : Space3→ℂ) (t : ℝ) (x : Space3) : ℂ :=
  𝓕⁻ (fun p => (curvedRetarded (2*Real.pi*‖p‖) t : ℂ)*𝓕 f p) x

def metricFuture (S : Set Space3) : Set (ℝ×Space3) :=
  {tx | ∃ y∈S, conformalReach 0 tx.1 y tx.2}

theorem tuned_mode_sinc (p : Space3) (t : ℝ) (ht : 0≤t) :
    curvedRetarded (2*Real.pi*‖p‖) t =
      (t/deSitterScale t)*Real.sinc (2*Real.pi*‖p‖*t) := by
  rw [curvedRetarded,retarded,add_zero,Real.sqrt_sq (by positivity),max_eq_left ht,sine]
  ring

theorem tunedSpatial_past (f : Space3→ℂ) (t : ℝ) (ht : t≤0) (x : Space3) :
    tunedSpatial f t x=0 := by
  unfold tunedSpatial
  rw [Real.fourierInv_eq']
  simp [curvedRetarded_past _ _ ht]

theorem tunedSpatial_eq_spherical (f : Space3→ℂ) (hfc : Continuous f)
    (hf : Integrable f) (hF : Integrable (𝓕 f)) (t : ℝ) (ht : 0≤t) (x : Space3) :
    tunedSpatial f t x =
      (t/deSitterScale t : ℂ) * ∫ ω : Surface3, f (x-t • (ω:Space3)) ∂unitSphereLaw := by
  have hi := hfc.fourierInv_fourier_eq hf hF
  have H := average_fourierInv (𝓕 f) hF x t
  rw [hi] at H
  rw [H]
  unfold tunedSpatial
  simp_rw [tuned_mode_sinc _ _ ht,Complex.ofReal_mul]
  rw [Real.fourierInv_eq',Real.fourierInv_eq',← integral_const_mul]
  congr 1
  funext p
  simp only [smul_eq_mul]
  push_cast
  ring

theorem deSitter_tuned_spatial_finite_speed (f : Space3→ℂ) (hfc : Continuous f)
    (hf : Integrable f) (hF : Integrable (𝓕 f))
    (S : Set Space3) (hS : ∀ y∉S, f y=0)
    {t : ℝ} {x : Space3} (ht₁ : t<1) (h : (t,x)∉metricFuture S) :
    tunedSpatial f t x=0 := by
  by_cases ht : 0≤t
  · rw [tunedSpatial_eq_spherical f hfc hf hF t ht x]
    have hz (ω : Surface3) : f (x-t • (ω:Space3))=0 := by
      apply hS
      intro hy
      apply h
      refine ⟨_,hy,conformal_reach_chord ht₁ ?_⟩
      change ‖x-(x-t • (ω:Space3))‖≤t-0
      rw [show x-(x-t • (ω:Space3))=t • (ω:Space3) by abel,
        sphere_displacement t ht ω,sub_zero]
    simp [hz]
  · exact tunedSpatial_past f t (le_of_lt (lt_of_not_ge ht)) x

#print axioms tunedSpatial_eq_spherical
#print axioms deSitter_tuned_spatial_finite_speed
end
end SAQG.Release.ConformalScalarKG
