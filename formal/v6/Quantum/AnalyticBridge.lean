import Quantum.PreparedMass
import Dynamics.Analytic

open MeasureTheory Set
namespace SAQG.Quantum

open SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι]

/-- The occupied work written directly with the spectral data of the
same first-order operator and physical contact column. -/
noncomputable def SpectralPort.mixedWork (s : SpectralPort ι) (x a b : ℝ) : ℝ :=
  ∫ l in Ioi (0:ℝ), Real.log (mixedRatio (s.T l) x a b)

noncomputable def SpectralPort.guideJ (s : SpectralPort ι) (x a b : ℝ) : ℝ :=
  s.mixedWork x a b/(8*Real.pi)

theorem SpectralPort.dynamics_work (s : SpectralPort ι) (x a b : ℝ) :
    guideWorkJ s.dynamics x a b = s.guideJ x a b := by
  simp only [guideWorkJ, SpectralPort.guideJ, SpectralPort.mixedWork, staticDensity,
    s.dynamics_T, mixedRatio]

/-- The exact spectral weight transformation and the real positive
support are upstream of the zero-frequency response rather than
additional, independently fitted data. -/
theorem SpectralPort.actual_pair_calibration (s : SpectralPort ι) (M x a b δ : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < δ) (hg : ∀ i, δ ≤ s.mass i^2) :
    HasDerivWithinAt (pairKernelZ s.dynamics M x a b) (M*s.guideJ x a b/(4*Real.pi))
      (Ioi 0) 0 := by
  rw [← s.dynamics_work]
  exact pair_calibration s.dynamics M x a b δ hx ha hb hd (s.dynamics_gap δ hg)

end SAQG.Quantum
