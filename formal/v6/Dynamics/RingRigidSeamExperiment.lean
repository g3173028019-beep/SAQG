import Dynamics.RingRigidPhysicalNull
import Dynamics.RingSeamMinimum
import Dynamics.RingUniformCalibration

/-! Literal len:experiment: first travelling harmonic versus the
homogeneous temporal reading and occupied lever on the same selected
physical quartet. The derivative is in invariant z, not p. -/
noncomputable section
open MeasureTheory Set SAQG.Quantum SAQG.Causal
namespace SAQG.Full.Dynamics
set_option maxHeartbeats 650000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rigidQuartetNullExtension (S : SpectralPort ι) (M x a b l : ℝ) (z : ℝ) : ℝ :=
  (z*ringLoadedImageQuotient S M x a b 0 l 1 z+
    3*(z*ringLoadedImageQuotient S M x a b Real.pi l 1 z))/4

def rigidQuartetUniformKernel (S : SpectralPort ι) (M x a b l : ℝ) (z : ℝ) : ℝ :=
  (loadedTemporalZKernel S M x a b 0 l z+
    3*loadedTemporalZKernel S M x a b Real.pi l z)/4

theorem original_first_harmonic_quartet_extension (S : SpectralPort ι)
    (M x a b δ l p : ℝ) (hx : 0 ≤ x) (hd : 0 < δ) (hl : 0 < l)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    (loadedRingProbeKernel S M x a b 0 l p 1+
      3*loadedRingProbeKernel S M x a b Real.pi l p 1)/4 =
    rigidQuartetNullExtension S M x a b l (p^2+probeMomentum l 1^2) := by
  rw [ring_original_kernel_equals_image_extension S M x a b 0 l p δ 1 hx hd hl hg,
    ring_original_kernel_equals_image_extension S M x a b Real.pi l p δ 1 hx hd hl hg]
  rfl

variable [Unique ι]

theorem original_rigid_quartet_first_harmonic_at_minimum (S : SpectralPort ι)
    (M x a b δ rho : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hr : 0 < rho) (hg : ∀ i, δ ≤ S.mass i^2) :
    let P := loadedAxialHeat S x a b δ ha hb hd hg
    let Finf := M/(4*Real.pi)*infiniteRingDensity P
    ∃ l₀ > 0, let Ft := M/(4*Real.pi)*seamAxialTension P l₀
      (∀ l > 0, seamMeanDensity P l₀ ≤ seamMeanDensity P l) ∧
      rigidQuartetNullExtension S M x a b l₀ 0 = 0 ∧
      HasDerivAt (rigidQuartetNullExtension S M x a b l₀) Finf 0 ∧
      Ft < Finf ∧
      HasDerivWithinAt (rigidQuartetUniformKernel S M x a b l₀) Ft (Ici 0) 0 ∧
      occupiedRingTurnReadout M l₀ rho (seamMeanDensity P l₀) = Ft := by
  intro P Finf
  obtain ⟨l₀,hl₀,hmin,hbelow,htension⟩ :=
    loaded_seam_global_minimum S x a b δ hx ha hb hd hg
  let Ft := M/(4*Real.pi)*seamAxialTension P l₀
  have hN₀ := original_rigid_null_hasSlope_infinite S M x a b 0 l₀ δ 1 ha hb hd hl₀ hg
    (.inl rfl) one_ne_zero
  have hNπ := original_rigid_null_hasSlope_infinite S M x a b Real.pi l₀ δ 1 ha hb hd hl₀ hg
    (.inr rfl) one_ne_zero
  have hN : HasDerivAt (rigidQuartetNullExtension S M x a b l₀) Finf 0 := by
    have H := (hN₀.add (hNπ.const_mul 3)).div_const 4
    change HasDerivAt (rigidQuartetNullExtension S M x a b l₀) ((Finf+3*Finf)/4) 0 at H
    simpa only [show (Finf+3*Finf)/4 = Finf by ring] using H
  have hpos : 0 < M/(4*Real.pi) := by positivity
  have htb : seamAxialTension P l₀ < infiniteRingDensity P := by
    rw [← htension]
    exact hbelow
  have hU₀ := loadedTemporalZ_hasDerivWithinAt S M x a b 0 l₀ δ hx ha hb
    (.inl rfl) hl₀ hd hg
  have hUπ := loadedTemporalZ_hasDerivWithinAt S M x a b Real.pi l₀ δ hx ha hb
    (.inr rfl) hl₀ hd hg
  have hU : HasDerivWithinAt (rigidQuartetUniformKernel S M x a b l₀) Ft (Ici 0) 0 := by
    have H := (hU₀.add (hUπ.const_mul 3)).div_const 4
    let C := M/(4*Real.pi)
    have hC : (C*ringImageEnergy P 0 l₀+3*(C*ringImageEnergy P Real.pi l₀))/4 = Ft := by
      unfold Ft C
      rw [← htension,seamMeanDensity]
      ring
    change HasDerivWithinAt (rigidQuartetUniformKernel S M x a b l₀)
      ((C*ringImageEnergy P 0 l₀+3*(C*ringImageEnergy P Real.pi l₀))/4) (Ici 0) 0 at H
    rwa [hC] at H
  refine ⟨l₀,hl₀,hmin,?_,hN,mul_lt_mul_of_pos_left htb hpos,hU,?_⟩
  · simp [rigidQuartetNullExtension]
  · rw [occupiedRingTurn_normalized M l₀ rho _ hl₀ hr,htension]

#print axioms original_first_harmonic_quartet_extension
#print axioms original_rigid_quartet_first_harmonic_at_minimum
end SAQG.Full.Dynamics
