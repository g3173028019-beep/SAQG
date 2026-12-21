import Dynamics.RingUniformMode
import Dynamics.RingUniformContinuity
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Exact len:equal on both physical twists. Temporal probe p and
spacelike variable z=p² are distinguished. The physical kernel
vanishes at zero probe, so no extra subtraction is assumed. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum SAQG.Causal
open scoped Topology
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The existing actual square-root trace sum at the two physical
twists, expressed with the same momentum used by the probe kernel. -/
theorem loadedUniform_ground_hasSum (S : SpectralPort ι)
    (x a b θ l δ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hθ : θ=0 ∨ θ=Real.pi) (hl : 0 < l) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    HasSum (fun n : ℤ => l⁻¹*axialSqrtMode S x a b (ringMomentum θ l n))
      (ringImageEnergy (loadedAxialHeat S x a b δ ha hb hd hg) θ l) := by
  rcases hθ with rfl | rfl
  · simpa only [ringMomentum,periodicAxialMomentum,add_zero] using
      periodic_loaded_square_root_hasSum S x a b δ l hx ha hb hd hg hl
  · exact antiperiodic_loaded_square_root_hasSum S x a b δ l hx ha hb hd hg hl

/-- Correct zero-frequency normalization before multiplication by
M/(32π²): the bubble with its 2/ℓ prefactor equals 8π times J. -/
theorem loadedTemporalReadout_zero (S : SpectralPort ι)
    (x a b θ l δ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hθ : θ=0 ∨ θ=Real.pi) (hl : 0 < l) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    loadedTemporalReadout S x a b θ l 0 =
      8*Real.pi*ringImageEnergy (loadedAxialHeat S x a b δ ha hb hd hg) θ l := by
  let P := loadedAxialHeat S x a b δ ha hb hd hg
  let μ := exposureMeasure a b
  let f := fun (n : ℤ) (q : ℝ×ℝ) => loadedRingProbeMode S (x+q.1+q.2) θ l 0 0 n
  let j := fun n : ℤ => axialSqrtMode S x a b (ringMomentum θ l n)
  have hJ : HasSum (fun n => l⁻¹*j n) (ringImageEnergy P θ l) :=
    loadedUniform_ground_hasSum S x a b θ l δ hx ha hb hθ hl hd hg
  have hj : Summable j := by
    refine (hJ.summable.mul_left l).congr ?_
    intro n
    change l*(l⁻¹*j n)=j n
    rw [← mul_assoc,mul_inv_cancel₀ hl.ne',one_mul]
  have hNonneg (n : ℤ) : 0 ≤ᵐ[μ] f n := by
    filter_upwards [exposure_support_inner a b] with q hq
    exact loadedUniformProbeMode_nonneg S (x+q.1+q.2) θ l 0 δ n
      (by linarith [hq.1.1,hq.2.1]) hd hg
  have hExp := loadedRingProbe_exposure_integrable S x a b θ l 0 δ 0 hx hl hd hg
  have hi (n : ℤ) : Integrable (f n) μ := by
    refine (hExp.const_mul (l/2)).mono' ?_ ?_
    · exact ((loadedUniformProbeMode_measurable_c S θ l n).comp
        (show Measurable (fun q : ℝ×ℝ => x+q.1+q.2) by fun_prop)).aestronglyMeasurable
    · filter_upwards [hNonneg n,exposure_support_inner a b] with q hn hq
      have hc : 0 ≤ x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
      have hs := loadedRingProbe_mode_summable S (x+q.1+q.2) θ l 0 δ 0 hc hl hd hg
      rw [Real.norm_of_nonneg hn]
      change f n q ≤ (l/2)*loadedRingProbeBubble S (x+q.1+q.2) θ l 0 0
      unfold loadedRingProbeBubble
      rw [← mul_assoc,show (l/2)*(2/l)=1 by field_simp,one_mul]
      exact hs.le_tsum n (fun m _ => loadedUniformProbeMode_nonneg S (x+q.1+q.2) θ l 0 δ m hc hd hg)
  have hNorm (n : ℤ) : (∫ q, ‖f n q‖ ∂μ) = 4*Real.pi*j n := by
    rw [show (∫ q, ‖f n q‖ ∂μ) = ∫ q, f n q ∂μ from
      integral_congr_ae ((hNonneg n).mono (fun _ hq => Real.norm_of_nonneg hq))]
    exact loadedUniformMode_eq_square_root S x a b θ l δ n hx ha.le hb.le hd hg
  have hS : Summable (fun n : ℤ => ∫ q, ‖f n q‖ ∂μ) := by
    simp_rw [hNorm]
    exact hj.mul_left _
  change (∫ q, (2/l)*∑' n, f n q ∂μ) = 8*Real.pi*ringImageEnergy P θ l
  rw [integral_const_mul,← integral_tsum_of_summable_integral_norm hi hS]
  have hM (n : ℤ) : (∫ q, f n q ∂μ) = 4*Real.pi*j n :=
    loadedUniformMode_eq_square_root S x a b θ l δ n hx ha.le hb.le hd hg
  simp_rw [hM,tsum_mul_left]
  have hE := hJ.tsum_eq
  rw [tsum_mul_left] at hE
  rw [← hE]
  ring

private theorem loadedTemporalKernel_factor (S : SpectralPort ι) (M x a b θ l p : ℝ) :
    loadedRingProbeKernel S M x a b θ l p 0 =
      (M/(32*Real.pi^2))*p^2*loadedTemporalReadout S x a b θ l p := by
  unfold loadedRingProbeKernel loadedTemporalReadout probeMomentum
  simp

theorem loadedTemporal_div_limit (S : SpectralPort ι)
    (M x a b θ l δ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hθ : θ=0 ∨ θ=Real.pi) (hl : 0 < l) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    Tendsto (fun p => loadedRingProbeKernel S M x a b θ l p 0/p^2) (𝓝[≠] 0)
      (𝓝 (M/(4*Real.pi)*ringImageEnergy (loadedAxialHeat S x a b δ ha hb hd hg) θ l)) := by
  let P := loadedAxialHeat S x a b δ ha hb hd hg
  let R := loadedTemporalReadout S x a b θ l
  let C := M/(32*Real.pi^2)
  have hR : Continuous R := loadedTemporalReadout_continuous S x a b θ l δ hx hl hd hg
  have hL : C*R 0 = M/(4*Real.pi)*ringImageEnergy P θ l := by
    unfold C R P
    rw [loadedTemporalReadout_zero S x a b θ l δ hx ha hb hθ hl hd hg]
    field_simp [Real.pi_ne_zero]
    ring
  have H : Tendsto (fun p => C*R p) (𝓝[≠] (0:ℝ)) (𝓝 (C*R 0)) :=
    (continuous_const.mul hR).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hL] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : p ≠ 0 := hp
  rw [loadedTemporalKernel_factor]
  change C*R p = C*p^2*R p/p^2
  field_simp

def loadedTemporalZKernel (S : SpectralPort ι) (M x a b θ l z : ℝ) : ℝ :=
  loadedRingProbeKernel S M x a b θ l (Real.sqrt z) 0

/-- Right derivative in z = p², rather than a first derivative in
p. This is the measured uniform coefficient at finite circumference. -/
theorem loadedTemporalZ_hasDerivWithinAt (S : SpectralPort ι)
    (M x a b θ l δ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hθ : θ=0 ∨ θ=Real.pi) (hl : 0 < l) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    HasDerivWithinAt (loadedTemporalZKernel S M x a b θ l)
      (M/(4*Real.pi)*ringImageEnergy (loadedAxialHeat S x a b δ ha hb hd hg) θ l)
      (Ici 0) 0 := by
  let P := loadedAxialHeat S x a b δ ha hb hd hg
  let R := loadedTemporalReadout S x a b θ l
  let C := M/(32*Real.pi^2)
  have hR : Continuous R := loadedTemporalReadout_continuous S x a b θ l δ hx hl hd hg
  have hL : C*R (Real.sqrt 0) = M/(4*Real.pi)*ringImageEnergy P θ l := by
    unfold C R P
    rw [Real.sqrt_zero,loadedTemporalReadout_zero S x a b θ l δ hx ha hb hθ hl hd hg]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hasDerivWithinAt_iff_tendsto_slope,slope_fun_def_field]
  have H : Tendsto (fun z => C*R (Real.sqrt z)) (𝓝[(Ici 0) \ {0}] (0:ℝ))
      (𝓝 (C*R (Real.sqrt 0))) :=
    (continuous_const.mul (hR.comp Real.continuous_sqrt)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  rw [hL] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : 0 ≤ z := hz.1
  have hne : z ≠ 0 := fun h => hz.2 (by simp [h])
  unfold loadedTemporalZKernel
  rw [loadedTemporalKernel_factor,loadedTemporalKernel_factor,Real.sq_sqrt hz',Real.sqrt_zero]
  change C*R (Real.sqrt z) = (C*z*R (Real.sqrt z)-C*(0:ℝ)^2*R 0)/(z-0)
  field_simp
  ring

/-- The corresponding constant-radius lever uses the same occupied
rest work, not an independent J or a second local contact term. -/
def occupiedRingTurnReadout (M l rho J : ℝ) : ℝ :=
  (rho*M*(l*J))/(2*(2*Real.pi*rho*l))

theorem occupiedRingTurn_normalized (M l rho J : ℝ) (hl : 0 < l) (hr : 0 < rho) :
    occupiedRingTurnReadout M l rho J = M/(4*Real.pi)*J := by
  unfold occupiedRingTurnReadout
  field_simp [hl.ne',hr.ne',Real.pi_ne_zero]
  ring

theorem loadedTemporalZ_hasDerivWithinAt_lever (S : SpectralPort ι)
    (M x a b θ l δ rho : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hθ : θ=0 ∨ θ=Real.pi) (hl : 0 < l) (hd : 0 < δ) (hr : 0 < rho)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    HasDerivWithinAt (loadedTemporalZKernel S M x a b θ l)
      (occupiedRingTurnReadout M l rho
        (ringImageEnergy (loadedAxialHeat S x a b δ ha hb hd hg) θ l)) (Ici 0) 0 := by
  rw [occupiedRingTurn_normalized _ _ _ _ hl hr]
  exact loadedTemporalZ_hasDerivWithinAt S M x a b θ l δ hx ha hb hθ hl hd hg

/-- When the independently measured lever supplies this local term,
subtract it from the direct phase kernel. The residual has zero
two-derivative coefficient; the original pair derivative is not
silently redefined to be this residual. -/
theorem loadedTemporalZ_once_subtracted (S : SpectralPort ι)
    (M x a b θ l δ rho : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hθ : θ=0 ∨ θ=Real.pi) (hl : 0 < l) (hd : 0 < δ) (hr : 0 < rho)
    (hg : ∀ i, δ ≤ S.mass i^2) :
    let F := occupiedRingTurnReadout M l rho
      (ringImageEnergy (loadedAxialHeat S x a b δ ha hb hd hg) θ l)
    HasDerivWithinAt (fun z => loadedTemporalZKernel S M x a b θ l z-F*z) 0 (Ici 0) 0 := by
  intro F
  have hk : HasDerivWithinAt (loadedTemporalZKernel S M x a b θ l) F (Ici 0) 0 :=
    loadedTemporalZ_hasDerivWithinAt_lever S M x a b θ l δ rho hx ha hb hθ hl hd hr hg
  have hlin : HasDerivWithinAt (fun z : ℝ => F*z) F (Ici 0) 0 := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id (0:ℝ)).const_mul F).hasDerivWithinAt (s:=Ici 0)
  simpa only [sub_self,Pi.sub_def] using hk.sub hlin

#print axioms loadedTemporalReadout_zero
#print axioms loadedTemporal_div_limit
#print axioms loadedTemporalZ_hasDerivWithinAt
#print axioms loadedTemporalZ_hasDerivWithinAt_lever
#print axioms loadedTemporalZ_once_subtracted
end SAQG.Full.Dynamics
