import Dynamics.RingWindingDerivatives
import Dynamics.RingPropagatingMomentImages
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! The coefficients of the original homogeneous continuation are
calculated from every genuine differentiated image moment. -/
noncomputable section
open MeasureTheory Set SAQG.Quantum SAQG.Causal
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ringBesselMoment (j : ℕ) (m l : ℝ) (w : ℤ) : ℝ :=
  if w=0 then (j.factorial:ℝ)/m^(j+1)
  else 2*(|(w:ℝ)| *l/(2*Real.sqrt m))^(j+1)*
    windingKOrder (j+1) (|(w:ℝ)| *l*Real.sqrt m)

theorem ring_original_image_iteratedDeriv (S : SpectralPort ι)
    (M x a b θ l δ : ℝ) (h : ℤ) (hδ : 0 < δ) (hl : 0 < l)
    (hg : ∀ i, δ ≤ S.mass i^2) (j : ℕ) :
    ∀ z ∈ Ioi (-(δ/2)), iteratedDerivWithin j
      (ringLoadedImageQuotient S M x a b θ l h) (Ioi (-(δ/2))) z =
        (M/(32*Real.pi^2))*ringLoadedImageDerivative S j x a b θ l h z := by
  induction j with
  | zero =>
      intro z _
      simp [ringLoadedImageQuotient, ringLoadedImageDerivative, ringDerivativeImage]
  | succ j ih =>
      intro z hz
      rw [iteratedDerivWithin_succ]
      calc
        _ = derivWithin (fun v => (M/(32*Real.pi^2)) *
            ringLoadedImageDerivative S j x a b θ l h v) (Ioi (-(δ/2))) z :=
          derivWithin_congr (fun v hv => ih v hv) (ih z hz)
        _ = _ :=
          ((ring_loaded_derivative_step S j x a b θ l δ z h hδ hl hz hg).const_mul _).hasDerivWithinAt.derivWithin
            (isOpen_Ioi.uniqueDiffWithinAt hz)

theorem ring_original_homogeneous_Taylor_moment (S : SpectralPort ι)
    (M x a b θ l δ : ℝ) (hδ : 0 < δ) (hl : 0 < l)
    (hg : ∀ i, δ ≤ S.mass i^2) (j : ℕ) :
    iteratedDerivWithin j (ringLoadedImageQuotient S M x a b θ l 0)
        (Ioi (-(δ/2))) 0 / (j.factorial:ℝ) =
      (M/(32*Real.pi^2)) * ∑' w : ℤ,
        ∫ q, ((-(parameterFraction q.2))^j/(j.factorial:ℝ)) *
          Real.cos ((w:ℝ)*θ)*ringBesselMoment j (massSquaredMix q) l w
        ∂ringPhysicalPairMeasure S x a b := by
  have h0 : (0:ℝ) ∈ Ioi (-(δ/2)) := neg_lt_zero.mpr (by positivity : 0 < δ/2)
  rw [ring_original_image_iteratedDeriv S M x a b θ l δ 0 hδ hl hg j 0 h0,
    div_eq_mul_inv,mul_assoc,ringLoadedImageDerivative,← tsum_mul_right]
  congr 1
  apply tsum_congr
  intro w
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ring_physical_pair_mass_gap S x a b δ hg] with q hq
  let m := massSquaredMix q
  have hm : 0 < m := hδ.trans_le hq
  have h (t : ℝ) : ringDerivativeImage j θ l 0 0 w q t =
      ((-(parameterFraction q.2))^j*Real.cos ((w:ℝ)*θ))*
          (t^j*Real.exp (-m*t-ringRadius w l t)) := by
    unfold ringDerivativeImage ringPairImageTime m
    simp only [mul_zero,add_zero,Int.mul_zero,Int.cast_zero,Real.exp_sub]
    rw [Real.exp_neg]
    ring
  simp_rw [h]
  rw [integral_const_mul,ring_propagating_moment_atomic_image m l j w hm hl]
  unfold ringBesselMoment m
  rw [div_eq_mul_inv]
  ring

#print axioms ring_original_image_iteratedDeriv
#print axioms ring_original_homogeneous_Taylor_moment
end SAQG.Full.Dynamics
