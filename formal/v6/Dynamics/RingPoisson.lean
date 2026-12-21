import Dynamics.RingHeat
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! Exact regulated direct/dual periodic axial heat identity, with
physical circumference and the manuscript's normalization. The
positive proper-time regulator treats both sides identically. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace SAQG.Full.Dynamics

def periodicAxialMomentum (l : ℝ) (n : ℤ) : ℝ := 2*Real.pi*(n:ℝ)/l

theorem periodic_ring_heat_theta (l t : ℝ) (hl : 0 < l) (ht : 0 < t) :
    (∑' n : ℤ, Real.exp (-t*periodicAxialMomentum l n^2)) =
      l/(2*Real.sqrt (Real.pi*t)) *
        (∑' w : ℤ, Real.exp (-((w:ℝ)*l)^2/(4*t))) := by
  let a := 4*Real.pi*t/l^2
  have ha : 0 < a := by unfold a; positivity
  have hs : 0 < Real.sqrt (Real.pi*t) := Real.sqrt_pos.2 (mul_pos Real.pi_pos ht)
  have hc₁ : (1:ℝ)/a^(1/2:ℝ) = l/(2*Real.sqrt (Real.pi*t)) := by
    have ha' : a = (2*Real.sqrt (Real.pi*t)/l)^2 := by
      unfold a
      rw [div_pow,mul_pow,Real.sq_sqrt (mul_nonneg Real.pi_pos.le ht.le)]
      ring
    rw [← Real.sqrt_eq_rpow,ha',Real.sqrt_sq_eq_abs,abs_of_pos (by positivity : 0 < 2*Real.sqrt (Real.pi*t)/l)]
    field_simp
  have hc₂ : Real.pi/a = l^2/(4*t) := by
    unfold a
    field_simp
  calc
    _ = ∑' n : ℤ, Real.exp (-Real.pi*a*(n:ℝ)^2) := by
      apply tsum_congr
      intro n
      congr 1
      unfold periodicAxialMomentum a
      field_simp <;> ring
    _ = _ := by
      rw [Real.tsum_exp_neg_mul_int_sq ha,hc₁]
      apply congrArg (fun z : ℝ => l/(2*Real.sqrt (Real.pi*t))*z)
      apply tsum_congr
      intro w
      apply congrArg Real.exp
      rw [show -Real.pi/a = -(Real.pi/a) by ring,hc₂]
      ring

def periodicRingDirectCut {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SAQG.Quantum.SpectralPort ι) (x a b l ε R : ℝ) : ℝ :=
  ∫ t in Icc ε R, (Real.sqrt t/(4*Real.sqrt Real.pi*l))*axialHeat S x a b t *
    (∑' n : ℤ, Real.exp (-t*periodicAxialMomentum l n^2))

def periodicRingImageCut {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SAQG.Quantum.SpectralPort ι) (x a b l ε R : ℝ) : ℝ :=
  ∫ t in Icc ε R, (8*Real.pi)⁻¹ * axialHeat S x a b t *
    (∑' w : ℤ, Real.exp (-((w:ℝ)*l)^2/(4*t)))

theorem periodic_ring_cut_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SAQG.Quantum.SpectralPort ι) (x a b l ε R : ℝ) (hl : 0 < l) (hε : 0 < ε) :
    periodicRingDirectCut S x a b l ε R = periodicRingImageCut S x a b l ε R := by
  unfold periodicRingDirectCut periodicRingImageCut
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hp : 0 < t := hε.trans_le ht.1
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 hp
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  dsimp only
  rw [periodic_ring_heat_theta l t hl hp, Real.sqrt_mul Real.pi_pos.le]
  have H :
      Real.sqrt t/(4*Real.sqrt Real.pi*l) *
        (l/(2*(Real.sqrt Real.pi*Real.sqrt t))) = (8*Real.pi)⁻¹ := by
    field_simp <;> nlinarith [Real.sq_sqrt Real.pi_pos.le]
  rw [← H]
  ring

#print axioms periodic_ring_heat_theta
#print axioms periodic_ring_cut_exact
end SAQG.Full.Dynamics
