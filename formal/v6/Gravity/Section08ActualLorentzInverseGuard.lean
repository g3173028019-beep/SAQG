import Gravity.ReggeRestContraction
import Gravity.ReggeHingeQuadrature
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The exact manuscript flat Lorentz metric is a boundedly invertible
operator on the genuine four-dimensional chart. Nearby frozen metrics
inherit the positive operator lower bound; no positive-definiteness of
Lorentz signature is used. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar
noncomputable section
set_option maxHeartbeats 1300000

theorem actual_flat_lorentz_bounded_below :
    ∃ m>0,∀ x : Coord,m*‖x‖≤‖flatPairContinuous x‖ := by
  have H : Function.Injective flatPairContinuous.toLinearMap := by
    intro x y eq
    have E : flatPairContinuous (x-y)=0 := by
      rw [map_sub]
      change flatPairContinuous x=flatPairContinuous y at eq
      exact sub_eq_zero.mpr eq
    have K := flatPair_nondegenerate_left (x-y) (fun z=>by
      have V := congrArg (fun L : Coord→L[ℝ] ℝ=>L z) E
      exact V)
    exact sub_eq_zero.mp K
  obtain ⟨K,hK,anti⟩ := flatPairContinuous.toLinearMap.injective_iff_antilipschitz.mp H
  have hK' : 0<(K:ℝ) := by exact_mod_cast hK
  refine ⟨(K:ℝ)⁻¹,inv_pos.mpr hK',?_⟩
  intro x
  have h := ZeroHomClass.bound_of_antilipschitz flatPairContinuous.toLinearMap anti x
  change ‖x‖≤(K:ℝ)*‖flatPairContinuous x‖ at h
  calc
    _= ‖x‖/(K:ℝ) := by rw [div_eq_mul_inv,mul_comm]
    _≤_ := (div_le_iff₀ hK').2 (by simpa [mul_comm] using h)

theorem actual_nearby_flat_lorentz_operator_guard :
    ∃ m>0,∀ g : EdgeMetric Coord,‖g-flatPairContinuous‖≤m→∀ x : Coord,m*‖x‖≤‖g x‖ := by
  obtain ⟨m,hm,H⟩ := actual_flat_lorentz_bounded_below
  refine ⟨m/2,by positivity,?_⟩
  intro g close x
  have B : ‖(g-flatPairContinuous) x‖≤(m/2)*‖x‖ :=
    ((g-flatPairContinuous).le_opNorm x).trans (mul_le_mul_of_nonneg_right close (norm_nonneg _))
  have A : flatPairContinuous x=g x-(g-flatPairContinuous) x := by
    change flatPairContinuous x=g x-(g x-flatPairContinuous x)
    abel
  have Z := H x
  rw [A] at Z
  exact (show (m/2)*‖x‖=m*‖x‖-(m/2)*‖x‖ by ring) ▸ (by
    linarith only [Z.trans ((norm_sub_le _ _).trans (add_le_add le_rfl B))])

#print axioms actual_flat_lorentz_bounded_below
#print axioms actual_nearby_flat_lorentz_operator_guard
end
end SAQG.Sections.Gravity.ReggeInterpolation
