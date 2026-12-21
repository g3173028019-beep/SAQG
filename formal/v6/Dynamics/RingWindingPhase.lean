import Dynamics.RingWindingFilter

/-! The sine term cancels under exchanging actual ordered mass pairs and
reflecting the Feynman fraction, not by shifting a compact momentum sum. -/
noncomputable section
open MeasureTheory Set intervalIntegral
namespace SAQG.Full.Dynamics

def windingPairWeight (a b t z u : ℝ) : ℝ :=
  Real.exp (-t*(mixedWindingMass a b u+u*(1-u)*z))

theorem winding_pair_reflect (a b t z u : ℝ) :
    windingPairWeight b a t z (1-u) = windingPairWeight a b t z u := by
  unfold windingPairWeight mixedWindingMass
  congr 1
  ring

theorem winding_pair_twist_phase (a b t z θ : ℝ) (n : ℤ) :
    let B := (n:ℝ)*(2*Real.pi)
    (∫ u in (0:ℝ)..1, windingPairWeight a b t z u * Real.cos (θ+B*u))
    + (∫ u in (0:ℝ)..1, windingPairWeight b a t z u * Real.cos (θ+B*u))
    = 2*Real.cos θ*(∫ u in (0:ℝ)..1, windingPairWeight a b t z u * Real.cos (B*u)) := by
  intro B
  have r := intervalIntegral.integral_comp_sub_left
    (a:= (0:ℝ)) (b:=1)
    (fun u => windingPairWeight b a t z u * Real.cos (θ+B*u)) 1
  simp only [sub_self, sub_zero] at r
  rw [← r]
  have e (u : ℝ) : Real.cos (θ+B*(1-u)) = Real.cos (θ-B*u) := by
    rw [show θ+B*(1-u)=θ-B*u+(n:ℝ)*(2*Real.pi) by unfold B; ring,
      Real.cos_add_int_mul_two_pi]
  simp_rw [winding_pair_reflect, e]
  have h₁ : Continuous (fun u => windingPairWeight a b t z u * Real.cos (θ+B*u)) := by
    unfold windingPairWeight mixedWindingMass; fun_prop
  have h₂ : Continuous (fun u => windingPairWeight a b t z u * Real.cos (θ-B*u)) := by
    unfold windingPairWeight mixedWindingMass; fun_prop
  rw [← intervalIntegral.integral_add (h₁.intervalIntegrable 0 1) (h₂.intervalIntegrable 0 1),
      ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [Real.cos_add, Real.cos_sub]
  ring

theorem rigid_winding_null_vanishes (a t : ℝ) (n : ℤ) (hn : n ≠ 0) :
    (∫ u in (0:ℝ)..1, windingPairWeight a a t 0 u *
      Real.cos ((n:ℝ)*(2*Real.pi)*u)) = 0 := by
  simpa [windingPairWeight] using actual_winding_mass_filter a a t n hn

#print axioms winding_pair_twist_phase
#print axioms rigid_winding_null_vanishes
end SAQG.Full.Dynamics
