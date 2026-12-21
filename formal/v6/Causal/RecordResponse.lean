import Causal.Response
import Dynamics.Spectral

/-! §16.4: a positive collective record weight, local causal energies and
the continuum domain split. No global PDE construction assumed. -/
namespace SAQG.Causal
open MeasureTheory
open scoped ENNReal
noncomputable section

def sharedGap (θ x y : ℝ) : ℝ := (1-θ)*x+θ*y

theorem shared_gap_pos (θ x y : ℝ) (hlo : 0≤θ) (hhi : θ≤1) (hx : 0<x) (hy : 0<y) :
    0 < sharedGap θ x y := by
  unfold sharedGap
  by_cases ht : θ=0
  · simpa [ht] using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hhi) hx.le)
        (mul_pos (lt_of_le_of_ne hlo (Ne.symm ht)) hy)

theorem shared_gap_in_spectral_range (θ x y L U : ℝ) (hlo : 0≤θ) (hhi : θ≤1)
    (hLx : L≤x) (hLy : L≤y) (hxU : x≤U) (hyU : y≤U) :
    L ≤ sharedGap θ x y ∧ sharedGap θ x y ≤ U := by
  have h₁ := mul_le_mul_of_nonneg_left hLx (sub_nonneg.mpr hhi)
  have h₂ := mul_le_mul_of_nonneg_left hLy hlo
  have h₃ := mul_le_mul_of_nonneg_left hxU (sub_nonneg.mpr hhi)
  have h₄ := mul_le_mul_of_nonneg_left hyU hlo
  unfold sharedGap
  constructor <;> nlinarith

open SAQG.Full.Dynamics in
/-- Both legs belong to the same normalized dressed support. The individual
weights are products of two projections, not independent populations. -/
theorem record_tensor_weights (S : Support ℝ) :
    total S.levels (fun i => total S.levels (fun j => i.weight*j.weight)) = 1 := by
  have scale (L : List (Level ℝ)) (c : ℝ) :
      total L (fun j => c*j.weight)=c*total L Level.weight := by
    induction L with
    | nil => simp [total]
    | cons i L ih => simp [total,ih,mul_add]
  have h (i : Level ℝ) : total S.levels (fun j => i.weight*j.weight) = i.weight := by
    rw [scale,S.normalized,mul_one]
  simpa only [h] using S.normalized

def recordEnergy (s z h y : ℝ) : ℝ := (z*y^2+s*(y-h)^2)/2
def heldDisplacement (s z h : ℝ) : ℝ := s*h/(s+z)

theorem held_record_minimum (s z h y : ℝ) (hs : 0<s) (hz : 0≤z) :
    recordEnergy s z h y - (s*z/(s+z))*h^2/2 =
      (s+z)*(y-heldDisplacement s z h)^2/2 := by
  have hd : 0<s+z := add_pos_of_pos_of_nonneg hs hz
  unfold recordEnergy heldDisplacement
  field_simp
  ring

theorem held_record_unique (s z h y : ℝ) (hs : 0<s) (hz : 0≤z) :
    recordEnergy s z h y = (s*z/(s+z))*h^2/2 ↔ y=heldDisplacement s z h := by
  rw [← sub_eq_zero, held_record_minimum s z h y hs hz]
  have hsum : 0<s+z := add_pos_of_pos_of_nonneg hs hz
  rw [div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff (by norm_num : (2:ℕ)≠0)]
  simp [hsum.ne', sub_eq_zero]

/-- The elementary local lightlike-flux inequality underlying the
realized wave equation. Not a theorem of global domain of dependence. -/
theorem record_local_flux (s y dt dn : ℝ) (hs : 0≤s) :
    |dt*dn| ≤ (dt^2+dn^2+s*y^2)/2 := by
  apply abs_le.mpr
  have h := mul_nonneg hs (sq_nonneg y)
  constructor <;> nlinarith [sq_nonneg (dt+dn),sq_nonneg (dt-dn)]

/-- The square-weighted measure is ν=sμ. With infinite first spectral
moment a nonzero constant mode cannot belong to the relative L² domain,
so the coefficient of the common displacement is unique. -/
theorem weighted_split_unique {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (infinite : ν Set.univ=⊤) {Y r₁ r₂ : α→ℝ} (h₁ h₂ : ℝ)
    (m₁ : MemLp r₁ 2 ν) (m₂ : MemLp r₂ 2 ν)
    (e₁ : Y=ᵐ[ν] fun k => h₁+r₁ k) (e₂ : Y=ᵐ[ν] fun k => h₂+r₂ k) :
    h₁=h₂ := by
  have m : MemLp (fun _ : α => h₁-h₂) 2 ν := by
    apply (m₂.sub m₁).ae_eq
    filter_upwards [e₁,e₂] with k e₁' e₂'
    change r₂ k-r₁ k=h₁-h₂
    linarith
  have t := (memLp_const_iff (p:=2) (by simp : (2:ℝ≥0∞) ≠ ⊤)).1 m
  simpa [infinite, sub_eq_zero] using t

#print axioms record_tensor_weights
#print axioms held_record_unique
#print axioms record_local_flux
#print axioms weighted_split_unique
end
end SAQG.Causal
