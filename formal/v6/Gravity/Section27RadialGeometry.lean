import Mathlib.Analysis.Calculus.Deriv.Pow
import Gravity.Section27Core
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FinCases

/-! RECOVERY DRAFT. Reconstructed true polar metric/curvature and
curvature-density core interface; no byte identity or new check claimed. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen

def radialMetric (S : ℝ→ℝ) (ρ : ℝ) (i j : Fin 2) : ℝ :=
  if i=j then if i=0 then 1 else (S ρ)^2 else 0

def radialMetricInv (S : ℝ→ℝ) (ρ : ℝ) (i j : Fin 2) : ℝ :=
  if i=j then if i=0 then 1 else ((S ρ)^2)⁻¹ else 0

def polarPartial (f : ℝ→ℝ) (ρ : ℝ) (i : Fin 2) : ℝ :=
  if i=0 then deriv f ρ else 0

def radialGammaFromMetric (S : ℝ→ℝ) (ρ : ℝ) (k i j : Fin 2) : ℝ :=
  (1/2:ℝ)*∑ l, radialMetricInv S ρ k l *
    (polarPartial (fun r=>radialMetric S r l j) ρ i+
      polarPartial (fun r=>radialMetric S r l i) ρ j-
      polarPartial (fun r=>radialMetric S r i j) ρ l)

def radialGamma (S : ℝ→ℝ) (ρ : ℝ) (k i j : Fin 2) : ℝ :=
  if k=0 ∧ i=1 ∧ j=1 then -S ρ*deriv S ρ
  else if k=1 ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) then deriv S ρ/S ρ
  else 0

private theorem fin2_cases : ∀ i : Fin 2, i=0 ∨ i=1 := by decide

theorem actual_polar_inverse (S : ℝ→ℝ) (ρ : ℝ) (hs : S ρ≠0) (i j : Fin 2) :
    ∑ k, radialMetric S ρ i k*radialMetricInv S ρ k j=if i=j then 1 else 0 := by
  rcases fin2_cases i with rfl|rfl <;> rcases fin2_cases j with rfl|rfl <;>
    simp [radialMetric,radialMetricInv,Fin.sum_univ_two,pow_ne_zero _ hs]

theorem actual_polar_connection (S : ℝ→ℝ) (ρ : ℝ)
    (hS : DifferentiableAt ℝ S ρ) (hs : S ρ≠0) (k i j : Fin 2) :
    radialGammaFromMetric S ρ k i j=radialGamma S ρ k i j := by
  have hd : deriv (fun r=>S r^2) ρ=2*S ρ*deriv S ρ := by
    simpa using (hS.hasDerivAt.fun_pow 2).deriv
  rcases fin2_cases k with rfl|rfl <;>
    rcases fin2_cases i with rfl|rfl <;> rcases fin2_cases j with rfl|rfl <;>
    simp [radialGammaFromMetric,radialGamma,radialMetric,radialMetricInv,
      polarPartial,Fin.sum_univ_two,hd] <;> field_simp [hs] <;> ring

def radialRicci (S : ℝ→ℝ) (ρ : ℝ) (i j : Fin 2) : ℝ :=
  (∑ k, (polarPartial (fun r=>radialGamma S r k i j) ρ k -
    polarPartial (fun r=>radialGamma S r k i k) ρ j)) +
  ∑ k, ∑ l, (radialGamma S ρ k k l*radialGamma S ρ l i j -
    radialGamma S ρ k j l*radialGamma S ρ l k i)

def radialGaussian (S : ℝ→ℝ) (ρ : ℝ) : ℝ :=
  -deriv (deriv S) ρ/S ρ

theorem actual_polar_ricci (S : ℝ→ℝ) (ρ : ℝ) (hS : ContDiff ℝ 2 S) (hs : S ρ≠0)
    (i j : Fin 2) : radialRicci S ρ i j=radialGaussian S ρ*radialMetric S ρ i j := by
  have hd := (hS.differentiable (by decide) ρ).hasDerivAt
  have hd' := ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) S from hS)).2.2.differentiable
    (by decide) ρ).hasDerivAt
  have hq : deriv (fun r=>deriv S r/S r) ρ=
      (deriv (deriv S) ρ*S ρ-deriv S ρ*deriv S ρ)/(S ρ)^2 :=
    (hd'.div hd hs).deriv
  have hm : deriv (fun r=>-S r*deriv S r) ρ=
      -deriv S ρ*deriv S ρ-S ρ*deriv (deriv S) ρ := by
    have hh := (hd.neg.fun_mul hd').deriv
    convert hh using 1 <;> simp only [Pi.neg_apply] <;> ring
  have hm' : deriv (fun r=>S r*deriv S r) ρ=
      deriv S ρ*deriv S ρ+S ρ*deriv (deriv S) ρ :=
    (HasDerivAt.fun_mul hd hd').deriv
  have hq' : deriv (fun r=>deriv S r*(S r)⁻¹) ρ=
      (deriv (deriv S) ρ*S ρ-deriv S ρ*deriv S ρ)/(S ρ)^2 := by
    simpa only [div_eq_mul_inv] using hq
  rcases fin2_cases i with rfl|rfl <;> rcases fin2_cases j with rfl|rfl <;>
    simp [radialRicci,radialGamma,radialGaussian,radialMetric,polarPartial,
      Fin.sum_univ_two,hq,hm,hq',hm'] <;> field_simp [hs] <;> ring

theorem actual_core_gaussian_density (W : Profile) (c ρ : ℝ)
    (hc : 0≤c) (hc1 : c<1) (hρ : 0<ρ) :
    radialGaussian (coreRadius W.w c) ρ*coreRadius W.w c ρ=c*W.w ρ := by
  have hs := (core_positive_radius W c ρ hc hc1 hρ).ne'
  unfold radialGaussian
  rw [core_curvature_times_radius W c ρ,div_mul_cancel₀ _ hs]

theorem actual_core_radial_deficit (W : Profile) (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    (∫ ρ in (0:ℝ)..W.b, ∫ _φ in (0:ℝ)..(2*Real.pi),
      radialGaussian (coreRadius W.w c) ρ*coreRadius W.w c ρ)=2*Real.pi*c := by
  have hb : 0≤W.b := W.apos.le.trans W.hab
  calc
    _ = ∫ ρ in (0:ℝ)..W.b, (2*Real.pi*c)*W.w ρ := by
      apply intervalIntegral.integral_congr
      intro ρ hρ
      rw [uIcc_of_le hb] at hρ
      change (∫ _φ in (0:ℝ)..(2*Real.pi),
        radialGaussian (coreRadius W.w c) ρ*coreRadius W.w c ρ)=(2*Real.pi*c)*W.w ρ
      rcases hρ.1.eq_or_lt with h0|h0
      · subst ρ
        rw [core_exact_centre W c 0 le_rfl W.apos.le,
          W.quiet_before 0 W.apos.le,mul_zero,mul_zero,intervalIntegral.integral_zero]
      · rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,
          actual_core_gaussian_density W c ρ hc hc1 h0]
        ring
    _ = _ := by rw [intervalIntegral.integral_const_mul,←coreArea,W.unit,mul_one]

#print axioms actual_polar_inverse
#print axioms actual_polar_connection
#print axioms actual_polar_ricci
#print axioms actual_core_gaussian_density
#print axioms actual_core_radial_deficit
end SAQG.Full.Gravity.ProductScreen
