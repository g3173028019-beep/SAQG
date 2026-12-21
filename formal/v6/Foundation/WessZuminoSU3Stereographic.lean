import Foundation.WessZuminoSU3PoleSection

/-! Exact real stereographic coordinates on the actual last-column
unit sphere. The pole is the genuine SU(3) identity column, not a
proxy sphere. The inverse exists on all of real five-space. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

abbrev Real5 := Fin 5 → ℝ

def su3Latitude (v : SU3Column) : ℝ := (v 2).re

def su3Horizontal5 (v : SU3Column) : Real5 :=
  ![(v 0).re,(v 0).im,(v 1).re,(v 1).im,(v 2).im]

def su3Assemble5 (p : Real5) (r : ℝ) : SU3Column :=
  ![⟨p 0,p 1⟩,⟨p 2,p 3⟩,⟨r,p 4⟩]

def su3Pythagorean5 (p : Real5) : ℝ :=
  (p 0)^2+(p 1)^2+(p 2)^2+(p 3)^2+(p 4)^2

theorem su3Assemble5_horizontal (p : Real5) (r : ℝ) :
    su3Horizontal5 (su3Assemble5 p r) = p := by
  funext i
  fin_cases i <;> rfl

theorem su3Assemble5_latitude (p : Real5) (r : ℝ) :
    su3Latitude (su3Assemble5 p r) = r := rfl

theorem su3Assemble5_recover (v : SU3Column) :
    su3Assemble5 (su3Horizontal5 v) (su3Latitude v) = v := by
  funext i
  fin_cases i <;> rfl

theorem su3Sphere_pythagorean (v : SU3Column) :
    IsSU3UnitColumn v ↔ su3Pythagorean5 (su3Horizontal5 v)+(su3Latitude v)^2 = 1 := by
  unfold IsSU3UnitColumn
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change (v 0).re*(v 0).re+(v 0).im*(v 0).im+((v 1).re*(v 1).re+(v 1).im*(v 1).im)+
      ((v 2).re*(v 2).re+(v 2).im*(v 2).im) = 1 ↔
    (v 0).re^2+(v 0).im^2+(v 1).re^2+(v 1).im^2+(v 2).im^2+(v 2).re^2 = 1
  constructor <;> intro h <;> linear_combination h

theorem su3Pythagorean5_nonneg (p : Real5) : 0 ≤ su3Pythagorean5 p := by
  unfold su3Pythagorean5
  positivity

theorem su3Pythagorean5_smul (r : ℝ) (p : Real5) :
    su3Pythagorean5 (r • p) = r^2*su3Pythagorean5 p := by
  simp only [su3Pythagorean5,Pi.smul_apply,smul_eq_mul]
  ring

theorem su3Latitude_lt_one (v : SU3Column) (hV : IsSU3UnitColumn v) (hp : v ∈ su3PoleOpen) :
    su3Latitude v < 1 := by
  have h := (su3Sphere_pythagorean v).mp hV
  have ha := su3Pythagorean5_nonneg (su3Horizontal5 v)
  have hre : su3Latitude v ≤ 1 := by nlinarith
  refine lt_of_le_of_ne hre ?_
  intro h1
  rw [h1] at h
  have hh : (v 2).im = 0 := by
    change (v 0).re^2+(v 0).im^2+(v 1).re^2+(v 1).im^2+(v 2).im^2+1^2 = 1 at h
    have hsq : (v 2).im^2 = 0 := by
      nlinarith [sq_nonneg (v 0).re,sq_nonneg (v 0).im,sq_nonneg (v 1).re,sq_nonneg (v 1).im,
        sq_nonneg (v 2).im]
    rcases mul_eq_zero.mp (by simpa only [pow_two] using hsq : (v 2).im*(v 2).im = 0) with h | h
    · exact h
    · exact h
  exact hp (Complex.ext h1 hh)

noncomputable def su3Stereo (v : SU3Column) : Real5 :=
  (1-su3Latitude v)⁻¹ • su3Horizontal5 v

noncomputable def su3StereoInv (p : Real5) : SU3Column :=
  let s := su3Pythagorean5 p
  su3Assemble5 ((2/(1+s)) • p) ((s-1)/(1+s))

theorem su3StereoInv_unit (p : Real5) :
    IsSU3UnitColumn (su3StereoInv p) := by
  let s := su3Pythagorean5 p
  have h : 0 < 1+s := by linarith [su3Pythagorean5_nonneg p]
  apply (su3Sphere_pythagorean _).mpr
  rw [su3StereoInv,su3Assemble5_horizontal,su3Assemble5_latitude,su3Pythagorean5_smul]
  change (2/(1+s))^2*s + ((s-1)/(1+s))^2 = 1
  field_simp
  ring

theorem su3StereoInv_latitude_lt (p : Real5) : su3Latitude (su3StereoInv p) < 1 := by
  let s := su3Pythagorean5 p
  have h : 0 < 1+s := by linarith [su3Pythagorean5_nonneg p]
  change (s-1)/(1+s) < 1
  apply (div_lt_iff₀ h).2
  linarith

theorem su3StereoInv_mem_pole (p : Real5) : su3StereoInv p ∈ su3PoleOpen := by
  intro h
  have hh : su3Latitude (su3StereoInv p) = 1 := by simp [su3Latitude,h]
  exact (su3StereoInv_latitude_lt p).ne hh

theorem su3Stereo_inv (p : Real5) : su3Stereo (su3StereoInv p) = p := by
  let s := su3Pythagorean5 p
  have h : 0 < 1+s := by linarith [su3Pythagorean5_nonneg p]
  have hc : (1-((s-1)/(1+s)))⁻¹*(2/(1+s)) = 1 := by
    have hh : 1-((s-1)/(1+s)) = 2/(1+s) := by
      field_simp
      ring
    rw [hh,inv_mul_cancel₀]
    positivity
  rw [su3Stereo,su3StereoInv,su3Assemble5_latitude,su3Assemble5_horizontal]
  change (1-((s-1)/(1+s)))⁻¹ • ((2/(1+s)) • p) = p
  rw [smul_smul,hc,one_smul]

theorem su3StereoInv_stereo (v : SU3Column) (hV : IsSU3UnitColumn v) (hp : v ∈ su3PoleOpen) :
    su3StereoInv (su3Stereo v) = v := by
  let r := su3Latitude v
  let s := su3Pythagorean5 (su3Stereo v)
  have hr : 0 < 1-r := sub_pos.mpr (su3Latitude_lt_one v hV hp)
  have hs0 : 0 < 1+s := by linarith [su3Pythagorean5_nonneg (su3Stereo v)]
  have hs1 : su3Pythagorean5 (su3Horizontal5 v) = 1-r^2 := by
    have h := (su3Sphere_pythagorean v).mp hV
    linarith
  have hs2 : s = ((1-r)⁻¹)^2*(1-r^2) := by
    change su3Pythagorean5 ((1-r)⁻¹ • su3Horizontal5 v) = _
    rw [su3Pythagorean5_smul,hs1]
  have hrel : (1-r)*(1+s) = 2 := by
    rw [hs2]
    field_simp
    ring
  have hscale : (2/(1+s))*(1-r)⁻¹ = 1 := by
    rw [← hrel,mul_div_cancel_right₀ _ hs0.ne',mul_inv_cancel₀ hr.ne']
  have hlat : (s-1)/(1+s) = r := by
    apply (div_eq_iff hs0.ne').2
    linear_combination hrel
  change su3Assemble5 ((2/(1+s)) • ((1-r)⁻¹ • su3Horizontal5 v)) ((s-1)/(1+s)) = v
  rw [smul_smul,hscale,one_smul,hlat]
  exact su3Assemble5_recover v

theorem su3StereoInv_zero : su3StereoInv (0 : Real5) = -su3North := by
  funext i
  fin_cases i <;> norm_num [su3StereoInv,su3Pythagorean5,su3Assemble5,su3North]
  all_goals apply Complex.ext <;> norm_num

end SAQG.Foundation.WessZumino
