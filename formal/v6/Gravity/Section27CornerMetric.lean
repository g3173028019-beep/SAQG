import Gravity.Section27CornerSeam
import Gravity.Section27Specimen

/-! Genuine transition and metric comparison away from the rounded vertex.
The explicit smooth inverse branches cross the two flat physical seams.
The angular differential of the actual coordinate map doubles, hence
the angle-π conic overlap metric equals the original flat line element. -/
noncomputable section
set_option autoImplicit false
open Topology Set
namespace SAQG.Full.Gravity.ProductScreen

def cornerRad (z : ℝ×ℝ) : ℝ := Real.sqrt (cornerNormSq z)

def cornerInvRight (Z : ℝ×ℝ) : ℝ×ℝ :=
  let x := Real.sqrt ((cornerRad Z+Z.1)/2)
  (x,Z.2/(2*x))

def cornerInvTop (Z : ℝ×ℝ) : ℝ×ℝ :=
  let y := Real.sqrt ((cornerRad Z-Z.1)/2)
  (Z.2/(2*y),y)

theorem actual_unfolded_square_rad (z : ℝ×ℝ) :
    cornerRad (unfoldedCornerSquare z)=cornerNormSq z := by
  have e : cornerNormSq (unfoldedCornerSquare z)=(cornerNormSq z)^2 := by
    simp [cornerNormSq,unfoldedCornerSquare] <;> ring
  rw [cornerRad,e]
  exact Real.sqrt_sq (show 0≤cornerNormSq z from add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem right_inverse_pivot (z : ℝ×ℝ) (hz : 0<z.1) :
    Real.sqrt ((cornerRad (unfoldedCornerSquare z)+(unfoldedCornerSquare z).1)/2)=z.1 := by
  rw [actual_unfolded_square_rad]
  have h : (cornerNormSq z+(unfoldedCornerSquare z).1)/2=z.1^2 := by
    simp [cornerNormSq,unfoldedCornerSquare] <;> ring
  rw [h,Real.sqrt_sq hz.le]

private theorem top_inverse_pivot (z : ℝ×ℝ) (hz : 0<z.2) :
    Real.sqrt ((cornerRad (unfoldedCornerSquare z)-(unfoldedCornerSquare z).1)/2)=z.2 := by
  rw [actual_unfolded_square_rad]
  have h : (cornerNormSq z-(unfoldedCornerSquare z).1)/2=z.2^2 := by
    simp [cornerNormSq,unfoldedCornerSquare] <;> ring
  rw [h,Real.sqrt_sq hz.le]

theorem actual_corner_right_inverse (z : ℝ×ℝ) (hz : 0<z.1) :
    cornerInvRight (unfoldedCornerSquare z)=z := by
  unfold cornerInvRight
  rw [right_inverse_pivot z hz]
  change (z.1, 2*z.1*z.2/(2*z.1))=z
  apply Prod.ext
  · rfl
  · change 2*z.1*z.2/(2*z.1)=z.2
    field_simp [hz.ne']

theorem actual_corner_top_inverse (z : ℝ×ℝ) (hz : 0<z.2) :
    cornerInvTop (unfoldedCornerSquare z)=z := by
  unfold cornerInvTop
  rw [top_inverse_pivot z hz]
  change (2*z.1*z.2/(2*z.2), z.2)=z
  apply Prod.ext
  · change 2*z.1*z.2/(2*z.2)=z.1
    field_simp [hz.ne']
  · rfl

private theorem cornerNormSq_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cornerNormSq :=
  (contDiff_fst.pow 2).add (contDiff_snd.pow 2)

theorem actual_corner_right_inverse_smooth (z : ℝ×ℝ) (hz : 0<z.1) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cornerInvRight (unfoldedCornerSquare z) := by
  let Z := unfoldedCornerSquare z
  have hR : cornerNormSq Z≠0 := by
    have hSq := actual_unfolded_square_rad z
    change Real.sqrt (cornerNormSq Z)=z.1^2+z.2^2 at hSq
    intro h
    rw [h,Real.sqrt_zero] at hSq
    nlinarith only [hSq,sq_pos_of_pos hz,sq_nonneg z.2]
  have h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cornerRad Z :=
    cornerNormSq_smooth.contDiffAt.sqrt hR
  have hh := (h.add contDiff_fst.contDiffAt).div_const 2
  have hp : 0< (cornerRad Z+Z.1)/2 := by
    have hl := right_inverse_pivot z hz
    by_contra hn
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hn)] at hl
    linarith
  have hc := hh.sqrt hp.ne'
  have hden : 2*Real.sqrt ((cornerRad Z+Z.1)/2)≠0 := by positivity
  exact hc.prodMk (contDiff_snd.contDiffAt.div (contDiffAt_const.mul hc) hden)

theorem actual_corner_top_inverse_smooth (z : ℝ×ℝ) (hz : 0<z.2) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cornerInvTop (unfoldedCornerSquare z) := by
  let Z := unfoldedCornerSquare z
  have hR : cornerNormSq Z≠0 := by
    have hSq := actual_unfolded_square_rad z
    change Real.sqrt (cornerNormSq Z)=z.1^2+z.2^2 at hSq
    intro h
    rw [h,Real.sqrt_zero] at hSq
    nlinarith only [hSq,sq_nonneg z.1,sq_pos_of_pos hz]
  have h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cornerRad Z :=
    cornerNormSq_smooth.contDiffAt.sqrt hR
  have hh := (h.sub contDiff_fst.contDiffAt).div_const 2
  have hp : 0< (cornerRad Z-Z.1)/2 := by
    have hl := top_inverse_pivot z hz
    by_contra hn
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hn)] at hl
    linarith
  have hc := hh.sqrt hp.ne'
  have hden : 2*Real.sqrt ((cornerRad Z-Z.1)/2)≠0 := by positivity
  exact (contDiff_snd.contDiffAt.div (contDiffAt_const.mul hc) hden).prodMk hc

def cornerSquareVelocity (z v : ℝ×ℝ) : ℝ×ℝ :=
  (2*z.1*v.1-2*z.2*v.2,2*(v.1*z.2+z.1*v.2))

def flatCornerLine (z v : ℝ×ℝ) (τ : ℝ) : ℝ×ℝ :=
  (z.1+τ*v.1,z.2+τ*v.2)

theorem actual_corner_square_velocity (z v : ℝ×ℝ) :
    HasDerivAt (fun t=>(unfoldedCornerSquare (flatCornerLine z v t)).1)
      (cornerSquareVelocity z v).1 0 ∧
    HasDerivAt (fun t=>(unfoldedCornerSquare (flatCornerLine z v t)).2)
      (cornerSquareVelocity z v).2 0 := by
  have hx := ((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add z.1
  have hy := ((hasDerivAt_id (0:ℝ)).mul_const v.2).const_add z.2
  constructor
  · have h := (hx.pow 2).sub (hy.pow 2)
    convert h using 1
    · funext t
      simp [unfoldedCornerSquare,flatCornerLine] <;> ring
    · simp [cornerSquareVelocity] <;> ring
  · have h := (hx.mul hy).const_mul 2
    convert h using 1
    · funext t
      simp [unfoldedCornerSquare,flatCornerLine] <;> ring
    · simp [cornerSquareVelocity] <;> ring

def angularForm (z v : ℝ×ℝ) : ℝ :=
  (z.1*v.2-z.2*v.1)/cornerNormSq z

def radialForm (z v : ℝ×ℝ) : ℝ :=
  (z.1*v.1+z.2*v.2)/cornerRad z

theorem actual_corner_radial_velocity (z v : ℝ×ℝ) (hz : 0<cornerNormSq z) :
    HasDerivAt (fun t=>cornerRad (flatCornerLine z v t)) (radialForm z v) 0 := by
  have hx := ((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add z.1
  have hy := ((hasDerivAt_id (0:ℝ)).mul_const v.2).const_add z.2
  have h := (hx.pow 2).add (hy.pow 2)
  have h0 : cornerNormSq (flatCornerLine z v 0)≠0 := by simpa [flatCornerLine] using hz.ne'
  have hh := h.sqrt h0
  convert hh using 1 <;> simp [cornerRad,cornerNormSq,flatCornerLine,radialForm] <;>
    field_simp [Real.sqrt_pos.mpr hz |>.ne'] <;> ring

theorem actual_corner_angular_form_doubles (z v : ℝ×ℝ) (hz : 0<cornerNormSq z) :
    angularForm (unfoldedCornerSquare z) (cornerSquareVelocity z v)=2*angularForm z v := by
  have hnorm : cornerNormSq (unfoldedCornerSquare z)=(cornerNormSq z)^2 := by
    simp [cornerNormSq,unfoldedCornerSquare] <;> ring
  unfold angularForm
  rw [hnorm]
  field_simp [hz.ne']
  simp [unfoldedCornerSquare,cornerSquareVelocity,cornerNormSq]
  ring

theorem actual_rounded_corner_overlap_with_flat_metric
    (W : Profile) (z v : ℝ×ℝ) (ρ : ℝ) (hz : 0<cornerNormSq z) (hr : W.b≤ρ)
    (hMatch : cornerRad z=ρ+coreMoment W.w W.b) :
    radialForm z v^2+
      (coreRadius W.w (1/2) ρ)^2*
        (angularForm (unfoldedCornerSquare z) (cornerSquareVelocity z v))^2=cornerNormSq v := by
  have hS := (core_missing_angle_and_equal_radius W (1/2) ρ (by norm_num) hr).2.1
  have hS' : coreRadius W.w (1/2) ρ=cornerRad z/2 := by
    rw [hMatch]
    convert hS using 1 <;> ring
  have hRad : (cornerRad z)^2=cornerNormSq z := Real.sq_sqrt hz.le
  have hRn : cornerRad z≠0 := (Real.sqrt_pos.mpr hz).ne'
  rw [hS',actual_corner_angular_form_doubles z v hz]
  simp only [radialForm,angularForm,div_pow,mul_pow,hRad]
  field_simp [hz.ne']
  simp [cornerNormSq] <;> ring

#print axioms actual_corner_right_inverse
#print axioms actual_corner_top_inverse
#print axioms actual_corner_right_inverse_smooth
#print axioms actual_corner_top_inverse_smooth
#print axioms actual_corner_square_velocity
#print axioms actual_corner_radial_velocity
#print axioms actual_corner_angular_form_doubles
#print axioms actual_rounded_corner_overlap_with_flat_metric
end SAQG.Full.Gravity.ProductScreen
