import Quantum.CompactEuler
import Gravity.QuietMaterialReference
import Mathlib.Tactic.LinearCombination

/-! Actual equatorial rank witnesses for §9. The common meridian and compact
exponentials are imported unchanged. The assembled spatial response uses the
native covariant normal-row formulas as specified in the manuscript; no
time-dependent extension, nine-normal theorem, or twelve-row mark theorem. -/
open Set Filter Matrix
open scoped Topology BigOperators Matrix ComplexConjugate
namespace SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Quantum.CompactReference

noncomputable section
set_option maxHeartbeats 500000

section Meridian

theorem equator_values (S0 d : ℝ) :
    S S0 0=S0 ∧ B₁ S0 d 0=0 ∧ f₁ S0 d 0=0 ∧ Z₁ S0 d 0=1 := by
  norm_num [S,B₁,f₁,Z₁,S₁]

theorem equator_positive_radius (S0 d : ℝ) (h : 0 < S0^2-d^2) :
    0 < B S0 d 0 := by simpa [B,S] using Real.sqrt_pos.2 h

theorem actual_B₁_slope (S0 d : ℝ) (hS : S0 ≠ 0) (h : 0 < S0^2-d^2) :
    HasDerivAt (B₁ S0 d) (-1/(2*B S0 d 0)) 0 := by
  have hB0 := equator_positive_radius S0 d h
  have hB := B_hasDeriv S0 d 0 (by simpa [S] using h)
  have hD : HasDerivAt (S₁ S0) (-1/(2*S0)) 0 := by
    have hh := (((hasDerivAt_id (0:ℝ)).const_mul 2).fun_neg).div_const (4*S0)
    convert hh using 1
    · exact funext fun x => by simp [S₁]
    · field_simp
      ring
  have hh := ((S_hasDeriv S0 0).mul hD).div hB hB0.ne'
  change HasDerivAt (B₁ S0 d) _ _ at hh
  convert hh using 1
  simp only [S,S₁,Pi.mul_apply,zero_pow (by decide : 2≠0),zero_div,sub_zero,mul_zero,
    neg_zero,(equator_values S0 d).2.1,zero_add]
  field_simp [hS,hB0.ne']

theorem actual_f₁_slope (S0 d : ℝ) (hS : S0 ≠ 0) (hd : d ≠ 0) (h : 0 < S0^2-d^2) :
    HasDerivAt (f₁ S0 d) (-1/(2*d)) 0 := by
  have hB0 := equator_positive_radius S0 d h
  have hh := ((B_hasDeriv S0 d 0 (by simpa [S] using h)).mul
    (actual_B₁_slope S0 d hS h)).div_const d
  change HasDerivAt (f₁ S0 d) _ _ at hh
  convert hh using 1
  simp only [(equator_values S0 d).2.1,mul_zero,zero_add]
  field_simp [hd,hB0.ne']

theorem actual_Z₁_slope (S0 d : ℝ) (hS : S0 ≠ 0) (hd : d ≠ 0) (h : 0 < S0^2-d^2) :
    HasDerivAt (Z₁ S0 d) 0 0 := by
  have hB := (actual_B₁_slope S0 d hS h).pow 2
  have hf := (actual_f₁_slope S0 d hS hd h).pow 2
  have hn := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub hB).sub hf
  have hpos : (1-(B₁ S0 d 0)^2-(f₁ S0 d 0)^2) ≠ 0 := by
    norm_num [(equator_values S0 d).2.1,(equator_values S0 d).2.2.1]
  unfold Z₁
  simpa only [Pi.pow_apply,Pi.sub_apply,(equator_values S0 d).2.1,(equator_values S0 d).2.2.1,
    show (2:ℕ)-1=1 by decide,pow_one,zero_pow (by decide : 2≠0),mul_zero,zero_mul,
    add_zero,sub_zero,zero_div] using hn.sqrt hpos

/-- Actual derivatives of the same profiles as QuietMaterialReference, not
independent input jets. The Z branch uses the imported square-root integral. -/
theorem actual_equatorial_second_forms (S0 d : ℝ) (hS : S0 ≠ 0) (hd : d ≠ 0)
    (h : 0 < S0^2-d^2) :
    HasDerivAt (deriv (B S0 d)) (-1/(2*B S0 d 0)) 0 ∧
      HasDerivAt (deriv (f S0 d)) (-1/(2*d)) 0 ∧
      HasDerivAt (deriv (Z S0 d)) 0 0 := by
  obtain ⟨R,hR,ht⟩ := meridian_tube_exists S0 d h
  have hn : Ioo (-R) R ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith) hR
  refine ⟨(actual_B₁_slope S0 d hS h).congr_of_eventuallyEq ?_,
    (actual_f₁_slope S0 d hS hd h).congr_of_eventuallyEq ?_,
    (actual_Z₁_slope S0 d hS hd h).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hn] with x hx using (B_hasDeriv S0 d x (ht x hx).1).deriv
  · filter_upwards [hn] with x hx using (f_hasDeriv S0 d x (ht x hx).1 hd).deriv
  · filter_upwards [hn] with x hx using (Z_hasDeriv S0 d R x hx hR fun u hu => (ht u hu).1).deriv

def normalMeridianZ (S0 d db df x : ℝ) : ℝ :=
  -(B₁ S0 d x*db+f₁ S0 d x*df)/Z₁ S0 d x

/-- Two genuine local meridian normal directions: their third component is
solved from B′δB+f′δf+Z′δZ=0 rather than imposed independently. -/
theorem normal_meridian_extension (S0 d db df : ℝ) (hS : S0 ≠ 0) (hd : d ≠ 0)
    (h : 0 < S0^2-d^2) :
    (∀ᶠ x in 𝓝 (0:ℝ),
      B₁ S0 d x*db+f₁ S0 d x*df+Z₁ S0 d x*normalMeridianZ S0 d db df x=0) ∧
      HasDerivAt (normalMeridianZ S0 d db df)
        ((db/B S0 d 0+df/d)/2) 0 := by
  have hZ := actual_Z₁_slope S0 d hS hd h
  have hZ0 := (equator_values S0 d).2.2.2
  have hB := actual_B₁_slope S0 d hS h
  have hf := actual_f₁_slope S0 d hS hd h
  constructor
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < Z₁ S0 d x :=
      hZ.continuousAt.eventually (Ioi_mem_nhds (by rw [hZ0]; norm_num))
    filter_upwards [hp] with x hx
    unfold normalMeridianZ
    field_simp [hx.ne']
    ring
  · have hg := (((hB.mul_const db).fun_add (hf.mul_const df)).fun_neg).div hZ
      (by rw [hZ0]; norm_num)
    change HasDerivAt (normalMeridianZ S0 d db df) _ _ at hg
    convert hg using 1
    simp [(equator_values S0 d).2.1,(equator_values S0 d).2.2.1,hZ0]
    ring

/-- Genuine variations of the local meridian xx square and angular yy square.
The compact angular radius d is unchanged by these two normal directions. -/
theorem native_meridian_metric_variations (S0 d db df : ℝ) (hS : S0 ≠ 0) (hd : d ≠ 0)
    (h : 0 < S0^2-d^2) :
    HasDerivAt (fun ε : ℝ => (Z₁ S0 d 0+ε*deriv (normalMeridianZ S0 d db df) 0)^2)
      (db/B S0 d 0+df/d) 0 ∧
    HasDerivAt (fun ε : ℝ => (B S0 d 0+ε*db)^2+d^2) (2*B S0 d 0*db) 0 := by
  obtain ⟨_,hN⟩ := normal_meridian_extension S0 d db df hS hd h
  constructor
  · have hh := (((hasDerivAt_id (0:ℝ)).mul_const
      (deriv (normalMeridianZ S0 d db df) 0)).const_add (Z₁ S0 d 0)).fun_pow 2
    have he : ∀ r : ℝ, 2*(r/2)=r := by intro r; ring
    simpa only [id,one_mul,zero_mul,add_zero,(equator_values S0 d).2.2.2,pow_one,
      show (2:ℕ)-1=1 by decide,Nat.cast_ofNat,hN.deriv,mul_one,he] using hh
  · have hh := ((((hasDerivAt_id (0:ℝ)).mul_const db).const_add (B S0 d 0)).fun_pow 2).add_const (d^2)
    simpa only [id,one_mul,zero_mul,add_zero,pow_one,show (2:ℕ)-1=1 by decide,Nat.cast_ofNat] using hh

theorem native_meridian_minor (S0 d : ℝ) (hd : 0 < d) (h : 0 < S0^2-d^2) :
    (!![1/B S0 d 0,1/d; 2*B S0 d 0,0] : Matrix (Fin 2) (Fin 2) ℝ).det =
      -(2*B S0 d 0/d) ∧
      (!![1/B S0 d 0,1/d; 2*B S0 d 0,0] : Matrix (Fin 2) (Fin 2) ℝ).det < 0 := by
  have hp := equator_positive_radius S0 d h
  have hh : (!![1/B S0 d 0,1/d; 2*B S0 d 0,0] : Matrix (Fin 2) (Fin 2) ℝ).det =
      -(2*B S0 d 0/d) := by simp [div_eq_mul_inv]; ring
  exact ⟨hh,hh ▸ neg_neg_of_pos (by positivity)⟩

end Meridian

section OffBlock

local notation "Complex.I" => Complex.I

def phase (y : ℝ) : ℂ := Complex.exp (((y/2:ℝ):ℂ)*Complex.I)
def ju (y : ℝ) : ℂ := Complex.I*c*phase y
def jv (y : ℝ) : ℂ := Complex.I*c*phase (-y)
def off (u v : ℂ) : M3 := !![0,0,u; 0,0,v; -conj u,-conj v,0]
def Rc (u v : ℂ) : M3 := off (Complex.I*u) (Complex.I*v)
def Rz (u v : ℂ) : M3 := off (Complex.I*u) (-Complex.I*v)
def Rx (u v : ℂ) : M3 := off (Complex.I*v) (Complex.I*u)
def bracket (X Y : M3) : M3 := X*Y-Y*X
def centralRate (κ : ℝ) : ℝ := 3/Real.sqrt (6*κ)

private theorem phase_conj (y : ℝ) : conj (phase y)=phase (-y) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp [neg_div,map_ofNat]

private theorem t3_phase (y : ℝ) : E t3 y=diagonal ![phase y,phase (-y),1] := by
  rw [t3,E_diagonal]
  congr 1
  funext i
  fin_cases i
  · change Complex.exp ((y:ℂ)*(Complex.I/2))=phase y
    unfold phase
    congr 1
    push_cast
    ring
  · change Complex.exp ((y:ℂ)*(-Complex.I/2))=phase (-y)
    unfold phase
    congr 1
    push_cast
    ring
  · simp

theorem actual_J_spinor (y : ℝ) : J y=off (ju y) (jv y) := by
  unfold J Ad
  rw [t3_phase,t3_phase]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [off,ju,jv,A,Matrix.diagonal_mul,Matrix.mul_diagonal,phase_conj,c]
    <;> ring

theorem spinor_equal_norms (y : ℝ) :
    Complex.normSq (ju y)=3/8 ∧ Complex.normSq (jv y)=3/8 := by
  have hc : ‖c‖^2=(3/8:ℝ) := by
    rw [c,Complex.norm_of_nonneg (Real.sqrt_nonneg (3/8:ℝ)),Real.sq_sqrt (by norm_num : (0:ℝ)≤3/8)]
  have he (q : ℝ) : ‖phase q‖=1 := Complex.norm_exp_ofReal_mul_I (q/2)
  have hh (q : ℝ) : Complex.normSq (Complex.I*c*phase q)=3/8 := by
    rw [← Complex.sq_norm,norm_mul,norm_mul,Complex.norm_I,he,one_mul,mul_one,hc]
  exact ⟨hh y,hh (-y)⟩

theorem off_pair (κ : ℝ) (u v p q : ℂ) :
    pair κ (off u v) (off p q)=2*κ*(u.re*p.re+u.im*p.im+v.re*q.re+v.im*q.im) := by
  simp [pair,off,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Complex.mul_re]
  ring

theorem test_Rc_off (u v : ℂ) : Off (Rc u v) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [Rc,off,lower] at *

theorem test_Rz_off (u v : ℂ) : Off (Rz u v) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [Rz,off,lower] at *

theorem test_Rc_normal (κ : ℝ) (u v : ℂ) : pair κ (off u v) (Rc u v)=0 := by
  rw [Rc,off_pair]
  simp [Complex.mul_re,Complex.mul_im]
  ring_nf
  simp

theorem test_Rz_normal (κ : ℝ) (u v : ℂ) : pair κ (off u v) (Rz u v)=0 := by
  rw [Rz,off_pair]
  simp [Complex.mul_re,Complex.mul_im]
  ring_nf
  simp

private theorem Rc_self (κ : ℝ) (u v : ℂ) :
    pair κ (Rc u v) (Rc u v)=2*κ*(Complex.normSq u+Complex.normSq v) := by
  rw [Rc,off_pair]
  simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring_nf
  simp

private theorem Rz_self (κ : ℝ) (u v : ℂ) :
    pair κ (Rz u v) (Rz u v)=2*κ*(Complex.normSq u+Complex.normSq v) := by
  rw [Rz,off_pair]
  simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring_nf
  simp

private theorem Rc_Rz (κ : ℝ) (u v : ℂ) :
    pair κ (Rc u v) (Rz u v)=2*κ*(Complex.normSq u-Complex.normSq v) := by
  rw [Rc,Rz,off_pair]
  simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring_nf
  simp

private theorem Rx_Rz (κ : ℝ) (u v : ℂ) : pair κ (Rx u v) (Rz u v)=0 := by
  rw [Rx,Rz,off_pair]
  simp [Complex.mul_re,Complex.mul_im]
  ring_nf
  simp

theorem comm_t3_off (u v : ℂ) : bracket t3 (off u v)=(1/2:ℝ) • Rz u v := by
  rw [real_smul_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bracket,t3,Rz,off,Matrix.diagonal_mul,Matrix.vecMul_diagonal] <;> ring

theorem comm_t1_off (u v : ℂ) : bracket t1 (off u v)=(1/2:ℝ) • Rx u v := by
  rw [real_smul_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bracket,t1,Rx,off] <;> ring

theorem comm_T0_off (κ : ℝ) (u v : ℂ) :
    bracket (T0 κ) (off u v)=centralRate κ • Rc u v := by
  rw [real_smul_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bracket,T0,centralRate,Rc,off,Matrix.diagonal_mul,Matrix.vecMul_diagonal] <;> ring

theorem bracket_add (X Y Z : M3) : bracket (X+Y) Z=bracket X Z+bracket Y Z := by
  unfold bracket
  rw [Matrix.add_mul,Matrix.mul_add]
  abel

theorem bracket_sub (X Y Z : M3) : bracket (X-Y) Z=bracket X Z-bracket Y Z := by
  unfold bracket
  rw [Matrix.sub_mul,Matrix.mul_sub]
  abel

theorem bracket_smul (r : ℝ) (X Y : M3) : bracket (r • X) Y=r • bracket X Y := by
  rw [bracket,bracket,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

/-- Kz is the actual right Euler current at the origin, with the manuscript's
first and last rates equal to k; Kx samples the independent central generator. -/
def Kz (k θ : ℝ) : M3 := EulerRight 0 θ k 0 k
def Kx (κ k θ l : ℝ) : M3 := (1/Real.sqrt 2:ℝ) • T0 κ+l • Kz k θ

theorem actual_Kz (k θ : ℝ) :
    Kz k θ=k • ((1+Real.cos θ) • t3-Real.sin θ • t1) := by
  unfold Kz EulerRight EulerCore
  rw [Ad,neg_zero,E_zero,Matrix.one_mul,Matrix.mul_one,t2_conjugates_t3]
  simp only [zero_smul,add_zero,smul_sub,smul_add,smul_smul,add_smul,one_smul]
  abel

theorem mixed_centre_value (κ y : ℝ) :
    pair κ (bracket (T0 κ) (J y)) (Rc (ju y) (jv y))=(3*κ/2)*centralRate κ := by
  rw [actual_J_spinor,comm_T0_off,pair_smul_left,Rc_self]
  obtain ⟨hu,hv⟩ := spinor_equal_norms y
  rw [hu,hv]
  ring

theorem mixed_centre_axis_zero (κ y : ℝ) :
    pair κ (bracket (T0 κ) (J y)) (Rz (ju y) (jv y))=0 := by
  rw [actual_J_spinor,comm_T0_off,pair_smul_left,Rc_Rz]
  obtain ⟨hu,hv⟩ := spinor_equal_norms y
  rw [hu,hv,sub_self,mul_zero,mul_zero]

theorem mixed_axial_value (κ k θ y : ℝ) :
    pair κ (bracket (Kz k θ) (J y)) (Rz (ju y) (jv y))=
      3*κ*k*(1+Real.cos θ)/4 := by
  rw [actual_Kz,actual_J_spinor,bracket_smul,bracket_sub,bracket_smul,bracket_smul,
    comm_t3_off,comm_t1_off,sub_eq_add_neg,← neg_smul]
  simp only [pair_smul_left,pair_add_left,Rz_self,Rx_Rz,mul_zero,add_zero]
  obtain ⟨hu,hv⟩ := spinor_equal_norms y
  rw [hu,hv]
  ring

def xyc (κ k θ l y : ℝ) : ℝ := pair κ (bracket (Kx κ k θ l) (J y)) (Rc (ju y) (jv y))
def xyz (κ k θ l y : ℝ) : ℝ := pair κ (bracket (Kx κ k θ l) (J y)) (Rz (ju y) (jv y))
def zyc (κ k θ y : ℝ) : ℝ := pair κ (bracket (Kz k θ) (J y)) (Rc (ju y) (jv y))
def zyz (κ k θ y : ℝ) : ℝ := pair κ (bracket (Kz k θ) (J y)) (Rz (ju y) (jv y))

theorem actual_off_block_minor (κ k θ l y : ℝ)
    (hκ : 0 < κ) (hk : k ≠ 0) (hθ : 0 < θ) (hθp : θ < Real.pi) :
    let m : Matrix (Fin 2) (Fin 2) ℝ :=
      !![xyc κ k θ l y,xyz κ k θ l y; zyc κ k θ y,zyz κ k θ y]
    m.det = (1/Real.sqrt 2)*((3*κ/2)*centralRate κ)*(3*κ*k*(1+Real.cos θ)/4) ∧
    m.det ≠ 0 := by
  have he : xyc κ k θ l y=(1/Real.sqrt 2)*((3*κ/2)*centralRate κ)+l*zyc κ k θ y := by
    simp [xyc,zyc,Kx,bracket_add,bracket_smul,pair_add_left,pair_smul_left,mixed_centre_value]
  have hf : xyz κ k θ l y=l*zyz κ k θ y := by
    simp [xyz,zyz,Kx,bracket_add,bracket_smul,pair_add_left,pair_smul_left,mixed_centre_axis_zero]
  have hz : zyz κ k θ y=3*κ*k*(1+Real.cos θ)/4 := mixed_axial_value κ k θ y
  have hc : 0 < 1+Real.cos θ := by
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.le (le_rfl : Real.pi≤Real.pi) hθp
    rw [Real.cos_pi] at hh
    linarith
  have hD : (!![xyc κ k θ l y,xyz κ k θ l y; zyc κ k θ y,zyz κ k θ y] :
      Matrix (Fin 2) (Fin 2) ℝ).det =
        (1/Real.sqrt 2)*((3*κ/2)*centralRate κ)*(3*κ*k*(1+Real.cos θ)/4) := by
    rw [Matrix.det_fin_two_of,he,hf,hz]
    ring
  refine ⟨hD,?_⟩
  rw [hD]
  have hpos : 0 < (1/Real.sqrt 2)*((3*κ/2)*centralRate κ) := by unfold centralRate; positivity
  exact mul_ne_zero hpos.ne' (div_ne_zero (mul_ne_zero (mul_ne_zero (by positivity : (3:ℝ)≠0)
    hκ.ne') hk |> fun h => mul_ne_zero h hc.ne') (by norm_num))

end OffBlock

section WidthLatitude

def meridianFsRate : ℝ := 1/Real.sqrt 2
def shearRate (a b : ℝ) : ℝ := b*meridianFsRate/a
def bWidth (b η : ℝ) : ℝ := b*Real.cosh η
def xWidth (a η : ℝ) : ℝ := -a*meridianFsRate*Real.cosh η
def widthScale : ℝ := 2
def latScale (κ k θ : ℝ) : ℝ := -(κ*k^2*Real.sin θ)

theorem actual_meridian_mix_rates (S0 d : ℝ) :
    (f₁ S0 d 0+Z₁ S0 d 0)/Real.sqrt 2=meridianFsRate ∧
    (Z₁ S0 d 0-f₁ S0 d 0)/Real.sqrt 2=meridianFsRate := by
  simp [meridianFsRate,(equator_values S0 d).2.2.1,(equator_values S0 d).2.2.2]

/-- Same positive-width arc used in the quiet reference (radius 1, offset 2);
the normal perturbs its radius before differentiating the metric. -/
theorem actual_width_normal_derivative (ell : ℝ) :
    HasDerivAt (fun ε : ℝ =>
        (((1+ε)*(-Real.sin ell))^2+((1+ε)*Real.cos ell)^2)) widthScale 0 := by
  have he : (fun ε : ℝ => (((1+ε)*(-Real.sin ell))^2+((1+ε)*Real.cos ell)^2)) =
      (fun ε : ℝ => (1+ε)^2) := by
    funext ε
    linear_combination (1+ε)^2*Real.sin_sq_add_cos_sq ell
  rw [he]
  simpa [widthScale] using (((hasDerivAt_id (0:ℝ)).const_add 1).fun_pow 2)

theorem actual_latitude_derivative (κ k θ : ℝ) :
    HasDerivAt (fun ε : ℝ => κ*k^2*(1+Real.cos (θ+ε))) (latScale κ k θ) 0 := by
  have hh := (((((hasDerivAt_id (0:ℝ)).const_add θ).cos).const_add 1).const_mul (κ*k^2))
  simpa [latScale,mul_neg] using hh

theorem native_width_latitude_minor (κ k θ a b η : ℝ) (hκ : 0 < κ) (hk : k ≠ 0)
    (hθ : 0 < θ) (hθp : θ < Real.pi) (ha : 0 < a) (hb : 0 < b)
    (hab : a^2+b^2=1) :
    let m : Matrix (Fin 2) (Fin 2) ℝ :=
      !![widthScale*bWidth b η^2,latScale κ k θ;
         widthScale*bWidth b η*xWidth a η,latScale κ k θ*shearRate a b]
    m.det = widthScale*latScale κ k θ*(Real.cosh η)^2*b*meridianFsRate/a ∧ m.det ≠ 0 := by
  have hD : (!![widthScale*bWidth b η^2,latScale κ k θ;
      widthScale*bWidth b η*xWidth a η,latScale κ k θ*shearRate a b] :
      Matrix (Fin 2) (Fin 2) ℝ).det =
      widthScale*latScale κ k θ*(Real.cosh η)^2*b*meridianFsRate/a := by
    rw [Matrix.det_fin_two_of]
    unfold bWidth xWidth shearRate
    calc widthScale*(b*Real.cosh η)^2*(latScale κ k θ*(b*meridianFsRate/a))-
          latScale κ k θ*(widthScale*(b*Real.cosh η)*(-a*meridianFsRate*Real.cosh η))
          = (widthScale*latScale κ k θ*(Real.cosh η)^2*b*meridianFsRate/a)*(a^2+b^2) := by
            field_simp [ha.ne']
            ring
      _ = _ := by rw [hab,mul_one]
  have hlat : latScale κ k θ ≠ 0 := by
    unfold latScale
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθp
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hκ.ne' (pow_ne_zero _ hk)) hs.ne')
  have hv : 0 < (Real.cosh η)^2*b*meridianFsRate/a := by
    unfold meridianFsRate
    positivity
  have hw : widthScale ≠ 0 := by norm_num [widthScale]
  refine ⟨hD,?_⟩
  rw [hD]
  have he : widthScale*latScale κ k θ*(Real.cosh η)^2*b*meridianFsRate/a =
    (widthScale*latScale κ k θ)*((Real.cosh η)^2*b*meridianFsRate/a) := by ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero hw hlat) hv.ne'

/-- The precise positive normalized minor printed in the manuscript. -/
theorem manuscript_width_minor (a b η : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hη : 0 < η) (hab : a^2+b^2=1) :
    let v := b*(Real.cosh η/Real.sinh η)
    let m := -a*meridianFsRate*(Real.cosh η/Real.sinh η)
    let l := shearRate a b
    v*(v*l-m)= b*meridianFsRate/a*(Real.cosh η/Real.sinh η)^2 ∧ 0 < v*(v*l-m) := by
  have he : (b*(Real.cosh η/Real.sinh η))*
      ((b*(Real.cosh η/Real.sinh η))*shearRate a b-(-a*meridianFsRate*(Real.cosh η/Real.sinh η))) =
        b*meridianFsRate/a*(Real.cosh η/Real.sinh η)^2 := by
    unfold shearRate
    let g := Real.cosh η/Real.sinh η
    change b*g*(b*g*(b*meridianFsRate/a)-(-a*meridianFsRate*g)) = b*meridianFsRate/a*g^2
    calc b*g*(b*g*(b*meridianFsRate/a)-(-a*meridianFsRate*g)) =
        (b*meridianFsRate/a*g^2)*(a^2+b^2) := by field_simp [ha.ne']; ring
      _ = _ := by rw [hab,mul_one]
  refine ⟨he,?_⟩
  rw [he]
  unfold meridianFsRate
  have := Real.sinh_pos_iff.mpr hη
  positivity

end WidthLatitude

section SixRows

/-- Rows xx, yy, xy, zy, zz, zx; columns δB, δf, Rc, Rz, width,
latitude. The arbitrary two numbers are *only* the native yy response
of the off-block directions, whose value drops out of the rank test. -/
def spatialResponse (B0 d κ k θ a b η y yyC yyZ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let l := shearRate a b
  let wz := bWidth b η
  let wx := xWidth a η
  let q := latScale κ k θ
  !![1/B0,1/d,0,0,widthScale*wx^2,q*l^2;
     2*B0,0,yyC,yyZ,0,0;
     0,0,xyc κ k θ l y,xyz κ k θ l y,0,0;
     0,0,zyc κ k θ y,zyz κ k θ y,0,0;
     0,0,0,0,widthScale*wz^2,q;
     0,0,0,0,widthScale*wz*wx,q*l]

private theorem two_rows_zero (a b c d x y : ℝ) (h : a*d-b*c ≠ 0)
    (h0 : a*x+b*y=0) (h1 : c*x+d*y=0) : x=0 ∧ y=0 := by
  have hx : (a*d-b*c)*x=0 := by linear_combination d*h0-b*h1
  have hy : (a*d-b*c)*y=0 := by linear_combination a*h1-c*h0
  exact ⟨(mul_eq_zero.mp hx).resolve_left h,(mul_eq_zero.mp hy).resolve_left h⟩

theorem six_native_spatial_rows_kernel
    (S0 d κ k θ a b η y yyC yyZ : ℝ) (hd : 0 < d) (hB : 0 < S0^2-d^2)
    (hκ : 0 < κ) (hk : k ≠ 0) (hθ : 0 < θ) (hθp : θ < Real.pi)
    (ha : 0 < a) (hb : 0 < b) (hab : a^2+b^2=1)
    (u : Fin 6 → ℝ)
    (hu : spatialResponse (B S0 d 0) d κ k θ a b η y yyC yyZ *ᵥ u=0) :
    u=0 := by
  have h0 := congrFun hu (0:Fin 6)
  have h1 := congrFun hu (1:Fin 6)
  have h2 := congrFun hu (2:Fin 6)
  have h3 := congrFun hu (3:Fin 6)
  have h4 := congrFun hu (4:Fin 6)
  have h5 := congrFun hu (5:Fin 6)
  simp [spatialResponse,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5
  have hoff := (actual_off_block_minor κ k θ (shearRate a b) y hκ hk hθ hθp).2
  rw [Matrix.det_fin_two_of] at hoff
  have hWidth := (native_width_latitude_minor κ k θ a b η hκ hk hθ hθp ha hb hab).2
  rw [Matrix.det_fin_two_of] at hWidth
  obtain ⟨u2,u3⟩ := two_rows_zero _ _ _ _ _ _ hoff h2 h3
  obtain ⟨u4,u5⟩ := two_rows_zero _ _ _ _ _ _ hWidth h4 h5
  simp [u2,u3,u4,u5] at h0 h1
  have hB0 : B S0 d 0 ≠ 0 := (equator_positive_radius S0 d hB).ne'
  have u0 : u 0=0 := h1.resolve_left hB0
  rw [u0] at h0
  have h0' : d⁻¹*u 1=0 := by simpa only [mul_zero,zero_add] using h0
  have u1 : u 1=0 := (mul_eq_zero.mp h0').resolve_left (inv_ne_zero hd.ne')
  funext i
  fin_cases i <;> assumption

theorem six_native_spatial_rows_det_ne
    (S0 d κ k θ a b η y yyC yyZ : ℝ) (hd : 0 < d) (hB : 0 < S0^2-d^2)
    (hκ : 0 < κ) (hk : k ≠ 0) (hθ : 0 < θ) (hθp : θ < Real.pi)
    (ha : 0 < a) (hb : 0 < b) (hab : a^2+b^2=1) :
    (spatialResponse (B S0 d 0) d κ k θ a b η y yyC yyZ).det ≠ 0 := by
  let X := spatialResponse (B S0 d 0) d κ k θ a b η y yyC yyZ
  change X.det ≠ 0
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u w h
  apply sub_eq_zero.mp
  apply six_native_spatial_rows_kernel S0 d κ k θ a b η y yyC yyZ hd hB hκ hk hθ hθp ha hb hab
  change X *ᵥ (u-w)=0
  rw [Matrix.mulVec_sub,h,sub_self]

end SixRows
end

#print axioms actual_equatorial_second_forms
#print axioms normal_meridian_extension
#print axioms native_meridian_metric_variations
#print axioms native_meridian_minor
#print axioms actual_J_spinor
#print axioms test_Rc_normal
#print axioms test_Rz_normal
#print axioms actual_Kz
#print axioms actual_off_block_minor
#print axioms actual_width_normal_derivative
#print axioms actual_latitude_derivative
#print axioms native_width_latitude_minor
#print axioms manuscript_width_minor
#print axioms six_native_spatial_rows_kernel
#print axioms six_native_spatial_rows_det_ne

end SAQG.Quantum.MaterialSpatialRank

