import Quantum.MaterialRankClosure
import Gravity.QuietMaterialMark

/-! The physical marked phase and the compact geometric inputs to §9's
second-harmonic leading minor, from the explicit SU(3) currents. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator BigOperators ComplexConjugate
namespace SAQG.Quantum.MaterialPhaseBounds
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic
open SAQG.Quantum.MaterialRankClosure
open SAQG.Sections.Gravity.QuietMaterialReference
noncomputable section
set_option maxHeartbeats 500000

section GeometricInputs

private def coords (u v : ℂ) : Fin 4 → ℝ := ![u.re,u.im,v.re,v.im]

theorem off_pair_Cauchy (κ : ℝ) (u v p q : ℂ) :
    (pair κ (off u v) (off p q))^2 ≤ normSq κ (off u v)*normSq κ (off p q) := by
  let A := u.re*p.re+u.im*p.im+v.re*q.re+v.im*q.im
  let B := u.re*u.re+u.im*u.im+v.re*v.re+v.im*v.im
  let C := p.re*p.re+p.im*p.im+q.re*q.re+q.im*q.im
  have h : A^2≤B*C := by
    simpa [A,B,C,coords,Fin.sum_univ_succ, add_assoc, pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4)) (coords u v) (coords p q)
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (2*κ))
  unfold normSq
  rw [off_pair,off_pair,off_pair]
  dsimp only [A,B,C] at h'
  convert h' using 1 <;> ring

private theorem Rz_norm (κ y : ℝ) :
    normSq κ (Rz (ju y) (jv y))=3*κ/2 := by
  obtain ⟨hu,hv⟩ := spinor_equal_norms y
  rw [Complex.normSq_apply] at hu hv
  unfold normSq Rz
  rw [off_pair]
  simp [Complex.mul_re,Complex.mul_im]
  linear_combination κ*2*hu+κ*2*hv

private theorem Rx_norm (κ y : ℝ) :
    normSq κ (Rx (ju y) (jv y))=3*κ/2 := by
  obtain ⟨hu,hv⟩ := spinor_equal_norms y
  rw [Complex.normSq_apply] at hu hv
  unfold normSq Rx
  rw [off_pair]
  simp [Complex.mul_re,Complex.mul_im]
  linear_combination κ*2*hu+κ*2*hv

private theorem Rz_Rx_orthogonal (κ y : ℝ) :
    pair κ (Rz (ju y) (jv y)) (Rx (ju y) (jv y))=0 := by
  unfold Rx Rz
  rw [off_pair]
  simp [Complex.mul_re,Complex.mul_im]
  right
  ring

def phaseCurrent (θ : ℝ) : M3 := EulerRight 0 θ 1 0 (-1)

theorem equator_phase_current (θ : ℝ) :
    phaseCurrent θ=(1-Real.cos θ) • t3+Real.sin θ • t1 := by
  unfold phaseCurrent EulerRight EulerCore Ad
  simp only [E_zero,neg_zero,Matrix.one_mul,Matrix.mul_one,one_smul,zero_smul,add_zero]
  have h := t2_conjugates_t3 θ
  unfold Ad at h
  rw [h]
  module

def phaseHeight (κ θ : ℝ) : ℝ := Real.sqrt (2*κ)*Real.sin (θ/2)
def normalizedPhaseCurrent (d κ θ : ℝ) : M3 := (-(1/(d*phaseHeight κ θ)) : ℝ) • phaseCurrent θ

private theorem phase_height_sq (κ θ : ℝ) (hκ : 0<κ) :
    (phaseHeight κ θ)^2=κ*(1-Real.cos θ) := by
  unfold phaseHeight
  rw [mul_pow,Real.sq_sqrt (by positivity : 0≤2*κ)]
  have hc : Real.cos θ=1-2*Real.sin (θ/2)^2 := by
    have h := Real.cos_two_mul' (θ/2)
    rw [show 2*(θ/2)=θ by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (θ/2)]
  rw [hc]
  ring

private theorem normSq_lin (κ a b : ℝ) (X Y : M3) :
    normSq κ (a • X+b • Y)=a^2*normSq κ X+b^2*normSq κ Y+
      2*a*b*pair κ X Y := by
  unfold normSq
  simp only [pair_add_right,pair_add_left,pair_smul_right,pair_smul_left]
  rw [pair_symm κ Y X]
  ring

private theorem opposite_bracket (X Y : M3) : bracket X Y=-bracket Y X := by
  unfold bracket
  abel

private theorem bracket_scale_right (a : ℝ) (X Y : M3) :
    bracket X (a • Y)=a • bracket X Y := by
  simp [bracket,smul_sub]

theorem phase_commutator_norm (κ d θ y : ℝ)
    (hκ : 0<κ) (hd : 0<d) (hdκ : d^2=3*κ/2)
    (hθ : 0<θ) (hθπ : θ<Real.pi) :
    normSq κ (bracket (J y) (normalizedPhaseCurrent d κ θ))=1/(2*κ) := by
  have hL : 0<phaseHeight κ θ := by
    unfold phaseHeight
    exact mul_pos (by positivity)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
  have hp : bracket (phaseCurrent θ) (J y) =
      ((1-Real.cos θ)/2) • Rz (ju y) (jv y)+(Real.sin θ/2) • Rx (ju y) (jv y) := by
    rw [equator_phase_current,actual_J_spinor,bracket_add,bracket_smul,bracket_smul,
      comm_t3_off,comm_t1_off,smul_smul,smul_smul]
    congr 2 <;> ring
  have hnorm : normSq κ (bracket (phaseCurrent θ) (J y))=3*κ*(1-Real.cos θ)/4 := by
    rw [hp,normSq_lin,Rz_norm,Rx_norm,Rz_Rx_orthogonal,mul_zero,add_zero]
    nlinarith [congrArg (fun z : ℝ => (3*κ/8)*z) (Real.sin_sq_add_cos_sq θ)]
  have hscale (a : ℝ) (X : M3) : normSq κ (a • X)=a^2*normSq κ X := by
    unfold normSq
    rw [pair_smul_left,pair_smul_right]
    ring
  rw [normalizedPhaseCurrent,bracket_scale_right,opposite_bracket (J y),hscale]
  have hn (X : M3) : normSq κ (-X)=normSq κ X := by simp [normSq,pair]
  rw [hn,hnorm]
  have hrel := phase_height_sq κ θ hκ
  field_simp [hd.ne',hL.ne',hκ.ne']
  rw [hdκ,hrel]
  ring

theorem Jprime_norm (κ d y : ℝ) (hdκ : d^2=3*κ/2) :
    normSq κ (opVelocity J y)=d^2/4 := by
  have h := (actual_J_angular_derivative y).deriv
  change opVelocity J y = _ at h
  rw [h,actual_J_spinor,comm_t3_off]
  change pair κ ((1/2:ℝ) • Rz (ju y) (jv y)) ((1/2:ℝ) • Rz (ju y) (jv y))=_
  rw [pair_smul_left,pair_smul_right,show pair κ (Rz (ju y) (jv y)) (Rz (ju y) (jv y)) =
    normSq κ (Rz (ju y) (jv y)) from rfl,Rz_norm,hdκ]
  ring

end GeometricInputs

section MarkedPhase

private theorem t3_diagonal_phase (y : ℝ) : E t3 y=diagonal ![phase y,phase (-y),1] := by
  rw [t3,E_diagonal]
  congr 1
  funext i
  fin_cases i
  · change Complex.exp ((y:ℂ)*(Complex.I/2))=phase y
    unfold phase
    push_cast
    ring
  · change Complex.exp ((y:ℂ)*(-Complex.I/2))=phase (-y)
    unfold phase
    push_cast
    ring
  · simp

private theorem phase_square (χ : ℝ) : phase χ*phase χ=Complex.exp ((χ:ℂ)*Complex.I) := by
  rw [phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem literal_phase_entry (θ χ : ℝ) :
    G χ θ (-χ) 0 1 = (Real.sin (θ/2):ℂ) * Complex.exp ((χ:ℂ)*Complex.I) := by
  rw [G,t3_diagonal_phase,t3_diagonal_phase,t2_rotation]
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
  change (phase χ*(Real.sin (θ/2):ℂ))*phase (-(-χ)) = _
  rw [neg_neg,← phase_square]
  ring

theorem marked_phase_reading (κ θ χ : ℝ) :
    Real.sqrt (2*κ)*(G χ θ (-χ) 0 1).im = phaseHeight κ θ*Real.sin χ := by
  rw [literal_phase_entry,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [phaseHeight,Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,zero_add,add_zero]
  ring

theorem literal_phase_height_derivative (κ θ : ℝ) :
    HasDerivAt (fun χ : ℝ => Real.sqrt (2*κ)*(G χ θ (-χ) 0 1).im) (phaseHeight κ θ) 0 := by
  simp_rw [marked_phase_reading]
  simpa using (Real.hasDerivAt_sin 0).const_mul (phaseHeight κ θ)

theorem literal_phase_current (θ : ℝ) :
    opVelocity (fun χ : ℝ => G χ θ (-χ)) 0 * GInv 0 θ 0=phaseCurrent θ := by
  simpa only [phaseCurrent,zero_add,one_mul,zero_mul,add_zero,neg_mul] using
    actual_Euler_current 0 θ 0 1 0 (-1)

def phaseField (θ χ y : ℝ) : M3 := P0 y*G χ θ (-χ)

def phaseAngularLength (κ θ χ y : ℝ) : ℝ :=
  Real.sqrt (normSq κ ((GInv χ θ (-χ)*P0Inverse y)*opVelocity (phaseField θ χ) y))

theorem actual_phase_angular_length (κ θ χ y d : ℝ) (hd : 0<d) (hdκ : d^2=3*κ/2) :
    phaseAngularLength κ θ χ y=d := by
  have h := ((actual_path_derivative y).mul_const (G χ θ (-χ))).deriv
  change opVelocity (phaseField θ χ) y = (E Q y*A*E t3 (-y))*G χ θ (-χ) at h
  have hJ := actual_left_current y
  rw [(actual_path_derivative y).deriv] at hJ
  have hh : (GInv χ θ (-χ)*P0Inverse y)*((E Q y*A*E t3 (-y))*G χ θ (-χ)) =
      GInv χ θ (-χ)*J y*G χ θ (-χ) := by
    calc
      _ = (GInv χ θ (-χ)*(P0Inverse y*(E Q y*A*E t3 (-y))))*G χ θ (-χ) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ]
  rw [phaseAngularLength,h,hh]
  unfold normSq
  rw [pair_conjugation κ _ _ _ _ (G_inverse χ θ (-χ))]
  change Real.sqrt (normSq κ (J y)) = d
  rw [actual_J_norm,← hdκ,Real.sqrt_sq hd.le]

/-- The eq. (lift:mark) readout restricted to the actual constant-phase family
on the equator. All nonphase coordinates, including the width arc, are fixed. -/
def equatorMark (B0 κ θ y χ : ℝ) : ℝ :=
  (X₁ B0 y*deriv (X₂ B0) y-X₂ B0 y*deriv (X₁ B0) y)/2-B0^2/2-
    Real.sqrt (2*κ)*(G χ θ (-χ) 0 1).im*phaseAngularLength κ θ χ y

theorem actual_mark_phase_derivative (B0 κ θ y d : ℝ) (hd : 0<d) (hdκ : d^2=3*κ/2) :
    HasDerivAt (equatorMark B0 κ θ y) (-d*phaseHeight κ θ) 0 := by
  have he : equatorMark B0 κ θ y=fun χ => -d*(Real.sqrt (2*κ)*(G χ θ (-χ) 0 1).im) := by
    funext χ
    rw [equatorMark,circle_signed_area,actual_phase_angular_length κ θ χ y d hd hdκ]
    ring
  rw [he]
  exact (literal_phase_height_derivative κ θ).const_mul (-d)

theorem normalized_mark_phase_derivative (B0 κ θ y d : ℝ) (hd : 0<d) (hκ : 0<κ)
    (hdκ : d^2=3*κ/2) (hθ : 0<θ) (hθπ : θ<Real.pi) :
    HasDerivAt (fun ε : ℝ => equatorMark B0 κ θ y (-(1/(d*phaseHeight κ θ))*ε)) 1 0 := by
  have hL : 0<phaseHeight κ θ := by
    unfold phaseHeight
    exact mul_pos (by positivity)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
  have harg := (hasDerivAt_id (0:ℝ)).const_mul (-(1/(d*phaseHeight κ θ)))
  have he : 0=-(1/(d*phaseHeight κ θ))*id (0:ℝ) := by simp
  have hh := (actual_mark_phase_derivative B0 κ θ y d hd hdκ).scomp_of_eq 0 harg he
  change HasDerivAt (fun ε : ℝ => equatorMark B0 κ θ y (-(1/(d*phaseHeight κ θ))*ε)) _ 0 at hh
  have hval : ((-(1/(d*phaseHeight κ θ))*1:ℝ) • (-d*phaseHeight κ θ)) = (1:ℝ) := by
    simp only [mul_one,smul_eq_mul]
    field_simp [hd.ne',hL.ne']
  rw [hval] at hh
  exact hh

end MarkedPhase

section SourceBounds

private theorem scalar_off (a : ℝ) (u v : ℂ) :
    a • off u v=off ((a:ℂ)*u) ((a:ℂ)*v) := by
  rw [real_smul_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [off,map_mul,mul_neg]

private theorem add_off (u v p q : ℂ) :
    off u v+off p q=off (u+p) (v+q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [off,map_add,add_comm]

private theorem neg_off (u v : ℂ) : -off u v=off (-u) (-v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [off,map_neg]

private theorem Jprime_off (y : ℝ) : ∃ u v : ℂ, opVelocity J y=off u v := by
  have h := (actual_J_angular_derivative y).deriv
  change opVelocity J y = _ at h
  rw [h,actual_J_spinor,comm_t3_off,Rz,scalar_off]
  exact ⟨_,_,rfl⟩

private theorem phase_commutator_off (d κ θ y : ℝ) :
    ∃ u v : ℂ, bracket (J y) (normalizedPhaseCurrent d κ θ)=off u v := by
  rw [normalizedPhaseCurrent,bracket_scale_right,opposite_bracket (J y),equator_phase_current,
    actual_J_spinor,bracket_add,bracket_smul,bracket_smul,comm_t3_off,comm_t1_off,Rz,Rx]
  simp only [smul_smul]
  rw [scalar_off,scalar_off,add_off,neg_off,scalar_off]
  exact ⟨_,_,rfl⟩

def actualA (y κ : ℝ) (R0 : M3) : ℝ := pair κ (opVelocity J y) R0
def actualM (y κ d θ : ℝ) (R0 : M3) : ℝ :=
  pair κ (bracket (J y) (normalizedPhaseCurrent d κ θ)) R0

theorem actual_geometric_component_bounds (κ d θ y : ℝ) (u v : ℂ)
    (hκ : 0<κ) (hd : 0<d) (hdκ : d^2=3*κ/2) (hθ : 0<θ) (hθπ : θ<Real.pi)
    (hR : normSq κ (off u v)=1) :
    |actualA y κ (off u v)|≤d/2 ∧ |actualM y κ d θ (off u v)|≤1/Real.sqrt (2*κ) := by
  obtain ⟨p,q,hpq⟩ := Jprime_off y
  obtain ⟨r,s,hrs⟩ := phase_commutator_off d κ θ y
  have hA := off_pair_Cauchy κ p q u v
  have hM := off_pair_Cauchy κ r s u v
  rw [← hpq,hR,mul_one,Jprime_norm κ d y hdκ] at hA
  rw [← hrs,hR,mul_one,phase_commutator_norm κ d θ y hκ hd hdκ hθ hθπ] at hM
  constructor
  · apply abs_le_of_sq_le_sq _ (show 0≤d/2 by positivity)
    unfold actualA
    rw [div_pow]
    norm_num
    exact hA
  · apply abs_le_of_sq_le_sq _ (show 0≤1/Real.sqrt (2*κ) by positivity)
    unfold actualM
    rw [div_pow,one_pow,Real.sq_sqrt (by positivity : 0≤2*κ)]
    exact hM

theorem physical_harmonic_rank_from_compact_geometry (S d κ θ y α slot : ℝ) (u v : ℂ)
    (hS : 0<S) (hd : 0<d) (hκ : 0<κ) (hB : 0<S^2-d^2) (hdκ : d^2=3*κ/2)
    (hθ : 0<θ) (hθπ : θ<Real.pi) (hR : normSq κ (off u v)=1) (hα : α≠0) :
    let A := actualA y κ (off u v)
    let m := actualM y κ d θ (off u v)
    0<7/15-Real.sqrt 3/16 ∧
      7/15-Real.sqrt 3/16≤-(nativeLeadingMatrix α (physicalC1 S d A) (physicalC2 S d A m) slot y).det := by
  dsimp only
  obtain ⟨hA,hM⟩ := actual_geometric_component_bounds κ d θ y u v hκ hd hdκ hθ hθπ hR
  exact physical_second_harmonic_rank S d κ _ _ α slot y hS hd hκ hB hdκ hA hM hα

end SourceBounds

#print axioms off_pair_Cauchy
#print axioms equator_phase_current
#print axioms phase_commutator_norm
#print axioms Jprime_norm
#print axioms literal_phase_entry
#print axioms literal_phase_height_derivative
#print axioms literal_phase_current
#print axioms actual_phase_angular_length
#print axioms actual_mark_phase_derivative
#print axioms normalized_mark_phase_derivative
#print axioms actual_geometric_component_bounds
#print axioms physical_harmonic_rank_from_compact_geometry

end
end SAQG.Quantum.MaterialPhaseBounds

