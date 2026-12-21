import Quantum.CompactReference
open Matrix NormedSpace
open scoped BigOperators Matrix Matrix.Norms.Operator

namespace SAQG.Quantum.CompactReference
noncomputable section
set_option maxHeartbeats 500000
local notation "I₀" => Complex.I


section Euler

def t1 : M3 := !![0,I₀/2,0; I₀/2,0,0; 0,0,0]
private def frame2 : M3 := !![1,1,0; I₀,-I₀,0; 0,0,1]
private def frame2Inv : M3 := !![1/2,-I₀/2,0; 1/2,I₀/2,0; 0,0,1]
private def diag2 : M3 := diagonal ![I₀/2,-I₀/2,0]

private theorem frame2_inv : frame2*frame2Inv=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frame2,frame2Inv,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,Complex.I_mul_I]
    <;> ring_nf
  all_goals norm_num [Complex.I_sq,div_eq_mul_inv]

private theorem frame2_det_unit : IsUnit frame2.det := by
  have h := congrArg Matrix.det frame2_inv
  rw [Matrix.det_mul,Matrix.det_one] at h
  apply isUnit_iff_ne_zero.mpr
  intro h0
  rw [h0,zero_mul] at h
  exact zero_ne_one h

private theorem t2_frame : t2*frame2=frame2*diag2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [t2,frame2,diag2,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.diagonal_apply,Complex.I_mul_I]
    <;> ring_nf <;> simp [Complex.I_sq,div_eq_mul_inv]

private theorem t2_similarity : t2=frame2*diag2*frame2⁻¹ := by
  rw [← t2_frame,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ frame2_det_unit,Matrix.mul_one]

private theorem unit_frame2 : IsUnit frame2 :=
  (Matrix.isUnit_iff_isUnit_det _).mpr frame2_det_unit

private theorem exp_pos_half (v : ℝ) :
    Complex.exp ((v:ℂ)*(I₀/2)) = (Real.cos (v/2):ℂ)+(Real.sin (v/2):ℂ)*I₀ := by
  rw [show (v:ℂ)*(I₀/2)=((v/2:ℝ):ℂ)*I₀ by push_cast; ring,Complex.exp_mul_I,
    Complex.ofReal_cos,Complex.ofReal_sin]

private theorem exp_neg_half (v : ℝ) :
    Complex.exp ((v:ℂ)*(-I₀/2)) = (Real.cos (v/2):ℂ)-(Real.sin (v/2):ℂ)*I₀ := by
  rw [show (v:ℂ)*(-I₀/2)= -((v/2:ℝ):ℂ)*I₀ by push_cast; ring,Complex.exp_mul_I,
    Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos,← Complex.ofReal_sin,neg_mul,sub_eq_add_neg]

theorem t2_rotation (v : ℝ) :
    E t2 v =
      !![(Real.cos (v/2):ℂ),(Real.sin (v/2):ℂ),0;
         -(Real.sin (v/2):ℂ),(Real.cos (v/2):ℂ),0;0,0,1] := by
  rw [E_similarity t2 frame2 diag2 unit_frame2 t2_similarity,diag2,E_diagonal,
    Matrix.inv_eq_right_inv frame2_inv]
  have hd : (fun i : Fin 3 => Complex.exp ((v:ℂ)*(![I₀/2,-I₀/2,0]:Fin 3→ℂ) i)) =
      ![(Real.cos (v/2):ℂ)+(Real.sin (v/2):ℂ)*I₀,
        (Real.cos (v/2):ℂ)-(Real.sin (v/2):ℂ)*I₀,1] := by
    funext i
    fin_cases i
    · exact exp_pos_half v
    · exact exp_neg_half v
    · simp
  rw [hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame2,frame2Inv,Matrix.mul_apply,Matrix.vecMul_diagonal,Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem t2_conjugates_t3 (v : ℝ) :
    Ad t2 t3 v=Real.cos v • t3-Real.sin v • t1 := by
  have hc : (Real.cos v:ℂ)=(Real.cos (v/2):ℂ)^2-(Real.sin (v/2):ℂ)^2 := by
    exact_mod_cast (show Real.cos v=Real.cos (v/2)^2-Real.sin (v/2)^2 by
      rw [← Real.cos_two_mul',show 2*(v/2)=v by ring])
  have hs : (Real.sin v:ℂ)=2*(Real.sin (v/2):ℂ)*(Real.cos (v/2):ℂ) := by
    exact_mod_cast (show Real.sin v=2*Real.sin (v/2)*Real.cos (v/2) by
      rw [← Real.sin_two_mul,show 2*(v/2)=v by ring])
  rw [Ad,t2_rotation,t2_rotation,real_smul_matrix,real_smul_matrix,hc,hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [t3,t1,Matrix.mul_apply,Matrix.vecMul_diagonal,Fin.sum_univ_succ,neg_div] <;> ring

theorem t3_generator_block : Block t3 := diag_block _
theorem t1_generator_block : Block t1 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [lower,t1] at *
theorem t2_generator_block : Block t2 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [lower,t2] at *
theorem T0_block (κ : ℝ) : Block (T0 κ) := diag_block _

private theorem E_t3_block (y : ℝ) : Block (E t3 y) := by
  rw [t3,E_diagonal]
  exact diag_block _

private theorem E_T0_block (κ y : ℝ) : Block (E (T0 κ) y) := by
  rw [T0,E_diagonal]
  exact diag_block _

private theorem block_add {X Y : M3} (hx : Block X) (hy : Block Y) : Block (X+Y) := by
  intro i j h
  simp [hx i j h,hy i j h]

private theorem block_sub {X Y : M3} (hx : Block X) (hy : Block Y) : Block (X-Y) := by
  intro i j h
  simp [hx i j h,hy i j h]

private theorem block_smul (r : ℝ) {X : M3} (hx : Block X) : Block (r • X) := by
  intro i j h
  simp [hx i j h]

private theorem T0_central_on_block (κ : ℝ) (X : M3) (hX : Block X) :
    Commute (T0 κ) X := by
  change T0 κ * X = X*T0 κ
  ext i j
  by_cases h : lower i=lower j
  · have hc : (![I₀/(Real.sqrt (6*κ):ℂ), I₀/(Real.sqrt (6*κ):ℂ),
          -2*I₀/(Real.sqrt (6*κ):ℂ)] : Fin 3→ℂ) i =
        (![I₀/(Real.sqrt (6*κ):ℂ), I₀/(Real.sqrt (6*κ):ℂ),
          -2*I₀/(Real.sqrt (6*κ):ℂ)] : Fin 3→ℂ) j := by
      fin_cases i <;> fin_cases j <;> simp [lower] at *
    rw [T0,Matrix.diagonal_mul,Matrix.mul_diagonal,hc,mul_comm]
  · simp [T0,Matrix.diagonal_mul,Matrix.mul_diagonal,hX i j h]

theorem Ad_add (X Y Z : M3) (y : ℝ) : Ad X (Y+Z) y=Ad X Y y+Ad X Z y := by
  simp [Ad,Matrix.mul_add,Matrix.add_mul]

theorem Ad_smul (X Y : M3) (y r : ℝ) : Ad X (r • Y) y=r • Ad X Y y := by
  simp [Ad]

theorem Ad_self (X : M3) (y : ℝ) : Ad X X y=X := by
  rw [Ad,(E_commutes_generator X y).eq,Matrix.mul_assoc,E_cancel,Matrix.mul_one]

theorem Ad_T0_block (κ y : ℝ) (X : M3) (hX : Block X) :
    Ad (T0 κ) X y=X := by
  have hc := (((T0_central_on_block κ X hX).smul_left y).exp_left).eq
  rw [Ad,show E (T0 κ) y * X = X*E (T0 κ) y from hc, Matrix.mul_assoc,E_cancel,Matrix.mul_one]

theorem T0_fixed_under_t3 (κ y : ℝ) : Ad t3 (T0 κ) y=T0 κ := by
  rw [Ad,← (T0_central_on_block κ _ (E_t3_block y)).eq,Matrix.mul_assoc,E_cancel,Matrix.mul_one]

theorem pair_t3_self (κ : ℝ) : pair κ t3 t3=κ/2 := by
  have h : (t3*t3).trace=-(1/2:ℂ) := by
    simp [t3,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Fin.sum_univ_succ]
    ring_nf
    norm_num [Complex.I_sq]
  rw [pair,h]
  norm_num
  ring

theorem pair_t2_self (κ : ℝ) : pair κ t2 t2=κ/2 := by
  have h : (t2*t2).trace=-(1/2:ℂ) := by
    norm_num [t2,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [pair,h]
  norm_num
  ring

theorem pair_t3_t2 (κ : ℝ) : pair κ t3 t2=0 := by
  simp [pair,t3,t2,Matrix.diagonal_mul,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
theorem pair_t3_t1 (κ : ℝ) : pair κ t3 t1=0 := by
  simp [pair,t3,t1,Matrix.diagonal_mul,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
theorem pair_t2_t1 (κ : ℝ) : pair κ t2 t1=0 := by
  have h : (t2*t1).trace=0 := by
    simp [t2,t1,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ]
    ring
  simp [pair,h]

theorem pair_T0_t3 (κ : ℝ) : pair κ (T0 κ) t3=0 := by
  have h : (T0 κ*t3).trace=0 := by
    simp [T0,t3,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Fin.sum_univ_succ]
    ring
  simp [pair,h]
theorem pair_T0_t1 (κ : ℝ) : pair κ (T0 κ) t1=0 := by
  simp [pair,T0,t1,Matrix.diagonal_mul,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
theorem pair_T0_t2 (κ : ℝ) : pair κ (T0 κ) t2=0 := by
  simp [pair,T0,t2,Matrix.diagonal_mul,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]

theorem pair_T0_self (κ : ℝ) (hκ : 0 < κ) : pair κ (T0 κ) (T0 κ)=1 := by
  let a : ℝ := Real.sqrt (6*κ)
  have ha2 : (a:ℂ)^2=6*(κ:ℂ) := by
    exact_mod_cast (show a^2=6*κ from Real.sq_sqrt (by positivity))
  have ha : (a:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0<6*κ)).ne'
  have htr : (T0 κ*T0 κ).trace= -(1/(κ:ℂ)) := by
    simp only [T0,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Fin.sum_univ_succ,
      Fin.sum_univ_zero,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
    change I₀/(a:ℂ)*(I₀/(a:ℂ))+(I₀/(a:ℂ)*(I₀/(a:ℂ))+(-2*I₀/(a:ℂ)*(-2*I₀/(a:ℂ))))=_
    have hk : (κ:ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    field_simp [ha,hk]
    ring_nf
    simp [Complex.I_sq,ha2]
    ring
  rw [pair,htr,Complex.neg_re,show (1:ℂ)/(κ:ℂ)=((1/κ:ℝ):ℂ) by push_cast; rfl,Complex.ofReal_re]
  field_simp

def EulerCore (θ u v w : ℝ) : M3 := u • t3+v • t2+w • Ad t2 t3 θ
def EulerRight (α θ u v w : ℝ) : M3 := Ad t3 (EulerCore θ u v w) α

theorem EulerCore_block (θ u v w : ℝ) : Block (EulerCore θ u v w) := by
  unfold EulerCore
  rw [t2_conjugates_t3]
  exact block_add (block_add (block_smul u t3_generator_block) (block_smul v t2_generator_block))
    (block_smul w (block_sub (block_smul _ t3_generator_block) (block_smul _ t1_generator_block)))

theorem EulerRight_block (α θ u v w : ℝ) : Block (EulerRight α θ u v w) :=
  block_mul (block_mul (E_t3_block _) (EulerCore_block θ u v w)) (E_t3_block _)

theorem T0_Euler_orthogonal (κ α θ u v w : ℝ) :
    pair κ (T0 κ) (EulerRight α θ u v w)=0 := by
  rw [EulerRight,← T0_fixed_under_t3 κ α,pair_Ad]
  simp [EulerCore,t2_conjugates_t3,sub_eq_add_neg,← neg_smul, pair_add_right,pair_smul_right,
    pair_T0_t1,pair_T0_t2,pair_T0_t3]

theorem Euler_half_angle_norm (κ α θ u v w : ℝ) :
    normSq κ (EulerRight α θ u v w)=κ/2*(u^2+v^2+w^2+2*u*w*Real.cos θ) := by
  have h33 := pair_t3_self κ
  have h22 := pair_t2_self κ
  have h32 := pair_t3_t2 κ
  have h23 : pair κ t2 t3=0 := (pair_symm κ t2 t3).trans h32
  have hnn : pair κ (Ad t2 t3 θ) (Ad t2 t3 θ)=κ/2 := (pair_Ad κ _ _ _ _).trans h33
  have h3n : pair κ t3 (Ad t2 t3 θ)=Real.cos θ*(κ/2) := by
    rw [t2_conjugates_t3,sub_eq_add_neg,← neg_smul,pair_add_right,pair_smul_right,pair_smul_right,
      pair_t3_t1,h33,mul_zero,add_zero]
  have h2n : pair κ t2 (Ad t2 t3 θ)=0 := by
    rw [t2_conjugates_t3,sub_eq_add_neg,← neg_smul,pair_add_right,pair_smul_right,pair_smul_right,
      h23,pair_t2_t1,mul_zero,mul_zero,zero_add]
  have hn3 := (pair_symm κ (Ad t2 t3 θ) t3).trans h3n
  have hn2 := (pair_symm κ (Ad t2 t3 θ) t2).trans h2n
  unfold normSq EulerRight
  rw [pair_Ad,EulerCore]
  simp only [pair_add_left,pair_add_right,pair_smul_left,pair_smul_right,
    h33,h22,h32,h23,hnn,h3n,h2n,hn3,hn2]
  ring

theorem Euler_line_element (κ k z θ chi dz dθ dchi : ℝ) :
    normSq κ (EulerRight (k*z+chi) θ (k*dz+dchi) dθ (k*dz-dchi))=
      κ*k^2*(1+Real.cos θ)*dz^2+(κ/2)*dθ^2+κ*(1-Real.cos θ)*dchi^2 := by
  rw [Euler_half_angle_norm]
  ring

def compactCurrent (κ k y z θ chi dy dZ dz dθ dchi : ℝ) : M3 :=
  dy • J y+dZ • T0 κ+EulerRight (k*z+chi) θ (k*dz+dchi) dθ (k*dz-dchi)

theorem compact_line_element (κ k y z θ chi dy dZ dz dθ dchi : ℝ) (hκ : 0 < κ) :
    normSq κ (compactCurrent κ k y z θ chi dy dZ dz dθ dchi)=
      (3*κ/2)*dy^2+dZ^2+
      κ*k^2*(1+Real.cos θ)*dz^2+(κ/2)*dθ^2+κ*(1-Real.cos θ)*dchi^2 := by
  let V := EulerRight (k*z+chi) θ (k*dz+dchi) dθ (k*dz-dchi)
  have hJ0 := actual_J_block_orthogonal κ y (T0 κ) (T0_block κ)
  have hJV := actual_J_block_orthogonal κ y V (EulerRight_block _ _ _ _ _)
  have h0V : pair κ (T0 κ) V=0 :=
    T0_Euler_orthogonal κ (k*z+chi) θ (k*dz+dchi) dθ (k*dz-dchi)
  have h0J := (pair_symm κ (T0 κ) (J y)).trans hJ0
  have hVJ := (pair_symm κ V (J y)).trans hJV
  have hV0 := (pair_symm κ V (T0 κ)).trans h0V
  change normSq κ (dy • J y+dZ • T0 κ+V)=_
  unfold normSq
  simp only [pair_add_left,pair_add_right,pair_smul_left,pair_smul_right,
    hJ0,hJV,h0V,h0J,hVJ,hV0,pair_T0_self κ hκ, mul_zero,add_zero,zero_add]
  rw [show pair κ (J y) (J y)=3*κ/2 from actual_J_norm κ y]
  rw [show pair κ V V=
      κ*k^2*(1+Real.cos θ)*dz^2+(κ/2)*dθ^2+κ*(1-Real.cos θ)*dchi^2 from
    Euler_line_element κ k z θ chi dz dθ dchi]
  ring

end Euler


section EulerDerivative

/-- Real derivative in the chosen finite matrix operator norm. Explicit
instances keep the normed chain/product rules on a single topology. -/
abbrev opVelocity (f : ℝ → M3) (t : ℝ) : M3 :=
  @deriv ℝ inferInstance M3
    (Matrix.linftyOpNormedAddCommGroup : NormedAddCommGroup M3).toAddCommGroup
    (Matrix.linftyOpNormedSpace : NormedSpace ℝ M3).toModule
    (Matrix.linftyOpNormedAddCommGroup : NormedAddCommGroup M3).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace f t

/-- G and its inverse are the literal three Euler-angle exponentials. -/
def G (α θ γ : ℝ) : M3 := E t3 α*E t2 θ*E t3 γ
def GInv (α θ γ : ℝ) : M3 := E t3 (-γ)*(E t2 (-θ)*E t3 (-α))

theorem G_inverse (α θ γ : ℝ) : G α θ γ * GInv α θ γ=1 := by
  unfold G GInv
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E t3 γ) (E t3 (-γ)),E_cancel,Matrix.one_mul,
    ← Matrix.mul_assoc (E t2 θ) (E t2 (-θ)),E_cancel,Matrix.one_mul,E_cancel]

private theorem E_affine_deriv (X : M3) (a b : ℝ) :
    HasDerivAt (fun t => E X (a+b*t)) (b • (E X a*X)) 0 := by
  have he : (fun t : ℝ => E X (a+b*t)) = fun t => E X a * E (b • X) t := by
    funext t
    rw [E_add]
    have harg : E X (b*t) = E (b • X) t := by
      unfold E
      rw [smul_smul,mul_comm b t]
    rw [harg]
  rw [he]
  have hh := (E_derivative (b • X) 0).const_mul (E X a)
  rw [E_zero,Matrix.one_mul,Matrix.mul_smul] at hh
  exact hh

private theorem right_product_current (B C Bi Ci dB dC : M3) (hC : C*Ci=1) :
    (dB*C+B*dC)*(Ci*Bi)=dB*Bi+B*(dC*Ci)*Bi := by
  rw [Matrix.add_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc C Ci,hC,Matrix.one_mul]

private theorem right_single_current (X : M3) (a b : ℝ) :
    (b • (E X a*X))*E X (-a)=b • X := by
  rw [Matrix.smul_mul,(E_commutes_generator X a).eq,Matrix.mul_assoc,E_cancel,Matrix.mul_one]

/-- Actual right logarithmic derivative, for independent angle velocities. -/
theorem actual_Euler_current (α θ γ u v w : ℝ) :
    opVelocity (fun s => G (α+u*s) (θ+v*s) (γ+w*s)) 0 * GInv α θ γ=
      EulerRight α θ u v w := by
  have h := ((E_affine_deriv t3 α u).fun_mul (E_affine_deriv t2 θ v)).fun_mul
    (E_affine_deriv t3 γ w)
  have hD := h.deriv
  simp only [mul_zero,add_zero] at hD
  unfold G opVelocity
  rw [hD,GInv,right_product_current _ _ _ _ _ _ (E_cancel t3 γ),right_single_current,
    right_product_current _ _ _ _ _ _ (E_cancel t2 θ),right_single_current,right_single_current]
  unfold EulerRight EulerCore
  rw [Ad_add,Ad_add,Ad_smul,Ad_smul,Ad_smul,Ad_self]
  unfold Ad
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

theorem actual_Euler_line_element (κ k z θ chi dz dθ dchi : ℝ) :
    let path := fun ε => G (k*(z+dz*ε)+(chi+dchi*ε)) (θ+dθ*ε) (k*(z+dz*ε)-(chi+dchi*ε))
    let inv := GInv (k*z+chi) θ (k*z-chi)
    normSq κ (opVelocity path 0*inv)=
      κ*k^2*(1+Real.cos θ)*dz^2+(κ/2)*dθ^2+κ*(1-Real.cos θ)*dchi^2 := by
  dsimp only
  have he : (fun ε => G (k*(z+dz*ε)+(chi+dchi*ε)) (θ+dθ*ε) (k*(z+dz*ε)-(chi+dchi*ε))) =
      (fun ε => G ((k*z+chi)+(k*dz+dchi)*ε) (θ+dθ*ε) ((k*z-chi)+(k*dz-dchi)*ε)) := by
    funext ε
    congr 1 <;> ring
  rw [he,actual_Euler_current,Euler_line_element]

end EulerDerivative

end
#print axioms actual_Euler_current
#print axioms actual_Euler_line_element
#print axioms pair_T0_self
#print axioms T0_Euler_orthogonal
#print axioms t2_rotation
#print axioms t2_conjugates_t3
#print axioms Euler_line_element
#print axioms compact_line_element
end SAQG.Quantum.CompactReference

