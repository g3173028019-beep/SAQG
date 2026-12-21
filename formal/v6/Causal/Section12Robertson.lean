import Causal.Section12Heisenberg
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
/-! Common Schwartz domain for the two endpoint observables. Integration by
parts proves symmetry, then Cauchy–Schwarz on the actual L² norm gives the
endpoint product bound, allowing any two real centering constants. -/
namespace SAQG.Causal.Section12
open Complex MeasureTheory SchwartzMap
open scoped ComplexConjugate
noncomputable section
abbrev Test := SchwartzMap ℝ ℂ
def incl := SchwartzMap.toLpCLM ℂ (E:=ℝ) ℂ 2 volume
def SX (f : Test) : Test := (I/(2*(Real.pi:ℂ))) • SchwartzMap.derivCLM ℂ ℂ f
def SP (ℏ : ℝ) (f : Test) : Test := (2*Real.pi*ℏ) • SchwartzMap.smulLeftCLM ℂ (fun k : ℝ => k) f
def SY (ℏ t : ℝ) (f : Test) : Test := SX f + t • SP ℏ f

@[simp] theorem SX_eval (f : Test) (k : ℝ) : SX f k=xOp f k := rfl
@[simp] theorem SP_eval (ℏ : ℝ) (f : Test) (k : ℝ) : SP ℏ f k = pOp ℏ f k := by
  unfold SP pOp
  simp only [SchwartzMap.smul_apply,SchwartzMap.smulLeftCLM_apply_apply (by fun_prop : Function.HasTemperateGrowth (fun x : ℝ => x)),
    Complex.real_smul,Complex.ofReal_mul];ring

theorem SY_eval (ℏ t : ℝ) (f : Test) (k : ℝ) (hh : ℏ≠0) : SY ℏ t f k = xAfter ℏ t f k := by
  rw [actual_multiplier_heisenberg _ _ hh _ fun _ => f.differentiableAt]
  simp [SY,Complex.real_smul]

private theorem iread (f g : Test) : inner ℂ (incl f) (incl g) =
    ∫ k : ℝ, (star (f k))*g k := by
  rw [show incl f=f.toLp 2 volume from rfl,show incl g=g.toLp 2 volume from rfl,
    SchwartzMap.inner_toL2_toL2_eq f g volume]
  simp only [RCLike.inner_apply']
  rfl

theorem SX_symmetric (f g : Test) : inner ℂ (incl (SX f)) (incl g)=inner ℂ (incl f) (incl (SX g)) := by
  let fbar : Test := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f
  have bar (k : ℝ) : fbar k=star (f k) := rfl
  have bd (k : ℝ) : deriv fbar k=star (deriv f k) := by
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt k (f.hasDerivAt k)).deriv
  have A := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul fbar g
  simp only [bar,bd] at A
  rw [iread,iread]
  simp only [SX_eval,xOp,star_mul',star_div₀,star_mul,star_ofNat,Complex.star_def,Complex.conj_I,
    Complex.conj_ofReal]
  have lhs (k : ℝ) : ((-I/(2*Real.pi))*(starRingEnd ℂ) (deriv f k))*g k =
      -(I/(2*Real.pi))*((starRingEnd ℂ) (deriv f k)*g k) := by ring
  have rhs (k : ℝ) : (starRingEnd ℂ) (f k)*(I/(2*Real.pi)*deriv g k)=
      (I/(2*Real.pi))*((starRingEnd ℂ) (f k)*deriv g k) := by ring
  change (∫ k : ℝ, _)=∫ k : ℝ, _
  simp only [lhs,rhs,integral_const_mul]
  change (∫ k : ℝ, (starRingEnd ℂ) (f k)*deriv g k) = -∫ k : ℝ, (starRingEnd ℂ) (deriv f k)*g k at A
  rw [A];ring

theorem SP_symmetric (ℏ : ℝ) (f g : Test) : inner ℂ (incl (SP ℏ f)) (incl g)=
    inner ℂ (incl f) (incl (SP ℏ g)) := by
  rw [iread,iread]
  apply integral_congr_ae
  filter_upwards with k
  simp [pOp,Complex.star_def];ring

private theorem ri (r : ℝ) (v : Test) : incl (r•v)=(r:ℂ)•incl v := by
  rw [←map_smul]
  rfl

theorem SY_symmetric (ℏ t : ℝ) (f g : Test) : inner ℂ (incl (SY ℏ t f)) (incl g)=
    inner ℂ (incl f) (incl (SY ℏ t g)) := by
  simp only [SY,map_add,ri,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,SX_symmetric,SP_symmetric]

theorem endpoint_commutator_schwartz (ℏ t : ℝ) (hh : ℏ≠0) (f : Test) :
    SY ℏ t (SX f) - SX (SY ℏ t f)=(-I*ℏ*t) • f := by
  ext k
  have hd : Differentiable ℝ (deriv (f:ℝ→ℂ)) := fun _ => (SchwartzMap.derivCLM ℝ ℂ f).differentiableAt
  have c := endpoint_commutator ℏ t hh f (fun _ => f.differentiableAt) hd k
  have e : ⇑(SY ℏ t f)=xAfter ℏ t f := funext fun j=>SY_eval _ _ _ _ hh
  change SY ℏ t (SX f) k-xOp (SY ℏ t f) k=(-I*ℏ*t)*f k
  rw [SY_eval _ _ _ _ hh,e]
  exact c

/-- Robertson with arbitrary real centers: choosing the physical means gives
the product of the two RMS standard deviations. -/
theorem packet_endpoint_uncertainty (ℏ t a b : ℝ) (hh : 0<ℏ) (ht : 0<t)
    (f : Test) (normed : ‖incl f‖=1) :
    ℏ*t/2 ≤ ‖incl (SX f)-(a:ℂ)•incl f‖*‖incl (SY ℏ t f)-(b:ℂ)•incl f‖ := by
  let x := incl (SX f)
  let y := incl (SY ℏ t f)
  let v := incl f
  have n : inner ℂ v v = 1 := by rw [inner_self_eq_norm_sq_to_K];simp [v,normed]
  have E := congrArg (fun w : Test => inner ℂ v (incl w)) (endpoint_commutator_schwartz ℏ t hh.ne' f)
  change inner ℂ v (incl (_-_))=inner ℂ v (incl (_•_)) at E
  rw [map_sub,map_smul,inner_sub_right,inner_smul_right,n,mul_one] at E
  rw [show inner ℂ v (incl (SY ℏ t (SX f)))=inner ℂ y x from (SY_symmetric ℏ t f (SX f)).symm,
    show inner ℂ v (incl (SX (SY ℏ t f)))=inner ℂ x y from (SX_symmetric f (SY ℏ t f)).symm] at E
  have c : inner ℂ y x-inner ℂ x y=-I*ℏ*t := E
  have xre : (inner ℂ v x).im=0 := by
    have K := inner_conj_symm (𝕜:=ℂ) v x
    change (starRingEnd ℂ) (inner ℂ (incl (SX f)) (incl f))=inner ℂ v x at K
    rw [SX_symmetric] at K
    have e:=congrArg Complex.im K; simp only [Complex.conj_im] at e;linarith
  have yre : (inner ℂ v y).im=0 := by
    have K := inner_conj_symm (𝕜:=ℂ) v y
    change (starRingEnd ℂ) (inner ℂ (incl (SY ℏ t f)) (incl f))=inner ℂ v y at K
    rw [SY_symmetric] at K
    have e:=congrArg Complex.im K;simp only [Complex.conj_im] at e;linarith
  have cx:=congrArg Complex.im c
  rw [show inner ℂ y x=(starRingEnd ℂ) (inner ℂ x y) from (inner_conj_symm y x).symm] at cx
  simp only [Complex.sub_im,Complex.conj_im,Complex.mul_im,Complex.neg_im,Complex.I_im,
    Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,neg_one_mul] at cx
  have xy : (inner ℂ x y).im=ℏ*t/2 := by linarith
  have j : (inner ℂ (x-(a:ℂ)•v) (y-(b:ℂ)•v)).im=ℏ*t/2 := by
    simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,n,
      mul_one,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,add_zero,xy,yre,←SX_symmetric f f] <;> try ring
    have X : (inner ℂ x v).im=0 := by rw [show inner ℂ x v=inner ℂ v x from SX_symmetric _ _];exact xre
    rw [X];ring
  have H := (Complex.abs_im_le_norm (inner ℂ (x-(a:ℂ)•v) (y-(b:ℂ)•v))).trans (norm_inner_le_norm _ _)
  rw [j,abs_of_nonneg (by positivity)] at H
  exact H

#print axioms SX_symmetric
#print axioms SP_symmetric
#print axioms SY_symmetric
#print axioms endpoint_commutator_schwartz
#print axioms packet_endpoint_uncertainty
end
end SAQG.Causal.Section12
