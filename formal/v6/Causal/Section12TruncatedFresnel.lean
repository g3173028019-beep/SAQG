import Causal.Fresnel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Source lines 3924–3939. Genuine Abel integral on the half-line in units
of the signed quadratic fluctuation width, and the entire error function's
straight-segment definition. The Abel limit precedes the shrinking boundary
distance. No oscillatory integral at zero damping is treated as absolutely
integrable. -/
namespace SAQG.Causal.Section12
open MeasureTheory Complex Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000
def abelGauss (e t : ℝ) : ℂ := Complex.exp (-((e:ℂ)+I)*(t:ℂ)^2)
def truncRatio (e w : ℝ) : ℂ :=
  (∫ t in Ioi (-w), abelGauss e t)/(∫ t : ℝ, abelGauss e t)
def den (e : ℝ) : ℂ := ((Real.pi:ℂ)/((e:ℂ)+I))^(1/2:ℂ)
def prim (e w : ℝ) : ℂ := ∫ t in 0..w, abelGauss e t

theorem truncated_damped {e : ℝ} (h : 0<e) (w : ℝ) :
    truncRatio e w=1/2+prim e w/den e := by
  have he : 0<((e:ℂ)+I).re := by simpa using h
  have hi : Integrable (abelGauss e) := integrable_cexp_neg_mul_sq he
  have nz : (e:ℂ)+I ≠ 0 := by intro z; have x:=congrArg Complex.im z; simpa using x
  have ne : den e ≠0 := by
    unfold den;rw [Ne,Complex.cpow_eq_zero_iff,not_and_or];exact Or.inl (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) nz)
  have f := intervalIntegral.integral_interval_add_Ioi (a := -w) (b := (0:ℝ)) hi.integrableOn hi.integrableOn
  have ref := intervalIntegral.integral_comp_neg (abelGauss e) (a:=0) (b:=w)
  have rev : (∫ t in -w..(0:ℝ), abelGauss e t)=prim e w := by
    simpa only [neg_zero,abelGauss,Complex.ofReal_neg,even_two.neg_pow,prim] using ref.symm
  unfold truncRatio
  rw [← f,rev,show (∫ t in Ioi (0:ℝ), abelGauss e t)=den e/2 from integral_gaussian_complex_Ioi he,
    show (∫ t : ℝ, abelGauss e t)=den e from integral_gaussian_complex he] <;> try rfl
  all_goals field_simp;try ring

private theorem prim_cont : Continuous (Function.uncurry prim) := by
  let f : (ℝ×ℝ)→ℝ→ℂ := fun u t => abelGauss u.1 t
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=f) (by unfold Function.uncurry f abelGauss;fun_prop) continuous_snd

def quarterTurn : ℂ := Complex.exp ((Real.pi:ℂ)/4*I)
theorem quarter_sq : quarterTurn^2=I := by
  unfold quarterTurn
  rw [pow_two,← Complex.exp_add,show (Real.pi:ℂ)/4*I+Real.pi/4*I=(Real.pi:ℂ)/2*I by ring]
  exact Complex.exp_pi_div_two_mul_I

def erfAlong (z : ℂ) : ℂ := 2*z/(Real.sqrt Real.pi:ℂ)*
  ∫ t : ℝ in 0..1, Complex.exp (-(t*z)^2)

theorem den_zero : den 0=((Real.sqrt Real.pi:ℝ):ℂ)/quarterTurn := by
  have hπ : (Real.pi:ℂ)^(1/2:ℂ)=(Real.sqrt Real.pi:ℂ) := by
    have r:=Complex.ofReal_cpow Real.pi_pos.le (1/2:ℝ)
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
      ←Real.sqrt_eq_rpow] using r.symm
  unfold den quarterTurn
  simp only [Complex.ofReal_zero,zero_add,show (Real.pi:ℂ)/I=Real.pi*(-I) by simp [div_eq_mul_inv]]
  rw [Complex.ofReal_mul_cpow Real.pi_pos.le,hπ,Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero),
    Complex.log_neg_I, show ((Real.sqrt Real.pi:ℂ)/cexp ((Real.pi:ℂ)/4*I)) = (Real.sqrt Real.pi:ℂ)*cexp (-((Real.pi:ℂ)/4*I)) by rw [div_eq_mul_inv, Complex.exp_neg]]
  congr 2
  ring

theorem truncated_abel_exact (w : ℝ) :
    Tendsto (fun e => truncRatio e w) (𝓝[>] 0)
      (𝓝 ((1+erfAlong (quarterTurn*w))/2)) := by
  have z : (Real.pi:ℂ)/I ∈ Complex.slitPlane := by right; simp [Complex.div_I,Real.pi_ne_zero]
  have d : ContinuousAt den 0 := by
    unfold den
    let q : ℝ→ℂ := fun e => (Real.pi:ℂ)/((e:ℂ)+I)
    have qC : ContinuousAt q 0 := by unfold q;fun_prop (disch := simp)
    have qZ : q 0 ∈ Complex.slitPlane := by simpa [q] using z
    exact ContinuousAt.comp' (continuousAt_cpow_const qZ (b:=(1/2:ℂ))) qC
  have nz : den 0≠0 := by
    rw [den_zero]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') (Complex.exp_ne_zero _)
  have C : ContinuousAt (fun e : ℝ => (1:ℂ)/2+prim e w/den e) 0 :=
    continuousAt_const.add (((prim_cont.comp (continuous_id.prodMk continuous_const)).continuousAt).div d nz)
  have S := intervalIntegral.smul_integral_comp_mul_right (abelGauss 0) (a:=0) (b:=1) w
  have A : prim 0 w = (w:ℂ)*∫ t : ℝ in 0..1, Complex.exp (-(t*(quarterTurn*w))^2) := by
    have ex (t : ℝ) : abelGauss 0 (t*w)=Complex.exp (-(t*(quarterTurn*w))^2) := by
      unfold abelGauss
      simp only [Complex.ofReal_zero,zero_add,Complex.ofReal_mul]
      apply congrArg Complex.exp
      simp only [mul_pow,quarter_sq];ring
    simp only [zero_mul,one_mul,ex,Complex.real_smul] at S
    exact S.symm
  have eq : (1:ℂ)/2+prim 0 w/den 0=(1+erfAlong (quarterTurn*w))/2 := by
    rw [A,den_zero]; unfold erfAlong
    field_simp [Complex.exp_ne_zero,quarterTurn,(Real.sqrt_pos.mpr Real.pi_pos).ne']
    <;> ring
  rw [← eq]
  apply (C.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (truncated_damped he w).symm

theorem short_step_half (Dcrit : ℝ) :
    Tendsto (fun D : ℝ => (1+erfAlong (quarterTurn*(Real.sqrt (D/(2*Dcrit)):ℂ)))/2)
      (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℂ)) := by
  have f : Continuous erfAlong := by
    unfold erfAlong
    apply Continuous.mul
    · fun_prop
    · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      unfold Function.uncurry;fun_prop
  have g : Continuous (fun D : ℝ => (1+erfAlong (quarterTurn*(Real.sqrt (D/(2*Dcrit)):ℂ)))/2) := by fun_prop
  have G := (@Continuous.continuousAt _ _ _ _ _ 0 g).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ))
  simp only [zero_div,Real.sqrt_zero,Complex.ofReal_zero,mul_zero,erfAlong,zero_mul,add_zero] at G
  exact G

#print axioms truncated_damped
#print axioms den_zero
#print axioms truncated_abel_exact
#print axioms short_step_half
end
end SAQG.Causal.Section12
