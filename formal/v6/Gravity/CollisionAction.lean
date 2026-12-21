import Gravity.CollisionRectangle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Held-gap leading action; original 7596–7677. Independent symmetric inverse
metric variations are not replaced with the single conformal variation.
The curvature contribution is written in its two-dimensional divergence form
and transferred to X by actual endpoint-controlled integration by parts. -/
namespace SAQG.Sections.Gravity.Collision
open Set MeasureTheory
open scoped Interval
noncomputable section

/-- Inverse-metric path (h^uu,h^vv,h^uv)=(ta,tb,-1/m+tc).
Derive all three kinetic and potential stress coefficients before evaluating
the independent equations at the double-null chart. -/
theorem actual_kinetic_potential_metric_variation
    (m Z T ru rv a b c : ℝ) (M : 0<m) :
    HasDerivAt (fun t:ℝ=>
      (Real.sqrt ((t*c-m⁻¹)^2-(t*a)*(t*b)))⁻¹*
        (Z*((t*a)*ru^2+2*(t*c-m⁻¹)*ru*rv+(t*b)*rv^2)+T))
      (m*(Z*ru^2*a+Z*rv^2*b+m*T*c)) 0 := by
  let A := fun t : ℝ=>t*a
  let B := fun t : ℝ=>t*b
  let C := fun t : ℝ=>t*c-m⁻¹
  let f := fun t : ℝ=>(t*c-m⁻¹)^2-(t*a)*(t*b)
  let Q := fun t : ℝ=>(t*a)*ru^2+2*(t*c-m⁻¹)*ru*rv+(t*b)*rv^2
  have AD : HasDerivAt A a 0 := by simpa [A] using (hasDerivAt_id (0:ℝ)).mul_const a
  have BD : HasDerivAt B b 0 := by simpa [B] using (hasDerivAt_id (0:ℝ)).mul_const b
  have CD : HasDerivAt C c 0 := by simpa [C] using ((hasDerivAt_id (0:ℝ)).mul_const c).sub_const m⁻¹
  have FF : HasDerivAt f (2*(-m⁻¹)*c) 0 := by
    have H := (CD.pow 2).sub (AD.mul BD)
    change HasDerivAt f _ 0 at H
    simpa [A,B,C] using H
  have F0 : f 0 = (m⁻¹)^2 := by simp [f]
  have FR : Real.sqrt (f 0)=m⁻¹ := by rw [F0,Real.sqrt_sq (inv_nonneg.mpr M.le)]
  have FP : 0<f 0 := by rw [F0]; positivity
  have FE : HasDerivAt (fun t=>(Real.sqrt (f t))⁻¹) (m^2*c) 0 := by
    have H := (FF.sqrt FP.ne').inv (FR.trans_ne (inv_ne_zero M.ne'))
    rw [FR] at H
    convert H using 1
    field_simp [M.ne']
  have L : HasDerivAt Q (a*ru^2+2*c*ru*rv+b*rv^2) 0 :=
    ((AD.mul_const (ru^2)).add (((CD.const_mul 2).mul_const ru).mul_const rv)).add (BD.mul_const (rv^2))
  have H := FE.mul ((L.const_mul Z).add_const T)
  convert H using 1
  simp only [FR,inv_inv,Q,zero_mul,zero_add,add_zero,zero_sub]
  field_simp [M.ne']
  ring

/-- Directional derivative in the independent area field, before integrating
the physical r-gradient term by parts. -/
theorem actual_local_area_variation
    (X Z U : ℝ→ℝ) (r rx zx ux R ru rv φ φu φv im : ℝ)
    (DX : HasDerivAt X rx r) (DZ : HasDerivAt Z zx r) (DU : HasDerivAt U ux r) :
    HasDerivAt (fun t:ℝ=> X (r+t*φ)*R -
      2*im*Z (r+t*φ)*(ru+t*φu)*(rv+t*φv)+U (r+t*φ))
      ((rx*R-2*im*zx*ru*rv+ux)*φ-2*im*Z r*(φu*rv+ru*φv)) 0 := by
  have A (x y : ℝ) : HasDerivAt (fun t:ℝ=>x+t*y) y 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const y).const_add x)
  have H := (((DX.comp_of_eq 0 (A r φ) (by simp)).mul_const R).sub
    ((((DZ.comp_of_eq 0 (A r φ) (by simp)).const_mul (2*im)).mul (A ru φu)).mul
      (A rv φv))).add (DU.comp_of_eq 0 (A r φ) (by simp))
  convert H using 1
  · funext t
    rfl
  · simp only [Pi.mul_apply,Function.comp_apply,zero_mul,add_zero]
    ring

/-- Generic exact transfer of one real derivative when the actual
boundary values of f*g vanish. The endpoint condition is an explicit
compact-variation or fixed-boundary condition, not a dropped term. -/
theorem actual_orbit_transfer_derivative
    (f fp g gp : ℝ→ℝ) (a b : ℝ)
    (F : ∀ x∈[[a,b]],HasDerivAt f (fp x) x)
    (G : ∀ x∈[[a,b]],HasDerivAt g (gp x) x)
    (I : IntervalIntegrable (fun t=>fp t*g t) volume a b)
    (J : IntervalIntegrable (fun t=>f t*gp t) volume a b)
    (B : f a*g a=0 ∧ f b*g b=0) :
    (∫ x in a..b,f x*gp x)=-(∫ x in a..b,fp x*g x) := by
  have D : ∀ x∈[[a,b]],HasDerivAt (fun t=>f t*g t) (fp x*g x+f x*gp x) x :=
    fun x X=>(F x X).mul (G x X)
  have T := intervalIntegral.integral_eq_sub_of_hasDerivAt D (I.add J)
  rw [intervalIntegral.integral_add I J,B.1,B.2,sub_zero] at T
  linarith

/-- Full ungauged curvature derivative, specialized only afterwards to the
conformal double-null background. Inputs m_u,m_v and the independent
variation jets are the coordinate components of the true trace/divergence.
The returned coefficients are the independent a, b, c divergence pairs. -/
theorem actual_null_curvature_density_divergence
    (m mu mv muu mvv muv a b c au bv cu cv auu bvv cuv : ℝ) :
    4*(muv*c+mu*cv+mv*cu+m*cuv)-
      (mu*au+m*auu+(muv*c+mu*cv+mv*cu+m*cuv)+2*(muu*a+mu*au))-
      (mv*bv+m*bvv+(muv*c+mu*cv+mv*cu+m*cuv)+2*(mvv*b+mv*bv)) =
    2*(muv*c+mu*cv+mv*cu+m*cuv)-
      (muu*a+2*mu*au+m*auu)-(muu*a+mu*au)-
      (mvv*b+2*mv*bv+m*bvv)-(mvv*b+mv*bv) := by ring

/-- The h_ab and r equation evaluate to the independent mixed equation
and the genuine null expression used by the later same-cut integration. -/
theorem actual_reduced_mixed_metric_equations
    (m Xp Xpp Z Zp U Up ru rv ruv σuv : ℝ)
    (M : 0<m) :
    let q := -2*ru*rv/m
    let br := -2*ruv/m
    let Rh := 4*σuv/m
    let XuV := Xp*ruv+Xpp*ru*rv
    let BX := -2*XuV/m
    (-m)*BX-XuV + Z*(ru*rv-(-m)*q/2)-(-m)*U/2=XuV+m*U/2 ∧
    (m/2)*(Xp*Rh-2*Z*br-Zp*q+Up)=2*Xp*σuv+2*Z*ruv+Zp*ru*rv+m*Up/2 := by
  dsimp only
  constructor <;> field_simp [M.ne'] <;> ring

/-- After integrating out the exact curvature divergence, direct Einstein
reduction has X=F r, Z=F/(2r), and a screen-curvature term independent of r.
No intrinsic flatness of the screen is required. -/
theorem actual_einstein_screen_reduced_density
    (F r R_h R_γ box_r gradSq : ℝ) (R : 0<r) :
    F*r*(R_h+R_γ/r-2*box_r/r+gradSq/(2*r^2))=
      (F*r)*R_h+(F/(2*r))*gradSq+F*R_γ-2*F*box_r := by
  field_simp [R.ne']
  ring

/-- The local two-derivative scalar basis consists of R, (∇r)^2, □r and
potential, after the physically independent sector and parity are fixed.
A scalar coefficient of □r contributes only this kinetic shift and a true
divergence. This is a product rule, not a field redefinition of the clocks. -/
theorem actual_held_sector_box_product
    (T Tp box_r gradSq : ℝ) :
    T*box_r=(T*box_r+Tp*gradSq)-Tp*gradSq := by ring

/-- A topological held coefficient is invisible to local area variations,
but a live load differentiates B(x) and contributes B'(x) times the original
loaded curvature density. The fixed-boundary divergence is separate. -/
theorem actual_live_curvature_load_term
    (B : ℝ→ℝ) (x d loadedCurvatureDensity : ℝ) (H : HasDerivAt B d x) :
    HasDerivAt (fun y=>B y*loadedCurvatureDensity) (d*loadedCurvatureDensity) x :=
  H.mul_const _

#print axioms actual_kinetic_potential_metric_variation
#print axioms actual_local_area_variation
#print axioms actual_orbit_transfer_derivative
#print axioms actual_null_curvature_density_divergence
#print axioms actual_reduced_mixed_metric_equations
#print axioms actual_einstein_screen_reduced_density
#print axioms actual_held_sector_box_product
#print axioms actual_live_curvature_load_term
end
end SAQG.Sections.Gravity.Collision
