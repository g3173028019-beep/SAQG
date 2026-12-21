import Gravity.CollisionRectangle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Original §28: clock interval comparisons on the genuine shared/split cuts.
The bulk density is the same integrated J_uv as in charge memory. Its positivity
and the endpoint estimate use the actual cut, not pre-bounded scalar proxies. -/
namespace SAQG.Sections.Gravity.Collision
open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

def CutRectangle.regularIntegrals (R : CutRectangle) (f : ℝ→ℝ→ℝ) : Prop :=
  (∀ u∈Icc R.u0 R.u1, IntervalIntegrable (f u) volume R.v0 R.v1) ∧
    IntervalIntegrable (fun u=>∫ v in R.v0..R.v1,f u v) volume R.u0 R.u1

theorem actual_rect_integral_mono (R : CutRectangle) (f g : ℝ→ℝ→ℝ)
    (F : R.regularIntegrals f) (G : R.regularIntegrals g)
    (H : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,f u v≤g u v) :
    R.integrate f≤R.integrate g := by
  exact intervalIntegral.integral_mono_on R.u_nonempty F.2 G.2
    (fun u U=>intervalIntegral.integral_mono_on R.v_nonempty (F.1 u U) (G.1 u U) (H u U))

theorem CutRectangle.regularIntegrals_const_mul (R : CutRectangle) (f : ℝ→ℝ→ℝ)
    (F : R.regularIntegrals f) (c : ℝ) : R.regularIntegrals (fun u v=>c*f u v) := by
  constructor
  · intro u U
    exact (F.1 u U).const_mul c
  · simp only [intervalIntegral.integral_const_mul]
    exact F.2.const_mul c

theorem CutRectangle.integrate_const_mul (R : CutRectangle) (f : ℝ→ℝ→ℝ) (c : ℝ) :
    R.integrate (fun u v=>c*f u v)=c*R.integrate f := by
  simp only [CutRectangle.integrate,intervalIntegral.integral_const_mul]

theorem actual_bulk_clock_bounds (R : CutRectangle) (r J : ℝ→ℝ→ℝ)
    (w : ℝ→ℝ) (δ l h : ℝ)
    (F : R.regularIntegrals J) (G : R.regularIntegrals (fun u v=>w (r u v)*J u v))
    (M : R.integrate J=2*δ)
    (P : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,0≤J u v)
    (L : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,l≤w (r u v))
    (H : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,w (r u v)≤h) :
    l*δ≤R.integrate (fun u v=>w (r u v)*J u v)/2 ∧
      R.integrate (fun u v=>w (r u v)*J u v)/2≤h*δ := by
  have A := actual_rect_integral_mono R _ _ (R.regularIntegrals_const_mul J F l) G
    (fun u U v V=>mul_le_mul_of_nonneg_right (L u U v V) (P u U v V))
  have B := actual_rect_integral_mono R _ _ G (R.regularIntegrals_const_mul J F h)
    (fun u U v V=>mul_le_mul_of_nonneg_right (H u U v V) (P u U v V))
  rw [R.integrate_const_mul,M] at A B
  constructor <;> linarith

theorem actual_endpoint_clock_bounds (X xp w : ℝ→ℝ) (a b l h : ℝ) (AB : a≤b)
    (DX : ∀ x∈Icc a b, HasDerivAt X (xp x) x)
    (PX : ∀ x∈Icc a b, 0≤xp x)
    (I : IntervalIntegrable xp volume a b)
    (W : IntervalIntegrable (fun x=>w x*xp x) volume a b)
    (L : ∀ x∈Icc a b,l≤w x) (H : ∀ x∈Icc a b,w x≤h) :
    l*(X b-X a)≤(∫ x in a..b,w x*xp x) ∧
      (∫ x in a..b,w x*xp x)≤h*(X b-X a) := by
  have M : (∫ x in a..b,xp x)=X b-X a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x U=>DX x (by simpa only [uIcc_of_le AB] using U)) I
  have A := intervalIntegral.integral_mono_on AB (I.const_mul l) W
    (fun x U=>mul_le_mul_of_nonneg_right (L x U) (PX x U))
  have B := intervalIntegral.integral_mono_on AB W (I.const_mul h)
    (fun x U=>mul_le_mul_of_nonneg_right (H x U) (PX x U))
  simp only [intervalIntegral.integral_const_mul,M] at A B
  exact ⟨A,B⟩

theorem actual_endpoint_change_to_charge (X xp w invX : ℝ→ℝ) (a b : ℝ)
    (AB : a≤b)
    (DX : ∀ x∈Icc a b,HasDerivAt X (xp x) x)
    (L : ∀ x∈Icc a b,invX (X x)=x)
    (XC : ContinuousOn xp (Icc a b)) (MO : MonotoneOn X (Icc a b))
    (WC : ContinuousOn (w∘invX) (Icc (X a) (X b))) :
    (∫ x in a..b,w x*xp x)=∫ z in X a..X b,w (invX z) := by
  have D : ∀ x∈[[a,b]],HasDerivAt X (xp x) x := by
    simpa only [uIcc_of_le AB] using DX
  have W : ContinuousOn (w∘invX) (X '' [[a,b]]) := by
    apply WC.mono
    rintro _ ⟨x,U,rfl⟩
    rw [uIcc_of_le AB] at U
    exact ⟨MO ⟨le_rfl,AB⟩ U U.1,MO U ⟨AB,le_rfl⟩ U.2⟩
  have X' : ContinuousOn xp [[a,b]] := by simpa only [uIcc_of_le AB] using XC
  calc
    _ = ∫ x in a..b,(w∘invX) (X x)*xp x := by
      refine intervalIntegral.integral_congr fun x U=>?_
      rw [uIcc_of_le AB] at U
      simp only [Function.comp_apply,L x U]
    _ = _ := intervalIntegral.integral_comp_mul_deriv' (f:=X) (f':=xp) (g:=w∘invX) D X' W

theorem actual_finite_clock_bounds (R : CutRectangle) (X xp w : ℝ→ℝ)
    (r J σS σP : ℝ→ℝ→ℝ) (a b l h : ℝ) (AB : a≤b)
    (DX : ∀ x∈Icc a b, HasDerivAt X (xp x) x)
    (PX : ∀ x∈Icc a b, 0≤xp x)
    (I : IntervalIntegrable xp volume a b) (W : IntervalIntegrable (fun x=>w x*xp x) volume a b)
    (F : R.regularIntegrals J) (G : R.regularIntegrals (fun u v=>w (r u v)*J u v))
    (M : X b-X a=R.integrate J/2)
    (C : beaconComparison R σS σP = (∫ x in a..b,w x*xp x) +
      R.integrate (fun u v=>w (r u v)*J u v)/2)
    (P : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,0≤J u v)
    (L1 : ∀ x∈Icc a b,l≤w x) (H1 : ∀ x∈Icc a b,w x≤h)
    (L2 : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,l≤w (r u v))
    (H2 : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,w (r u v)≤h) :
    2*l*(X b-X a)≤beaconComparison R σS σP ∧
    beaconComparison R σS σP≤2*h*(X b-X a) ∧
    (0<l→0<X b-X a→beaconRate σS R.u1 R.v1<beaconRate σP R.u1 R.v1) := by
  obtain ⟨A,B⟩ := actual_endpoint_clock_bounds X xp w a b l h AB DX PX I W L1 H1
  obtain ⟨A',B'⟩ := actual_bulk_clock_bounds R r J w (X b-X a) l h F G
    (by linarith) P L2 H2
  have Lo : 2*l*(X b-X a)≤beaconComparison R σS σP := by linarith
  refine ⟨Lo,by linarith,fun L D=>?_⟩
  have K := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num : 0<(2:ℝ)) L) D) Lo
  rw [actual_positive_affine_beacon_log] at K
  unfold beaconRate
  exact Real.exp_lt_exp.mpr (by linarith)

theorem actual_einstein_beacon_strict (R : CutRectangle) (r J σS σP : ℝ→ℝ→ℝ)
    (F a : ℝ) (F0 : 0<F) (A : 0<a) (AB : a<r R.u1 R.v1)
    (I : R.regularIntegrals J) (W : R.regularIntegrals (fun u v=>J u v/r u v))
    (P : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,0≤J u v)
    (L : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,r R.u1 R.v1≤r u v)
    (H : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,r u v≤1)
    (M : F*(r R.u1 R.v1-a)=R.integrate J/2)
    (B : beaconComparison R σS σP=Real.log (r R.u1 R.v1/a)/2+
      R.integrate (fun u v=>J u v/r u v)/(4*F)) :
    let b := r R.u1 R.v1
    let D := Real.log (b/a)
    (D+(b-a))/2≤beaconComparison R σS σP ∧
    beaconComparison R σS σP≤(D+1-Real.exp (-D))/2 ∧
      (D+1-Real.exp (-D))/2<D := by
  intro b D
  have BP : 0<b := A.trans AB
  have O := actual_rect_integral_mono R J _ I W (fun u U v V=>by
    have p : 0<r u v := BP.trans_le (L u U v V)
    apply (le_div_iff₀ p).2
    nlinarith [mul_nonneg (P u U v V) (sub_nonneg.mpr (H u U v V))])
  have T := actual_rect_integral_mono R (fun u v=>J u v/r u v) (fun u v=>b⁻¹*J u v) W
    (R.regularIntegrals_const_mul J I b⁻¹) (fun u U v V=>by
      have p : 0<r u v := BP.trans_le (L u U v V)
      rw [mul_comm,←div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (P u U v V) BP (L u U v V))
  rw [R.integrate_const_mul] at T
  have E1 : b-a≤R.integrate (fun u v=>J u v/r u v)/(2*F) := by
    apply (le_div_iff₀ (by positivity : 0<2*F)).2
    linarith
  have E2 : R.integrate (fun u v=>J u v/r u v)/(2*F)≤(b-a)/b := by
    apply (div_le_iff₀ (by positivity : 0<2*F)).2
    have E : b⁻¹*R.integrate J=(b-a)/b*(2*F) := by
      have J : R.integrate J=2*F*(b-a) := by linarith
      rw [J]
      ring
    exact T.trans_eq E
  have ED : (b-a)/b=1-Real.exp (-D) := by
    dsimp only [D]
    rw [Real.exp_neg,Real.exp_log (div_pos BP A)]
    field_simp [BP.ne',A.ne']
  have DP : 0<D := Real.log_pos ((lt_div_iff₀ A).2 (by simpa using AB))
  have LE := Real.add_one_lt_exp (x:= -D) (by linarith)
  rw [ED] at E2
  have BE : beaconComparison R σS σP=(D+R.integrate (fun u v=>J u v/r u v)/(2*F))/2 := by
    rw [B]
    ring
  rw [BE]
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms actual_bulk_clock_bounds
#print axioms actual_endpoint_clock_bounds
#print axioms actual_endpoint_change_to_charge
#print axioms actual_finite_clock_bounds
#print axioms actual_einstein_beacon_strict
end
end SAQG.Sections.Gravity.Collision
