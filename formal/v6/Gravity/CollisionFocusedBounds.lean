import Gravity.CollisionFieldEvolution
import Gravity.CollisionBeaconBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Original §28 parallel affine pencil monotonicity and strict monotone-weight
comparison; actual ray histories and their true Hilbert source are retained. -/
namespace SAQG.Sections.Gravity.Collision
open Set Filter MeasureTheory
open scoped Interval Topology
noncomputable section

theorem actual_focusing_weighted_ray_derivative
    (G : ClockLaw) (r rp : ℝ→ℝ) (t rpp J : ℝ)
    (R : 0<r t) (A : HasDerivAt r (rp t) t) (B : HasDerivAt rp rpp t)
    (E : -(G.Xp (r t)*rpp)+(G.Z (r t)-G.Xpp (r t))*(rp t)^2=J/2) :
    HasDerivAt (fun s=>Real.exp (-clockPrimitive G.Z G.Xp (r s))*G.Xp (r s)*rp s)
      (-(Real.exp (-clockPrimitive G.Z G.Xp (r t))*J)/2) t := by
  have CX : ContinuousOn G.Xp (Ioi 0) := fun x X=>(G.dxp x X).continuousAt.continuousWithinAt
  have CZ : ContinuousOn G.Z (Ioi 0) := fun x X=>(G.dz x X).continuousAt.continuousWithinAt
  have P := actual_clock_primitive_derivative G.Z G.Xp CZ CX G.xp_pos _ R
  have EP := ((P.comp t A).neg).exp
  have X := (G.dxp _ R).comp t A
  have T := (EP.mul X).mul B
  change HasDerivAt (fun s=>Real.exp (-clockPrimitive G.Z G.Xp (r s))*G.Xp (r s)*rp s) _ t at T
  convert T using 1
  simp only [Pi.mul_apply,Pi.neg_apply,Function.comp_apply]
  have X0 := (G.xp_pos _ R).ne'
  field_simp [X0]
  ring_nf at E ⊢
  linear_combination 2*E

theorem actual_parallel_affine_pencil_area_nonincreasing
    (G : ClockLaw) (r rp rpp J : ℝ→ℝ) (a b : ℝ) (AB : a≤b)
    (P : ∀ t∈Icc a b,0<r t) (N : ∀ t∈Icc a b,0≤J t)
    (A : ∀ t∈Icc a b,HasDerivAt r (rp t) t)
    (B : ∀ t∈Icc a b,HasDerivAt rp (rpp t) t)
    (E : ∀ t∈Icc a b,-(G.Xp (r t)*rpp t)+(G.Z (r t)-G.Xpp (r t))*(rp t)^2=J t/2)
    (Z : rp a=0) : AntitoneOn r (Icc a b) := by
  let f := fun s=>Real.exp (-clockPrimitive G.Z G.Xp (r s))*G.Xp (r s)*rp s
  have F (t : ℝ) (T : t∈Icc a b) :
      HasDerivAt f (-(Real.exp (-clockPrimitive G.Z G.Xp (r t))*J t)/2) t :=
    actual_focusing_weighted_ray_derivative G r rp t (rpp t) (J t)
      (P t T) (A t T) (B t T) (E t T)
  have AF : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t T=>(F t T).continuousAt.continuousWithinAt
    · exact fun t T=>(F t (interior_subset T)).differentiableAt.differentiableWithinAt
    · intro t T
      rw [(F t (interior_subset T)).deriv]
      have J0 := N t (interior_subset T)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le J0)) (by norm_num)
  have Np (t : ℝ) (T : t∈Icc a b) : rp t≤0 := by
    have K := AF ⟨le_rfl,AB⟩ T T.1
    have F0 : f a=0 := by simp [f,Z]
    rw [F0] at K
    have M := mul_pos (Real.exp_pos (-clockPrimitive G.Z G.Xp (r t))) (G.xp_pos _ (P t T))
    exact nonpos_of_mul_nonpos_right K M
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun t T=>(A t T).continuousAt.continuousWithinAt
  · exact fun t T=>(A t (interior_subset T)).differentiableAt.differentiableWithinAt
  · exact fun t T=>(A t (interior_subset T)).deriv ▸ Np t (interior_subset T)

theorem actual_sampled_rectangle_past_area_bounds (R : CutRectangle) (r : ℝ→ℝ→ℝ)
    (A : ∀ v∈Icc R.v0 R.v1,AntitoneOn (fun u=>r u v) (Icc R.u0 R.u1))
    (B : ∀ u∈Icc R.u0 R.u1,AntitoneOn (r u) (Icc R.v0 R.v1))
    (Z : r R.u0 R.v0=1) :
    ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,r R.u1 R.v1≤r u v ∧ r u v≤1 := by
  intro u U v V
  have U0 : R.u0∈Icc R.u0 R.u1 := ⟨le_rfl,R.u_nonempty⟩
  have U1 : R.u1∈Icc R.u0 R.u1 := ⟨R.u_nonempty,le_rfl⟩
  have V0 : R.v0∈Icc R.v0 R.v1 := ⟨le_rfl,R.v_nonempty⟩
  have V1 : R.v1∈Icc R.v0 R.v1 := ⟨R.v_nonempty,le_rfl⟩
  exact ⟨(B _ U1 V V1 V.2).trans (A _ V U U1 U.2),
    ((A _ V U0 U U.1).trans (B _ U0 V0 V V.1)).trans_eq Z⟩

/-- Strictness in the endpoint integral follows from strictly different
weights throughout the interior, while the true bulk only uses a weak bound. -/
theorem actual_decreasing_weight_beacon_strict
    (R : CutRectangle) (X xp w : ℝ→ℝ) (r J σS σP : ℝ→ℝ→ℝ) (a b : ℝ)
    (AB : a<b) (D : ∀ x∈Icc a b,HasDerivAt X (xp x) x)
    (P : ∀ x∈Icc a b,0<xp x) (C : ContinuousOn xp (Icc a b))
    (W : ContinuousOn w (Icc a b)) (DW : StrictAntiOn w (Icc a 1))
    (B1 : b≤1) (T : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,r u v∈Icc b 1)
    (JN : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,0≤J u v)
    (I : R.regularIntegrals J) (V : R.regularIntegrals (fun u v=>w (r u v)*J u v))
    (M : X b-X a=R.integrate J/2)
    (E : beaconComparison R σS σP = (∫ x in a..b,w x*xp x)+
      R.integrate (fun u v=>w (r u v)*J u v)/2) :
    beaconComparison R σS σP<2*(∫ x in a..b,w x*xp x) := by
  have K : (∫ x in a..b,xp x)=X b-X a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x U=>D x (by simpa only [uIcc_of_le AB.le] using U)) (C.intervalIntegrable_of_Icc AB.le)
  have Bulk : R.integrate (fun u v=>w (r u v)*J u v)/2≤w b*(X b-X a) := by
    have L := actual_rect_integral_mono R _ _ V (R.regularIntegrals_const_mul J I (w b))
      (fun u U v V=>mul_le_mul_of_nonneg_right
        (DW.antitoneOn ⟨AB.le,B1⟩ ⟨AB.le.trans (T u U v V).1,(T u U v V).2⟩ (T u U v V).1)
        (JN u U v V))
    have MM : R.integrate J=2*(X b-X a) := by linarith
    rw [R.integrate_const_mul,MM] at L
    linarith
  have End : w b*(X b-X a)<(∫ x in a..b,w x*xp x) := by
    rw [←K,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    · exact AB
    · exact continuousOn_const.mul C
    · exact W.mul C
    · intro x U
      have Cx : x∈Icc a b := Ioc_subset_Icc_self U
      exact mul_le_mul_of_nonneg_right
        (DW.antitoneOn ⟨Cx.1,Cx.2.trans B1⟩ ⟨AB.le,B1⟩ Cx.2) (P x Cx).le
    · obtain ⟨x,X,Y⟩ := exists_between AB
      exact ⟨x,⟨X.le,Y.le⟩,mul_lt_mul_of_pos_right
        (DW ⟨X.le,Y.le.trans B1⟩ ⟨AB.le,B1⟩ Y) (P x ⟨X.le,Y.le⟩)⟩
  linarith

theorem actual_increasing_weight_beacon_strict
    (R : CutRectangle) (X xp w : ℝ→ℝ) (r J σS σP : ℝ→ℝ→ℝ) (a b : ℝ)
    (AB : a<b) (D : ∀ x∈Icc a b,HasDerivAt X (xp x) x)
    (P : ∀ x∈Icc a b,0<xp x) (C : ContinuousOn xp (Icc a b))
    (W : ContinuousOn w (Icc a b)) (DW : StrictMonoOn w (Icc a 1))
    (B1 : b≤1) (T : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,r u v∈Icc b 1)
    (JN : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,0≤J u v)
    (I : R.regularIntegrals J) (V : R.regularIntegrals (fun u v=>w (r u v)*J u v))
    (M : X b-X a=R.integrate J/2)
    (E : beaconComparison R σS σP = (∫ x in a..b,w x*xp x)+
      R.integrate (fun u v=>w (r u v)*J u v)/2) :
    2*(∫ x in a..b,w x*xp x)<beaconComparison R σS σP := by
  have WF : StrictAntiOn (fun x=> -w x) (Icc a 1) :=
    fun x A y B K=>neg_lt_neg (DW A B K)
  have V' : R.regularIntegrals (fun u v=> -w (r u v)*J u v) := by
    simpa only [neg_mul,one_mul] using R.regularIntegrals_const_mul _ V (-1)
  have EB : beaconComparison R σP σS=(∫ x in a..b,-w x*xp x)+
      R.integrate (fun u v=> -w (r u v)*J u v)/2 := by
    rw [actual_positive_affine_beacon_log] at E ⊢
    simp only [neg_mul,intervalIntegral.integral_neg,CutRectangle.integrate]
    unfold CutRectangle.integrate at E
    linarith
  have T' := actual_decreasing_weight_beacon_strict R X xp (fun x=> -w x) r J σP σS a b
    AB D P C W.neg WF B1 T JN I V' M EB
  rw [actual_positive_affine_beacon_log] at T' ⊢
  simp only [neg_mul,intervalIntegral.integral_neg] at T'
  linarith

/-- A universal translated-charge increment on an open family can require
constant X' without assuming that arbitrary collision histories exist. -/
theorem universal_charge_increment_forces_same_derivative
    (X : ℝ→ℝ) (a b A B : ℝ)
    (DA : HasDerivAt X A a) (DB : HasDerivAt X B b)
    (H : (fun δ=>X (a+δ)-X a)=ᶠ[𝓝 0]fun δ=>X (b+δ)-X b) : A=B := by
  have D₁ := (DA.comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add a) (by simp)).sub_const (X a)
  have D₂ := (DB.comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add b) (by simp)).sub_const (X b)
  have L : HasDerivAt (fun δ=>X (a+δ)-X a) A 0 := by simpa only [Function.comp_apply,id_eq,mul_one] using D₁
  have R : HasDerivAt (fun δ=>X (a+δ)-X a) B 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ H
    simpa only [Function.comp_apply,id_eq,mul_one] using D₂
  exact L.deriv.symm.trans R.deriv

/-- A constant late charge increment really is a constant physical area
increment for linear X, without asserting that either individual area stops. -/
theorem actual_linear_charge_late_constant (F c rS rP δ : ℝ) (F0 : 0<F)
    (D : (F*rS+c)-(F*rP+c)=δ) : rS-rP=δ/F := by
  apply (eq_div_iff F0.ne').2
  linarith

/-- The extrema needed in the true two-measure comparison are attained
on the regular positive sampled range. Strictly positive Z gives a
strictly positive measured lower weight, not a fitted lower constant. -/
theorem actual_positive_clock_weight_extrema (G : ClockLaw) (a b : ℝ)
    (A : 0<a) (B : a≤b) (Z : ∀ r∈Icc a b,0<G.Z r) :
    ∃ m∈Icc a b, ∃ n∈Icc a b,
      0<clockWeight G.Z G.Xp m ∧
      ∀ r∈Icc a b,clockWeight G.Z G.Xp m≤clockWeight G.Z G.Xp r ∧
        clockWeight G.Z G.Xp r≤clockWeight G.Z G.Xp n := by
  have H (r : ℝ) (R : r∈Icc a b) : 0<r := A.trans_le R.1
  have W : ContinuousOn (clockWeight G.Z G.Xp) (Icc a b) := by
    apply ContinuousOn.div
    · exact fun x X=>(G.dz x (H x X)).continuousAt.continuousWithinAt
    · exact (show ContinuousOn G.Xp (Icc a b) from
        fun x X=>(G.dxp x (H x X)).continuousAt.continuousWithinAt).pow 2
    · intro x X
      exact pow_ne_zero 2 (G.xp_pos x (H x X)).ne'
  obtain ⟨m,M,Lo⟩ := isCompact_Icc.exists_isMinOn ⟨a,le_rfl,B⟩ W
  obtain ⟨n,N,Hi⟩ := isCompact_Icc.exists_isMaxOn ⟨a,le_rfl,B⟩ W
  exact ⟨m,M,n,N,div_pos (Z m M) (pow_pos (G.xp_pos m (H m M)) 2),
    fun x X=>⟨Lo X,Hi X⟩⟩

#print axioms actual_focusing_weighted_ray_derivative
#print axioms actual_parallel_affine_pencil_area_nonincreasing
#print axioms actual_sampled_rectangle_past_area_bounds
#print axioms actual_positive_clock_weight_extrema
#print axioms actual_decreasing_weight_beacon_strict
#print axioms actual_increasing_weight_beacon_strict
#print axioms universal_charge_increment_forces_same_derivative
#print axioms actual_linear_charge_late_constant
end
end SAQG.Sections.Gravity.Collision
