import Dynamics.PairSpectrum
import Dynamics.LoadedPair
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! §15.5 dsp:shift. The exact unequal-mass comparison is strict
on any one positive unequal pair. The reflected inverse square is
monotone in centered radius squared; no additional mass model is
introduced. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 640000

private def invSquare (a b u : ℝ) : ℝ := ((mix u a b)⁻¹)^2
private def reflectedInvSquare (a b u : ℝ) : ℝ := (invSquare a b u+invSquare a b (1-u))/2
private def centeredSquare (u : ℝ) : ℝ := (u-1/2)^2
private def radialMassSquare (a b w : ℝ) : ℝ :=
  let c := (a+b)/2
  let d := b-a
  (c^2+d^2*w)/(c^2-d^2*w)^2

private theorem positive_radial_denominator (a b w : ℝ) (A : 0<a) (B : 0<b) (W : w≤1/4) :
    0<((a+b)/2)^2-(b-a)^2*w := by
  have H := mul_le_mul_of_nonneg_left W (sq_nonneg (b-a))
  nlinarith [mul_pos A B]

private theorem reflected_inverse_square_radial (a b u : ℝ) (A : 0<a) (B : 0<b) (U : u∈Icc (0:ℝ) 1) :
    reflectedInvSquare a b u=radialMassSquare a b (centeredSquare u) := by
  have R : 1-u∈Icc (0:ℝ) 1 := ⟨by linarith [U.2],by linarith [U.1]⟩
  let p := mix u a b
  let q := mix (1-u) a b
  let c := (a+b)/2
  let d := b-a
  let w := centeredSquare u
  have p0 : p≠0 := (mix_pos a b u A B U).ne'
  have q0 : q≠0 := (mix_pos a b (1-u) A B R).ne'
  have h : p*q=c^2-d^2*w := by unfold p q c d w centeredSquare mix; ring
  have j : q^2+p^2=2*(c^2+d^2*w) := by unfold p q c d w centeredSquare mix; ring
  change ((p⁻¹)^2+(q⁻¹)^2)/2=(c^2+d^2*w)/(c^2-d^2*w)^2
  calc
    _ = (q^2+p^2)/(2*(p*q)^2) := by field_simp [p0,q0]
    _ = _ := by
      rw [h,j]
      exact mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)

private theorem radial_mass_monotone (a b : ℝ) (A : 0<a) (B : 0<b) :
    MonotoneOn (radialMassSquare a b) (Icc (0:ℝ) (1/4)) := by
  intro u U v V uv
  let c := (a+b)/2
  let d := b-a
  have hu : 0<c^2-d^2*u := positive_radial_denominator a b u A B U.2
  have hv : 0<c^2-d^2*v := positive_radial_denominator a b v A B V.2
  have k := mul_le_mul_of_nonneg_left uv (sq_nonneg d)
  have J : (c^2-d^2*v)^2≤(c^2-d^2*u)^2 :=
    pow_le_pow_left₀ hv.le (sub_le_sub_left k _) 2
  change (c^2+d^2*u)/(c^2-d^2*u)^2≤(c^2+d^2*v)/(c^2-d^2*v)^2
  exact (div_le_div_of_nonneg_right (add_le_add_right k (c^2)) (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity [V.1]) (sq_pos_of_pos hv) J)

private theorem radial_mass_strict (a b : ℝ) (A : 0<a) (B : 0<b) (N : a≠b) :
    StrictMonoOn (radialMassSquare a b) (Icc (0:ℝ) (1/4)) := by
  intro u U v V uv
  let c := (a+b)/2
  let d := b-a
  have hu : 0<c^2-d^2*u := positive_radial_denominator a b u A B U.2
  have hv : 0<c^2-d^2*v := positive_radial_denominator a b v A B V.2
  have k := mul_lt_mul_of_pos_left uv (sq_pos_of_ne_zero (show d≠0 from sub_ne_zero.2 N.symm))
  have J : (c^2-d^2*v)^2≤(c^2-d^2*u)^2 :=
    pow_le_pow_left₀ hv.le (sub_le_sub_left k.le _) 2
  change (c^2+d^2*u)/(c^2-d^2*u)^2<(c^2+d^2*v)/(c^2-d^2*v)^2
  exact (div_lt_div_of_pos_right (add_lt_add_right k (c^2)) (sq_pos_of_pos hu)).trans_le
    (div_le_div_of_nonneg_left (by positivity [V.1]) (sq_pos_of_pos hv) J)

private theorem centered_square_mem {u : ℝ} (U : u∈Icc (0:ℝ) 1) :
    centeredSquare u∈Icc (0:ℝ) (1/4) := by
  refine ⟨sq_nonneg _,?_⟩
  unfold centeredSquare
  nlinarith [mul_nonneg U.1 (sub_nonneg.mpr U.2)]

theorem actual_pair_offset_inverse_square (a b : ℝ) (A : 0<a) (B : 0<b) :
    (∫ u in (0:ℝ)..1, invSquare a b u)=1/(a*b) := by
  by_cases E : a=b
  · subst b
    have Q (u : ℝ) : mix u a a=a := by unfold mix; ring
    simp only [invSquare,Q]
    rw [intervalIntegral.integral_const]
    norm_num [smul_eq_mul]
    ring
  let d := b-a
  let F := fun u => -(mix u a b)⁻¹/d
  have D (u : ℝ) (U : u∈Icc (0:ℝ) 1) : HasDerivAt F (invSquare a b u) u := by
    have J : HasDerivAt (mix · a b) d u := by
      convert ((hasDerivAt_id u).const_mul d).const_add a using 1
      · funext t
        unfold mix d
        simp only [id_eq]
        ring
      · simp only [mul_one]
    have H := (((J.inv (mix_pos a b u A B U).ne').neg).div_const d)
    convert H using 1
    unfold invSquare d
    field_simp [(mix_pos a b u A B U).ne',sub_ne_zero.2 (Ne.symm E)]
  have C : ContinuousOn (invSquare a b) (Icc (0:ℝ) 1) := by
    have Q : Continuous (mix · a b) := by unfold mix; fun_prop
    exact (Q.continuousOn.inv₀ (fun u U => (mix_pos a b u A B U).ne')).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun u U => (D u U).continuousAt.continuousWithinAt)
    (fun u U => D u (Ioo_subset_Icc_self U)) (C.intervalIntegrable_of_Icc zero_le_one)]
  norm_num [F,mix]
  unfold d
  field_simp [A.ne',B.ne',sub_ne_zero.2 (Ne.symm E)]
  ring

private theorem parameter_average :
    (∫ u in (0:ℝ)..1, parameterFraction u)=1/6 := by
  let f := fun u : ℝ => u^2/2-u^3/3
  have J (u : ℝ) : HasDerivAt f (parameterFraction u) u := by
    have P := (((hasDerivAt_id u).pow 2).div_const 2).sub (((hasDerivAt_id u).pow 3).div_const 3)
    convert P using 1
    · funext t
      rfl
    · norm_num [Pi.pow_apply,id_eq,parameterFraction]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => J u)
    ((show Continuous parameterFraction from by unfold parameterFraction; fun_prop).intervalIntegrable _ _)]
  norm_num [f]

private theorem commuting_reflection_preserves (f : ℝ→ℝ) :
    (∫ u in (0:ℝ)..1, f (1-u))=∫ u in (0:ℝ)..1, f u := by
  simpa only [sub_self,sub_zero] using
    intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) f 1

theorem actual_unequal_pair_slope_offset_comparison (a b : ℝ) (A : 0<a) (B : 0<b) :
    (∫ u in (0:ℝ)..1, parameterFraction u*invSquare a b u)≤1/(6*a*b) ∧
      (a≠b → (∫ u in (0:ℝ)..1, parameterFraction u*invSquare a b u)<1/(6*a*b)) := by
  let g := parameterFraction
  let f := invSquare a b
  let S := reflectedInvSquare a b
  let c := radialMassSquare a b (1/12)
  let Q := fun u => (1/6-g u)*(S u-c)
  have Fc : ContinuousOn f (Icc (0:ℝ) 1) := by
    have J : Continuous (mix · a b) := by unfold mix; fun_prop
    exact (J.continuousOn.inv₀ (fun u U => (mix_pos a b u A B U).ne')).pow 2
  have Rc : ContinuousOn (fun u => f (1-u)) (Icc (0:ℝ) 1) :=
    Fc.comp (by fun_prop) (fun u U => ⟨by linarith [U.2],by linarith [U.1]⟩)
  have Sc : ContinuousOn S (Icc (0:ℝ) 1) := (Fc.add Rc).div_const _
  have Gc : Continuous g := by unfold g parameterFraction; fun_prop
  have Qc : ContinuousOn Q (Icc (0:ℝ) 1) :=
    (continuousOn_const.sub Gc.continuousOn).mul (Sc.sub continuousOn_const)
  have I (f : ℝ→ℝ) (C : ContinuousOn f (Icc (0:ℝ) 1)) :
      IntervalIntegrable f volume 0 1 := C.intervalIntegrable_of_Icc zero_le_one
  have S0 : (∫ u in (0:ℝ)..1,S u)=∫ u in (0:ℝ)..1,f u := by
    change (∫ u in (0:ℝ)..1,(f u+f (1-u))/2)=_
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add (I _ Fc) (I _ Rc),commuting_reflection_preserves]
    ring
  have Sg : (∫ u in (0:ℝ)..1,g u*S u)=∫ u in (0:ℝ)..1,g u*f u := by
    have E (u : ℝ) : g (1-u)=g u := by unfold g parameterFraction; ring
    change (∫ u in (0:ℝ)..1,g u*((f u+f (1-u))/2))=_
    have G (u : ℝ) : g u*((f u+f (1-u))/2)=(g u*f u+g u*f (1-u))/2 := by ring
    simp_rw [G]
    have I₁ : IntervalIntegrable (fun u => g u*f u) volume 0 1 := I _ (Gc.continuousOn.mul Fc)
    have I₂ : IntervalIntegrable (fun u => g u*f (1-u)) volume 0 1 := I _ (Gc.continuousOn.mul Rc)
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add I₁ I₂]
    have H := commuting_reflection_preserves (fun u => g u*f u)
    change (∫ u in (0:ℝ)..1,g (1-u)*f (1-u))=∫ u in (0:ℝ)..1,g u*f u at H
    simp only [E] at H
    rw [H]
    ring
  have Qint : (∫ u in (0:ℝ)..1,Q u)=1/(6*a*b)-(∫ u in (0:ℝ)..1,g u*f u) := by
    have M (u : ℝ) : Q u=(1/6*S u-g u*S u)+(c*g u-c/6) := by unfold Q; ring
    let a₁ : ℝ→ℝ := fun u => 1/6*S u
    let a₂ : ℝ→ℝ := fun u => g u*S u
    let b₁ : ℝ→ℝ := fun u => c*g u
    let b₂ : ℝ→ℝ := fun _ => c/6
    have Ia₁ : IntervalIntegrable a₁ volume 0 1 := I _ (Sc.const_mul _)
    have Ia₂ : IntervalIntegrable a₂ volume 0 1 := I _ (Gc.continuousOn.mul Sc)
    have Ib₁ : IntervalIntegrable b₁ volume 0 1 := I _ (Gc.continuousOn.const_mul _)
    have Ib₂ : IntervalIntegrable b₂ volume 0 1 := intervalIntegrable_const
    change (∫ u in (0:ℝ)..1,Q u)=_
    have E : Q = (a₁-a₂)+(b₁-b₂) := funext M
    rw [E]
    change (∫ u in (0:ℝ)..1,(a₁ u-a₂ u)+(b₁ u-b₂ u))=_
    have A' : IntervalIntegrable (fun u => a₁ u-a₂ u) volume 0 1 := Ia₁.sub Ia₂
    have B' : IntervalIntegrable (fun u => b₁ u-b₂ u) volume 0 1 := Ib₁.sub Ib₂
    rw [intervalIntegral.integral_add A' B',intervalIntegral.integral_sub Ia₁ Ia₂,
      intervalIntegral.integral_sub Ib₁ Ib₂]
    dsimp only [a₁,a₂,b₁,b₂]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,S0,Sg,parameter_average,actual_pair_offset_inverse_square a b A B]
    norm_num [smul_eq_mul]
    ring
  have r0 : (1/12:ℝ)∈Icc 0 (1/4) := by norm_num
  have sign (u : ℝ) (U : u∈Icc (0:ℝ) 1) : 0≤Q u := by
    have E : 1/6-g u=centeredSquare u-1/12 := by unfold g parameterFraction centeredSquare; ring
    change 0≤(1/6-g u)*(S u-c)
    rw [E,show S u=radialMassSquare a b (centeredSquare u) from reflected_inverse_square_radial a b u A B U]
    rcases le_total (centeredSquare u) (1/12) with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
        (sub_nonpos.2 (radial_mass_monotone a b A B (centered_square_mem U) r0 h))
    · exact mul_nonneg (sub_nonneg.2 h)
        (sub_nonneg.2 (radial_mass_monotone a b A B r0 (centered_square_mem U) h))
  have hL : 0≤∫ u in (0:ℝ)..1,Q u := intervalIntegral.integral_nonneg zero_le_one sign
  rw [Qint] at hL
  refine ⟨by linarith,fun N => ?_⟩
  have P : 0<∫ u in (0:ℝ)..1,Q u := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have P0 : 0≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] Q := by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with u U
      exact sign u ⟨U.1.le,U.2⟩
    rw [integral_pos_iff_support_of_nonneg_ae P0 (I _ Qc).1]
    have V : Ioc (0:ℝ) (1/8)⊆Function.support Q := by
      intro u U
      have V : u∈Icc (0:ℝ) 1 := ⟨U.1.le,U.2.trans (by norm_num)⟩
      have Z : 1/12<centeredSquare u := by
        unfold centeredSquare
        have h := mul_nonneg (show 0≤1/8-u by linarith [U.2]) (show 0≤7/8-u by linarith [U.2])
        nlinarith
      have E : 1/6-g u=centeredSquare u-1/12 := by unfold g parameterFraction centeredSquare; ring
      apply (show 0<Q u from ?_).ne'
      change 0<(1/6-g u)*(S u-c)
      rw [E,show S u=radialMassSquare a b (centeredSquare u) from reflected_inverse_square_radial a b u A B V]
      exact mul_pos (sub_pos.2 Z) (sub_pos.2 (radial_mass_strict a b A B N r0 (centered_square_mem V) Z))
    have K : 0<(volume.restrict (Ioc (0:ℝ) 1)) (Ioc 0 (1/8)) := by
      rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc_right (by norm_num)),
        Real.volume_Ioc,sub_zero]
      exact ENNReal.ofReal_pos.2 (by norm_num)
    exact K.trans_le (measure_mono V)
  rw [Qint] at P
  linarith

/-- The logarithm's scalar divided difference used by dsp:divided;
this verifies its integral evaluator, not a matrix Fréchet derivative. -/
theorem exact_load_log_divided_difference (a b scale : ℝ) (A : 0<a) (B : 0<b) (S : 0<scale) :
    (∫ u in (0:ℝ)..1,(mix u a b)⁻¹) =
      if a=b then a⁻¹ else (Real.log (b/scale)-Real.log (a/scale))/(b-a) := by
  by_cases E : a=b
  · subst b
    have Q (u : ℝ) : mix u a a=a := by unfold mix; ring
    simp only [Q,ite_true]
    rw [intervalIntegral.integral_const]
    norm_num [smul_eq_mul]
  let d := b-a
  let F := fun u => Real.log (mix u a b)/d
  have d0 : d≠0 := sub_ne_zero.2 (Ne.symm E)
  have J (u : ℝ) (U : u∈Icc (0:ℝ) 1) : HasDerivAt F ((mix u a b)⁻¹) u := by
    have Q : HasDerivAt (mix · a b) d u := by
      convert ((hasDerivAt_id u).const_mul d).const_add a using 1
      · funext v; unfold mix d; simp only [id_eq]; ring
      · simp only [mul_one]
    have DD := ((Q.log (mix_pos a b u A B U).ne').div_const d)
    have M : d/mix u a b/d=(mix u a b)⁻¹ := by field_simp [d0,(mix_pos a b u A B U).ne']
    rwa [M] at DD
  have C : ContinuousOn (fun u : ℝ => (mix u a b)⁻¹) (Icc (0:ℝ) 1) := by
    have Q : Continuous (mix · a b) := by unfold mix; fun_prop
    exact Q.continuousOn.inv₀ (fun u U => (mix_pos a b u A B U).ne')
  rw [ite_eq_right E,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun u U => (J u U).continuousAt.continuousWithinAt)
    (fun u U => J u (Ioo_subset_Icc_self U)) (C.intervalIntegrable_of_Icc zero_le_one)]
  norm_num [F,mix]
  rw [Real.log_div B.ne' S.ne',Real.log_div A.ne' S.ne']
  unfold d
  ring

open SAQG.Quantum

/-- Apply the scalar comparison to the true finite loaded mass spectrum
and actual positive two-leg weights, at one physical point of the load
rectangle. Strictness requires a real visible unequal pair. -/
theorem actual_loaded_mass_mixing_strict_slope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SpectralPort ι) (c δ : ℝ) (C : 0≤c) (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) :
    let lam := (loadedPort S c C).mass
    let w := loadedPairWeight S c C
    let P := ∑ ij : ι×ι, w ij.1 ij.2*
      (∫ u in (0:ℝ)..1,parameterFraction u*invSquare (lam ij.1) (lam ij.2) u)
    let J := ∑ ij : ι×ι, w ij.1 ij.2/(6*lam ij.1*lam ij.2)
    P≤J ∧ ((∃ i j,0<w i j ∧ lam i≠lam j) → P<J) := by
  classical
  let lam := (loadedPort S c C).mass
  let w := loadedPairWeight S c C
  let f := fun ij : ι×ι => w ij.1 ij.2*
    (∫ u in (0:ℝ)..1,parameterFraction u*invSquare (lam ij.1) (lam ij.2) u)
  let g := fun ij : ι×ι => w ij.1 ij.2/(6*lam ij.1*lam ij.2)
  have H (i : ι) : 0<lam i := D.trans_le (loaded_gap S c δ C G i)
  have Q (ij : ι×ι) : f ij≤g ij := by
    have P := (actual_unequal_pair_slope_offset_comparison _ _ (H ij.1) (H ij.2)).1
    simpa only [f,g,mul_one_div] using
      mul_le_mul_of_nonneg_left P (loadedPairWeight_nonneg S c C ij.1 ij.2)
  change (∑ ij,f ij)≤(∑ ij,g ij) ∧ ((∃ i j,0<w i j ∧ lam i≠lam j) →
    (∑ ij,f ij)<(∑ ij,g ij))
  refine ⟨Finset.sum_le_sum (fun ij _=>Q ij),?_⟩
  rintro ⟨i,j,W,N⟩
  apply Finset.sum_lt_sum (fun ij _=>Q ij)
  refine ⟨(i,j),Finset.mem_univ _,?_⟩
  have P := (actual_unequal_pair_slope_offset_comparison _ _ (H i) (H j)).2 N
  simpa only [f,g,mul_one_div] using mul_lt_mul_of_pos_left P W

#print axioms actual_loaded_mass_mixing_strict_slope
#print axioms exact_load_log_divided_difference
#print axioms actual_pair_offset_inverse_square
#print axioms actual_unequal_pair_slope_offset_comparison
end
end SAQG.Full.Dynamics
