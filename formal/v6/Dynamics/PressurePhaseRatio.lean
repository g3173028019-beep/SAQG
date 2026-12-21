import Dynamics.PressurePhaseMeasured

/-! The first nonzero physical line-minus-phase coefficient at equal
unshifted gap: actual measured exposures, not independent fitted shifts. -/
noncomputable section
open Filter Set Topology
open SAQG.Full.Dynamics.PressureLineMoments
open SAQG.Full.Dynamics.PressureGapExpansion
namespace SAQG.Full.Dynamics

private theorem cubic_error_scaled (f : ℝ → ℝ) (C : ℝ)
    (h : ∀ t > 0, |f t| ≤ C*t^3) :
    Tendsto (fun t => f t/t^2) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t : ℝ => C*t) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    have ht₀ : 0<t := ht
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos ht₀)]
    exact (div_le_div_of_nonneg_right (h t ht₀) (sq_nonneg _)).trans_eq (by
      field_simp [ht₀.ne'])
  · have H : Continuous (fun t : ℝ => C*t) := by fun_prop
    have H' : Tendsto (fun t : ℝ => C*t) (𝓝[>] 0) (𝓝 (C*0)) :=
      H.continuousAt.continuousWithinAt
    simpa only [mul_zero] using H'

private theorem unscale_quadratic (f : ℝ → ℝ)
    (h : Tendsto (fun t => f t/t^2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have H := h.mul (hi.pow 2)
  simp only [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  change f t/t^2 * t^2 = f t
  exact div_mul_cancel₀ _ (pow_ne_zero _ (show 0<t from ht).ne')

private theorem true_shifted_line_remainder_scaled (y a b : ℝ) (hy : 0<y) (ha : 0≤a) (hb : 0≤b) :
    Tendsto (fun t => (shiftedLineMomentRatio y a b t-lineSeries y a b t)/t^2)
      (𝓝[>] 0) (𝓝 0) := by
  let r := fun t : ℝ =>
    t*((-a)^3/(y^3*(y+t*a))/15+(-b)^3/(y^3*(y+t*b))/15+
      (-(a+b))^3/(y^3*(y+t*(a+b)))/60)
  have hc (c : ℝ) : ContinuousAt (fun t : ℝ => (-c)^3/(y^3*(y+t*c))) 0 := by
    have hd : ContinuousAt (fun t : ℝ => y^3*(y+t*c)) 0 := by fun_prop
    refine continuousAt_const.div hd ?_
    change y^3*(y+(0:ℝ)*c) ≠ 0
    rw [zero_mul,add_zero]
    positivity
  have hsum : ContinuousAt (fun t : ℝ => (-a)^3/(y^3*(y+t*a))/15+
    (-b)^3/(y^3*(y+t*b))/15+(-(a+b))^3/(y^3*(y+t*(a+b)))/60) 0 :=
    ((hc a).div_const 15 |>.add ((hc b).div_const 15)).add ((hc (a+b)).div_const 60)
  have hcR : ContinuousAt r 0 := continuousAt_id.mul hsum
  have Hr : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    have H : Tendsto r (𝓝[>] 0) (𝓝 (r 0)) := hcR.continuousWithinAt
    simpa only [r,zero_mul] using H
  apply Hr.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  have ht₀ : 0<t := ht
  change r t = (shiftedLineMomentRatio y a b t-lineSeries y a b t)/t^2
  rw [shifted_line_exact_remainder y a b t hy ha hb ht₀.le]
  unfold r
  have hA : y+t*a ≠ 0 := (by positivity : 0<y+t*a).ne'
  have hB : y+t*b ≠ 0 := (by positivity : 0<y+t*b).ne'
  have hC : y+t*(a+b) ≠ 0 := (by positivity : 0<y+t*(a+b)).ne'
  field_simp [hy.ne',ht₀.ne',hA,hB,hC]
  <;> ring

theorem actual_line_phase_weak_shift_coefficient (y a b : ℝ) (hy : 0<y)
    (ha : 0≤a) (hb : 0≤b) :
    Tendsto (fun t => (shiftedLineMomentRatio y a b t -
      actualPhaseTwo y a b t/(6*actualPhaseOne y a b t))/t^2) (𝓝[>] 0)
      (𝓝 ((5*(a^2+b^2)-18*a*b)/(360*y^3))) := by
  let p := (a+b)/2
  let q := (a^2+b^2)/3+a*b/2
  let F := actualPhaseOne y a b
  let G := actualPhaseTwo y a b
  let L := shiftedLineMomentRatio y a b
  let P := phaseSeries y p q
  let L₀ := lineSeries y a b
  let e₁ := fun t => F t-scalarSeriesOne y p q t
  let e₂ := fun t => G t-scalarSeriesTwo y p q t
  let Poly := fun t => t*(3*p*q-p^3)/y^5 - t^2*(2*q^2-p^2*q)/y^6
  have h₁ : Tendsto (fun t => e₁ t/t^2) (𝓝[>]0) (𝓝 0) := by
    apply cubic_error_scaled e₁ ((a+b)^3/y^4)
    intro t ht
    have H := actual_phase_one_remainder y a b t hy ha hb ht.le
    change |e₁ t| ≤ (t*(a+b))^3/y^4 at H
    exact H.trans_eq (by ring)
  have h₂ : Tendsto (fun t => e₂ t/t^2) (𝓝[>]0) (𝓝 0) := by
    apply cubic_error_scaled e₂ (4*(a+b)^3/y^5)
    intro t ht
    have H := actual_phase_two_remainder y a b t hy ha hb ht.le
    change |e₂ t| ≤ 4*(t*(a+b))^3/y^5 at H
    exact H.trans_eq (by ring)
  have hL : Tendsto (fun t => (L t-L₀ t)/t^2) (𝓝[>]0) (𝓝 0) :=
    true_shifted_line_remainder_scaled y a b hy ha hb
  have hV : Tendsto (scalarSeriesOne y p q) (𝓝[>]0) (𝓝 (1/y)) := by
    have H : Continuous (scalarSeriesOne y p q) := by unfold scalarSeriesOne; fun_prop
    have H' : Tendsto (scalarSeriesOne y p q) (𝓝[>]0) (𝓝 (scalarSeriesOne y p q 0)) := H.continuousAt.continuousWithinAt
    simpa [scalarSeriesOne] using H'
  have hF : Tendsto F (𝓝[>]0) (𝓝 (1/y)) := by
    have H := hV.add (unscale_quadratic e₁ h₁)
    rw [add_zero] at H
    refine H.congr ?_
    intro t
    change scalarSeriesOne y p q t + (F t-scalarSeriesOne y p q t)=F t
    ring
  have hP : Tendsto P (𝓝[>]0) (𝓝 (1/(6*y))) := by
    have H : Continuous P := by unfold P phaseSeries; fun_prop
    have H' : Tendsto P (𝓝[>]0) (𝓝 (P 0)) := H.continuousAt.continuousWithinAt
    simpa [P,phaseSeries] using H'
  have hPoly : Tendsto Poly (𝓝[>]0) (𝓝 0) := by
    have H : Continuous Poly := by unfold Poly; fun_prop
    have H' : Tendsto Poly (𝓝[>]0) (𝓝 (Poly 0)) := H.continuousAt.continuousWithinAt
    simpa [Poly] using H'
  have hFne : ∀ᶠ t in 𝓝[>] (0:ℝ), F t≠0 :=
    hF.eventually (compl_singleton_mem_nhds_iff.mpr (by positivity))
  have hRat : Tendsto (fun t => (G t/(6*F t)-P t)/t^2) (𝓝[>]0) (𝓝 0) := by
    have H := (((h₂.sub ((hP.const_mul 6).mul h₁)).add hPoly).div
      (hF.const_mul 6) (by positivity : 6*(1/y)≠(0:ℝ)))
    simp only [mul_zero, sub_zero,add_zero,zero_div] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),hFne] with t ht hFn
    have ht₀ : 0<t := ht
    have hp := phase_ratio_remainder_polynomial y p q t hy.ne'
    have hnum : e₂ t-6*P t*e₁ t+Poly t*t^2 = G t-6*F t*P t := by
      calc
        _ = G t-6*F t*P t -
              (scalarSeriesTwo y p q t-6*P t*scalarSeriesOne y p q t) + Poly t*t^2 := by
          unfold e₂ e₁
          ring
        _ = _ := by
          unfold P
          rw [hp]
          unfold Poly
          ring
    change (e₂ t/t^2-6*P t*(e₁ t/t^2)+Poly t)/(6*F t) =
      (G t/(6*F t)-P t)/t^2
    calc
      _ = (e₂ t-6*P t*e₁ t+Poly t*t^2)/(6*F t*t^2) := by
        field_simp [ht₀.ne',hFn]
        <;> ring
      _ = _ := by
        rw [hnum]
        field_simp [ht₀.ne',hFn]
        <;> ring
  let C := (5*(a^2+b^2)-18*a*b)/(360*y^3)
  have H := (hL.sub hRat).const_add C
  simp only [sub_zero,add_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  have ht₀ : 0<t := ht
  have he := equal_gap_shifted_line_minus_phase_polynomial y a b t hy.ne'
  have he' : L₀ t-P t=t^2*C := by
    unfold L₀ P C p q
    rw [he]
    ring
  change C+((L t-L₀ t)/t^2-(G t/(6*F t)-P t)/t^2) =
    (L t-G t/(6*F t))/t^2
  field_simp [ht₀.ne']
  linarith [he']

#print axioms actual_line_phase_weak_shift_coefficient
end SAQG.Full.Dynamics
