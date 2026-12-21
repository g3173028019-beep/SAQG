import Dynamics.MovingShearUVResidual
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Cumulative UV estimates from derivatives of the actual cutoff.
The estimates imply a sign of the integrated difference, not
pointwise eventual negativity of the averaged absorption. -/
namespace SAQG.Full.Dynamics.MovingShearUVResidualBounds
open SAQG.Release.MeasuredAllTimelike MeasureTheory Set Filter
open MovingShearUVScalar MovingShearUVPrimitive MovingShearUVResidual
open scoped Topology
noncomputable section
set_option maxHeartbeats 850000
set_option linter.unreachableTactic false

private theorem tail_polynomial_deriv (a b s : ℝ) (S : 0<s) :
    HasDerivAt (fun y : ℝ=>a/y+b/y^2) (-a/s^2-2*b/s^3) s := by
  have A := ((hasDerivAt_inv S.ne').const_mul a).fun_add
    (((hasDerivAt_inv S.ne').fun_pow 2).const_mul b)
  convert A using 1
  · funext y
    simp only [div_eq_mul_inv,inv_pow]
  · norm_num
    field_simp [S.ne']; ring

private theorem tail_correction_tendsto (a b : ℝ) :
    Tendsto (fun t : ℝ=>a/t+b/t^2) atTop (𝓝 0) := by
  have Q : Tendsto (fun t : ℝ=>t^2) atTop atTop := by
    simpa only [pow_two,id_eq] using (tendsto_id.atTop_mul_atTop₀ tendsto_id :
      Tendsto (fun t : ℝ=>t*t) atTop atTop)
  simpa only [zero_add,id_eq] using
    ((tendsto_const_nhds (x:=a)).div_atTop tendsto_id).add
      ((tendsto_const_nhds (x:=b)).div_atTop Q)

theorem original_pair_cutoff_residual_lower (m n s : ℝ)
    (M : 0<m) (N : 0<n) (S : 4*(m^2+n^2)≤s) :
    -(m^2+n^2)/s-2*(m^2+n^2)^2/s^2≤pairResidual m n s := by
  let d := m^2+n^2
  let F := fun t : ℝ => pairResidual m n t+(d/t+2*d^2/t^2)
  have D : 0<d := by unfold d; positivity
  have K : (m+n)^2<4*d := by
    have H : (m+n)^2≤2*d := by unfold d; nlinarith [sq_nonneg (m-n)]
    exact H.trans_lt (by linarith)
  have DF (t : ℝ) (ht : t∈Ici (4*d)) :
      HasDerivAt F (measuredNormalizedPair m n t/t-t⁻¹ + (-d/t^2-2*(2*d^2)/t^3)) t := by
    have tp : 0<t := (show 0<4*d by positivity).trans_le ht
    exact (original_occupied_cutoff_residual_deriv m n t M N (K.trans_le ht)).add
      (tail_polynomial_deriv d (2*d^2) t tp)
  have DN (t : ℝ) (ht : t∈Ici (4*d)) : deriv F t≤0 := by
    have SP : 0<t := (show 0<4*d by positivity).trans_le ht
    rw [(DF t ht).deriv]
    have U := actual_pair_normalized_uv_upper m n t M N ht
    have U' := div_le_div_of_nonneg_right U SP.le
    have E : (1+d/t+4*d^2/t^2)/t=t⁻¹+d/t^2+4*d^2/t^3 := by
      field_simp [SP.ne']
    change measuredNormalizedPair m n t/t≤(1+d/t+4*d^2/t^2)/t at U'
    rw [E] at U'
    simp only [div_eq_mul_inv,neg_mul] at U' ⊢
    ring_nf at U' ⊢
    linarith only [U']
  have IM : AntitoneOn F (Ici (4*d)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht => (DF t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (DF t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · exact fun t ht => DN t (interior_subset ht)
  have L : Tendsto F atTop (𝓝 0) := by
    simpa only [F,zero_add] using (original_cutoff_log_residual_tendsto m n M N).add
      (tail_correction_tendsto d (2*d^2))
  have F0 : 0≤F s := le_of_tendsto L ((eventually_ge_atTop s).mono fun t h =>
    IM (mem_Ici.mpr S) (mem_Ici.mpr (S.trans h)) h)
  change -d/s-2*d^2/s^2≤pairResidual m n s
  rw [neg_div]
  unfold F at F0
  linarith

theorem original_compliance_cutoff_residual_upper (y s : ℝ) (Y : 0<y) (S : 4*y<s) :
    pairResidual (Real.sqrt y) (Real.sqrt y) s ≤ -2*y/s-3*y^2/s^2 := by
  let m := Real.sqrt y
  let F := fun t : ℝ => pairResidual m m t+(2*y/t+3*y^2/t^2)
  have M : 0<m := Real.sqrt_pos.2 Y
  have EM : (m+m)^2=4*y := by
    change (Real.sqrt y+Real.sqrt y)^2=4*y
    nlinarith only [Real.sq_sqrt Y.le]
  have DF (t : ℝ) (ht : t∈Ioi (4*y)) :
      HasDerivAt F (measuredNormalizedPair m m t/t-t⁻¹ + (-2*y/t^2-2*(3*y^2)/t^3)) t := by
    have tp : 0<t := (show 0<4*y by positivity).trans ht
    have A : (m+m)^2<t := by rw [EM]; exact ht
    have H := (original_occupied_cutoff_residual_deriv m m t M M A).add
      (tail_polynomial_deriv (2*y) (3*y^2) t tp)
    change HasDerivAt F _ t at H
    simpa only [neg_mul] using H
  have DN (t : ℝ) (ht : t∈Ioi (4*y)) : 0≤deriv F t := by
    have SP : 0<t := (show 0<4*y by positivity).trans ht
    rw [(DF t ht).deriv]
    have U := actual_compliance_pointwise_uv_lower y t Y ht
    have U' := div_le_div_of_nonneg_right U SP.le
    have E : (1+2*y/t+6*y^2/t^2)/t=t⁻¹+2*y/t^2+6*y^2/t^3 := by
      field_simp [SP.ne']
    change (1+2*y/t+6*y^2/t^2)/t≤measuredNormalizedPair m m t/t at U'
    rw [E] at U'
    simp only [div_eq_mul_inv,neg_mul] at U' ⊢
    ring_nf at U' ⊢
    linarith only [U']
  have IM : MonotoneOn F (Ioi (4*y)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun t ht => (DF t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (DF t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · exact fun t ht => DN t (interior_subset ht)
  have L : Tendsto F atTop (𝓝 0) := by
    simpa only [F,zero_add] using (original_cutoff_log_residual_tendsto m m M M).add
      (tail_correction_tendsto (2*y) (3*y^2))
  have F0 : F s≤0 := ge_of_tendsto L ((eventually_ge_atTop s).mono fun t h =>
    IM (mem_Ioi.mpr S) (mem_Ioi.mpr (S.trans_le h)) h)
  change pairResidual m m s ≤ -2*y/s-3*y^2/s^2
  unfold F at F0
  rw [neg_mul,neg_div]
  linarith only [F0]

theorem original_compliance_residual_global_tail_upper (y s : ℝ) (Y : 0<y) (S : 0<s) :
    pairResidual (Real.sqrt y) (Real.sqrt y) s + 2*y/s ≤ 3*y/s := by
  by_cases H : 4*y<s
  · have A := original_compliance_cutoff_residual_upper y s Y H
    have B : 0≤3*y^2/s^2 := by positivity
    have C : 0≤3*y/s := by positivity
    rw [neg_mul,neg_div] at A
    linarith only [A,B,C]
  · have A : (Real.sqrt y+Real.sqrt y)^2=4*y := by nlinarith [Real.sq_sqrt Y.le]
    unfold pairResidual pairNormalizedCutoff
    rw [A,ite_eq_right H,zero_sub,←pow_two,Real.sq_sqrt Y.le]
    have F := Real.log_le_sub_one_of_pos (div_pos Y S)
    rw [Real.log_div Y.ne' S.ne'] at F
    simp only [div_eq_mul_inv] at F ⊢
    ring_nf at F ⊢
    linarith only [F]

/-- The equal-gap branch is the same physical integral, including below
its own threshold; writing arcosh in its square-root form does not
change the cutoff used in the two-mass comparison. -/
theorem original_equal_gap_cutoff_square_root (y R : ℝ) (hy : 0<y) :
    (∫ s in Ioo (0:ℝ) R, measuredNormalizedPair (Real.sqrt y) (Real.sqrt y) s/s)=
      if 4*y<R then 2*Real.arcosh (Real.sqrt (R/(4*y))) else 0 := by
  have hm := Real.sqrt_pos.2 hy
  have hsq := Real.sq_sqrt hy.le
  have he : (Real.sqrt y+Real.sqrt y)^2=4*y := by nlinarith only [hsq]
  rw [original_pair_cutoff_primitive _ _ R hm hm, pairNormalizedCutoff,he]
  by_cases h : 4*y<R
  · simp only [ite_eq_left h]
    have h4 : 0<4*y := by positivity
    let z := R/(4*y)
    let w := Real.arcosh (Real.sqrt z)
    have hz : 1≤z := (le_div_iff₀ h4).mpr (by simpa using h.le)
    have h1 : 1≤Real.sqrt z := by simpa using Real.sqrt_le_sqrt hz
    have hw : Real.cosh w=Real.sqrt z := Real.cosh_arcosh h1
    have h2 : Real.cosh (2*w)=(R-2*y)/(2*y) := calc
      _ = Real.cosh w^2+Real.sinh w^2 := by rw [two_mul,Real.cosh_add,pow_two,pow_two]
      _ = 2*Real.cosh w^2-1 := by linarith only [Real.cosh_sq_sub_sinh_sq w]
      _ = _ := by
        rw [hw,Real.sq_sqrt ((show (0:ℝ)≤1 by norm_num).trans hz)]
        unfold z
        field_simp [hy.ne']; ring
    rw [show Real.sqrt y^2+Real.sqrt y^2=2*y by nlinarith only [hsq],
        show 2*Real.sqrt y*Real.sqrt y=2*y by nlinarith only [hsq],←h2]
    exact Real.arcosh_cosh (mul_nonneg (by norm_num) (Real.arcosh_nonneg h1))
  · simp [h]

/-- Above its genuine pair threshold the renormalized residual never
exceeds zero, supplementing the quantitative lower bound. -/
theorem original_occupied_pair_residual_nonpos (m n R : ℝ) (hm : 0<m) (hn : 0<n)
    (hR : (m+n)^2<R) : pairResidual m n R≤0 := by
  obtain ⟨hp,hlog⟩:= original_occupied_cutoff_log_residual m n R hm hn hR
  have hR0 : 0<R := (sq_pos_of_pos (add_pos hm hn)).trans hR
  have hd : m^2+n^2<R := by nlinarith only [hR,mul_pos hm hn]
  have ha : 0≤1-(m^2+n^2)/R := sub_nonneg.mpr ((div_le_iff₀ hR0).mpr (by simpa using hd.le))
  have hs : Real.sqrt ((1-(m^2+n^2)/R)^2-(2*m*n/R)^2)≤1-(m^2+n^2)/R := calc
    _ ≤ Real.sqrt ((1-(m^2+n^2)/R)^2) := Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
    _ = _ := Real.sqrt_sq ha
  have hnd : 0≤(m^2+n^2)/R := by positivity
  have hb : residualArg m n R≤1 := by
    unfold residualArg
    linarith only [hs,hnd]
  rw [hlog]
  exact Real.log_nonpos hp.le hb

theorem original_pair_cutoff_residual_abs_bound (m n R : ℝ) (hm : 0<m) (hn : 0<n)
    (hR : 4*(m^2+n^2)≤R) :
    |pairResidual m n R|≤(m^2+n^2)/R+2*(m^2+n^2)^2/R^2 := by
  have hD : 0<m^2+n^2 := by positivity
  have hE : (m+n)^2<R := by nlinarith only [sq_nonneg (m-n),hD,hR]
  rw [abs_of_nonpos (original_occupied_pair_residual_nonpos m n R hm hn hE)]
  have hb := original_pair_cutoff_residual_lower m n R hm hn hR
  rw [neg_div] at hb
  linarith only [hb]

/-- Uniform domination for unbounded compliance support. The inactive
branch is retained: the primitive is zero but the residual is log(y/R). -/
theorem original_compliance_residual_abs_dominated (y R : ℝ) (hy : 0<y) (hR : 1≤R) :
    |pairResidual (Real.sqrt y) (Real.sqrt y) R|≤Real.log 4+|Real.log y| := by
  let m := Real.sqrt y
  have hm : 0<m := Real.sqrt_pos.2 hy
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hsq : m^2=y := Real.sq_sqrt hy.le
  have he : (m+m)^2=4*y := by nlinarith only [hsq]
  have ht : 0≤Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
  have h1 : Real.log (1/4:ℝ)= -Real.log 4 := by rw [one_div,Real.log_inv]
  by_cases h : 4*y<R
  · have hcut : (m+m)^2<R := by rwa [he]
    have hb : (1/4:ℝ)≤residualArg m m R := by
      have hdiv : 2*y/R≤1/2 := (div_le_iff₀ hR0).mpr (by linarith)
      unfold residualArg
      rw [hsq,←two_mul]
      have hl := Real.sqrt_nonneg ((1-2*y/R)^2-(2*m*m/R)^2)
      linarith only [hdiv,hl]
    obtain ⟨_,hlg⟩ := original_occupied_cutoff_log_residual m m R hm hm hcut
    have hlo := Real.log_le_log (show (0:ℝ)<1/4 by norm_num) hb
    rw [h1,←hlg] at hlo
    change |pairResidual m m R|≤_
    rw [abs_of_nonpos (original_occupied_pair_residual_nonpos m m R hm hm hcut)]
    linarith only [hlo,abs_nonneg (Real.log y)]
  · have hcut : ¬ (m+m)^2<R := by rwa [he]
    have hm2 : m*m=y := by nlinarith only [hsq]
    change |pairResidual m m R|≤_
    rw [pairResidual,pairNormalizedCutoff,ite_eq_right hcut,zero_sub,hm2]
    have hb : (1/4:ℝ)≤y/R := (le_div_iff₀ hR0).mpr (by linarith)
    have hlo := Real.log_le_log (show (0:ℝ)<1/4 by norm_num) hb
    rw [h1,Real.log_div hy.ne' hR0.ne'] at hlo
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [hlo,abs_nonneg (Real.log y)]
    · linarith only [ht,Real.log_nonneg hR,le_abs_self (Real.log y)]

/-- With a positive physical gap, the fixed majorant requires only the
genuine finite first moment, not an unphysical finite second moment. -/
theorem original_compliance_residual_first_moment_dominates (δ y R : ℝ)
    (hδ : 0<δ) (hy : δ≤y) (hR : 1≤R) :
    |pairResidual (Real.sqrt y) (Real.sqrt y) R|≤Real.log 4+|Real.log δ|+y := by
  have hy0 := hδ.trans_le hy
  have hlo := Real.log_le_log hδ hy
  have hup := Real.log_le_sub_one_of_pos hy0
  have hb : |Real.log y|≤|Real.log δ|+y := by
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [hlo,neg_abs_le (Real.log δ),hy0]
    · linarith only [hup,abs_nonneg (Real.log δ)]
  exact (original_compliance_residual_abs_dominated y R hy0 hR).trans (by linarith only [hb])

#print axioms original_pair_cutoff_residual_lower
#print axioms original_compliance_cutoff_residual_upper
#print axioms original_compliance_residual_global_tail_upper
#print axioms original_equal_gap_cutoff_square_root
#print axioms original_occupied_pair_residual_nonpos
#print axioms original_pair_cutoff_residual_abs_bound
#print axioms original_compliance_residual_abs_dominated
#print axioms original_compliance_residual_first_moment_dominates
end
end SAQG.Full.Dynamics.MovingShearUVResidualBounds
