import Dynamics.MovingShearUVPrimitive

/-! Exact normalization of the original timelike cutoff primitive and
its derivative. This common subtraction is not a compensating boundary
term: each unsubtracted cutoff still integrates its own physical edge. -/
namespace SAQG.Full.Dynamics.MovingShearUVResidual
open SAQG.Release.MeasuredAllTimelike MeasureTheory Set Filter
open MovingShearUVScalar MovingShearUVPrimitive
open scoped Topology
noncomputable section
set_option maxHeartbeats 750000

def pairResidual (m n s : ℝ) : ℝ := pairNormalizedCutoff m n s-Real.log s+Real.log (m*n)

def residualArg (m n s : ℝ) : ℝ :=
  (1-(m^2+n^2)/s+Real.sqrt ((1-(m^2+n^2)/s)^2-(2*m*n/s)^2))/2

theorem original_occupied_cutoff_log_residual (m n s : ℝ) (M : 0<m) (N : 0<n)
    (S : (m+n)^2<s) :
    0<residualArg m n s ∧ pairResidual m n s=Real.log (residualArg m n s) := by
  let d := m^2+n^2
  let h := 2*m*n
  have H : 0<h := by unfold h; positivity
  have P : 0<m*n := mul_pos M N
  have SP : 0<s := (sq_pos_of_pos (add_pos M N)).trans S
  have D : d+h=(m+n)^2 := by unfold d h; ring
  have W : 0<1-d/s := sub_pos.mpr ((div_lt_one SP).mpr (by linarith))
  have WP : 0<residualArg m n s :=
    div_pos (add_pos_of_pos_of_nonneg W (Real.sqrt_nonneg _)) (by norm_num)
  have SQ : Real.sqrt (((s-d)/h)^2-1) =
      (s/h)*Real.sqrt ((1-d/s)^2-(h/s)^2) := by
    rw [show ((s-d)/h)^2-1=(s/h)^2*((1-d/s)^2-(h/s)^2) by
      field_simp [H.ne',SP.ne'],
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_nonneg SP.le H.le)]
  have E : (s-d)/h+Real.sqrt (((s-d)/h)^2-1)=s/(m*n)*residualArg m n s := by
    rw [SQ]
    change (s-d)/h + s/h*Real.sqrt ((1-d/s)^2-(h/s)^2) =
        s/(m*n)*((1-d/s+Real.sqrt ((1-d/s)^2-(h/s)^2))/2)
    have K : (s-d)/h = s/h*(1-d/s) := by field_simp [H.ne',SP.ne']
    rw [K,←mul_add]
    have KH : s/h=s/(m*n)/2 := by unfold h; field_simp [M.ne',N.ne']
    rw [KH]
    ring
  refine ⟨WP,?_⟩
  unfold pairResidual pairNormalizedCutoff
  rw [ite_eq_left S]
  change Real.arcosh ((s-d)/h)-Real.log s+Real.log (m*n)=_
  rw [Real.arcosh,E,Real.log_mul (div_ne_zero SP.ne' P.ne') WP.ne',
    Real.log_div SP.ne' P.ne']
  ring

theorem original_cutoff_log_residual_tendsto (m n : ℝ) (M : 0<m) (N : 0<n) :
    Tendsto (pairResidual m n) atTop (𝓝 0) := by
  have D : Tendsto (fun s : ℝ => (m^2+n^2)/s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have H : Tendsto (fun s : ℝ => (2*m*n)/s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have K := (((D.const_sub (1:ℝ)).pow 2).sub (H.pow 2)).sqrt
  have R : Tendsto (residualArg m n) atTop (𝓝 1) := by
    have B := ((D.const_sub (1:ℝ)).add K).div_const 2
    have hn : ((1-0+Real.sqrt ((1-0)^2-0^2))/2:ℝ)=1 := by norm_num
    rw [hn] at B
    exact B
  have Q := (Real.continuousAt_log one_ne_zero).tendsto.comp R
  simp only [Real.log_one] at Q
  apply Q.congr'
  filter_upwards [eventually_gt_atTop ((m+n)^2)] with s hs
  exact (original_occupied_cutoff_log_residual m n s M N hs).2.symm

theorem original_occupied_cutoff_residual_deriv (m n s : ℝ) (M : 0<m) (N : 0<n)
    (S : (m+n)^2<s) :
    HasDerivAt (pairResidual m n) (measuredNormalizedPair m n s/s-s⁻¹) s := by
  let d := m^2+n^2
  let h := 2*m*n
  have H : 0<h := by unfold h; positivity
  have P : 0<s := (sq_pos_of_pos (add_pos M N)).trans S
  have D : d+h=(m+n)^2 := by unfold d h; ring
  have K : 1<(s-d)/h := (lt_div_iff₀ H).2 (by linarith)
  have dL : HasDerivAt (fun x : ℝ => (x-d)/h) h⁻¹ s := by
    simpa only [id_eq,one_div] using ((hasDerivAt_id s).sub_const d).div_const h
  have AC := (Real.hasDerivAt_arcosh K).comp s dL
  change HasDerivAt (fun x : ℝ => Real.arcosh ((x-d)/h))
    ((Real.sqrt (((s-d)/h)^2-1))⁻¹*h⁻¹) s at AC
  have AA : HasDerivAt (pairNormalizedCutoff m n) ((Real.sqrt (((s-d)/h)^2-1))⁻¹*h⁻¹) s := by
    apply AC.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds S] with q hq
    unfold pairNormalizedCutoff
    have hq' : (m+n)^2<q := hq
    rw [ite_eq_left hq']
  have F := ((AA.sub (Real.hasDerivAt_log P.ne')).add_const (Real.log (m*n)))
  have DP : 0<pairDiscriminant m n s := by
    unfold pairDiscriminant
    exact mul_pos (sub_pos.mpr S) (sub_pos.mpr
      ((show (m-n)^2≤(m+n)^2 by nlinarith [mul_pos M N]).trans_lt S))
  have SQ : Real.sqrt (((s-d)/h)^2-1)=Real.sqrt (pairDiscriminant m n s)/h := by
    have P' : pairDiscriminant m n s=(s-d)^2-h^2 := by
      unfold pairDiscriminant d h
      ring
    rw [show ((s-d)/h)^2-1=pairDiscriminant m n s/h^2 by rw [P']; field_simp [H.ne'],
      Real.sqrt_div DP.le,Real.sqrt_sq H.le]
  change HasDerivAt (pairResidual m n) _ s at F
  convert F using 1
  unfold measuredNormalizedPair
  rw [SQ,ite_eq_left S]
  field_simp [P.ne',H.ne',(Real.sqrt_pos.2 DP).ne']

#print axioms original_occupied_cutoff_log_residual
#print axioms original_cutoff_log_residual_tendsto
#print axioms original_occupied_cutoff_residual_deriv
end
end SAQG.Full.Dynamics.MovingShearUVResidual
