import Dynamics.Section16LoadedPoles
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Original §16 common all-mode gap shift, with the exact prepared
single-port determinant ratio. The common shift is not a derivative
with respect to the independent rank-one load. -/
namespace SAQG.Full.Dynamics.Section16StaticTrace
open SAQG.Quantum SAQG.Full.Dynamics.Section16LoadedPoles Matrix Set Filter
open scoped Matrix BigOperators Topology
noncomputable section
set_option maxHeartbeats 1050000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem loaded_trace_affine (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) :
    (∑ i, (loadedPort S c hc).mass i)=(∑ i, S.mass i^2)+c := by
  change (∑ j, (loaded_posDef S c hc).isHermitian.eigenvalues j) = _
  calc
    _ = (loadedSquaredMass S c).trace := by
      simpa only [RCLike.ofReal_real_eq_id,id_eq] using
        (loaded_posDef S c hc).isHermitian.trace_eq_sum_eigenvalues.symm
    _ = _ := by
      unfold loadedSquaredMass
      rw [Matrix.trace_add,Matrix.trace_diagonal,Matrix.trace_smul,Matrix.trace_vecMulVec]
      have hh : spectralColumn S ⬝ᵥ spectralColumn S = 1 := by
        unfold dotProduct
        simpa only [pow_two] using spectralColumn_unit S
      rw [hh,smul_eq_mul,mul_one]

theorem shifted_det_product (S : SpectralPort ι) (c t : ℝ) (hc : 0≤c) :
    (shiftedMass S c t).det=∏ i, ((loadedPort S c hc).mass i+t) := by
  let B := loadedSquaredMass S c
  let U : Matrix ι ι ℝ := (loaded_posDef S c hc).isHermitian.eigenvectorUnitary
  have hU : Uᵀ*U=1 := by
    rw [transpose_star_real]
    exact Unitary.coe_star_mul_self (loaded_posDef S c hc).isHermitian.eigenvectorUnitary
  have hD : Uᵀ*B*U=diagonal (loadedPort S c hc).mass :=
    support_orthonormal_diagonalization B (loaded_posDef S c hc)
  have hS : Uᵀ*shiftedMass S c t*U=diagonal (fun i=>(loadedPort S c hc).mass i+t) := by
    unfold shiftedMass
    change Uᵀ*(B+t • (1:Matrix ι ι ℝ))*U=_
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hD,hU]
    ext i j
    by_cases h : i=j
    · subst j
      simp
    · simp [h]
  have H := congrArg Matrix.det hS
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal] at H
  have hJ : Uᵀ.det*U.det=1 := by rw [← Matrix.det_mul,hU,Matrix.det_one]
  calc
    _ = (Uᵀ.det*U.det)*(shiftedMass S c t).det := by rw [hJ,one_mul]
    _ = _ := by rw [mul_right_comm]; exact H

def entropyTrace (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) (Λsq t : ℝ) : ℝ :=
  ∑ i, ((loadedPort S c hc).mass i+t)*
    (Real.log ((loadedPort S c hc).mass i+t)-Real.log Λsq)

def entropyRectangle (S : SpectralPort ι) (x a b : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (Λsq t : ℝ) : ℝ :=
  entropyTrace S (x+a+b) (by positivity) Λsq t+entropyTrace S x hx Λsq t-
  entropyTrace S (x+a) (by positivity) Λsq t-entropyTrace S (x+b) (by positivity) Λsq t

theorem entropy_trace_literal (S : SpectralPort ι) (c : ℝ) (hc : 0≤c)
    (Λsq t : ℝ) (hΛ : 0<Λsq) (ht : 0≤t) :
    entropyTrace S c hc Λsq t =
      ∑ i, ((loadedPort S c hc).mass i+t)*Real.log (((loadedPort S c hc).mass i+t)/Λsq) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_div (add_pos_of_pos_of_nonneg ((loadedPort S c hc).positive i) ht).ne' hΛ.ne']

theorem entropy_trace_scale_shift (S : SpectralPort ι) (c : ℝ) (hc : 0≤c) (Λsq t : ℝ) :
    entropyTrace S c hc Λsq t =
      entropyTrace S c hc 1 t-Real.log Λsq*((∑ i, S.mass i^2)+c+(Fintype.card ι : ℝ)*t) := by
  unfold entropyTrace
  simp only [Real.log_one,sub_zero,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,loaded_trace_affine]
  ring

theorem entropy_rectangle_scale_invariant (S : SpectralPort ι) (x a b : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (Λsq t : ℝ) :
    entropyRectangle S x a b hx ha hb Λsq t=entropyRectangle S x a b hx ha hb 1 t := by
  unfold entropyRectangle
  rw [entropy_trace_scale_shift S (x+a+b) _ Λsq,entropy_trace_scale_shift S x hx Λsq,
    entropy_trace_scale_shift S (x+a) _ Λsq,entropy_trace_scale_shift S (x+b) _ Λsq]
  ring

theorem entropy_trace_derivative (S : SpectralPort ι) (c : ℝ) (hc : 0≤c)
    (Λsq t : ℝ) (ht : 0≤t) :
    HasDerivAt (entropyTrace S c hc Λsq)
      (Real.log (shiftedMass S c t).det+(Fintype.card ι : ℝ)*(1-Real.log Λsq)) t := by
  let m := (loadedPort S c hc).mass
  have hp (i : ι) : 0<m i+t := add_pos_of_pos_of_nonneg ((loadedPort S c hc).positive i) ht
  have hi (i : ι) : HasDerivAt
    (fun s => (m i+s)*(Real.log (m i+s)-Real.log Λsq))
    (Real.log (m i+t)+(1-Real.log Λsq)) t := by
    have hs : HasDerivAt (fun s : ℝ => m i+s) 1 t := (hasDerivAt_id t).const_add (m i)
    have hlog : HasDerivAt (fun s : ℝ=>Real.log (m i+s)-Real.log Λsq) (m i+t)⁻¹ t := by
      simpa only [mul_one,Function.comp_apply] using
        (((Real.hasDerivAt_log (hp i).ne').comp t hs).sub_const (Real.log Λsq))
    have H := hs.mul hlog
    convert H using 1
    simp only [one_mul,mul_inv_cancel₀ (hp i).ne']
    ring
  have H := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  rw [shifted_det_product S c t hc,Real.log_prod (fun i _=>(hp i).ne')]
  exact H

theorem entropy_rectangle_derivative (S : SpectralPort ι) (x a b : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (Λsq t : ℝ) (ht : 0≤t) :
    HasDerivAt (entropyRectangle S x a b hx ha hb Λsq) (-staticDensity S.dynamics x a b t) t := by
  have h0 : 0<(shiftedMass S 0 t).det := by
    rw [shifted_det_product S 0 t le_rfl]
    exact Finset.prod_pos (fun i _=>add_pos_of_pos_of_nonneg ((loadedPort S 0 le_rfl).positive i) ht)
  have hT : 0≤S.T t := by unfold SpectralPort.T; positivity
  have hload (c : ℝ) (hc : 0≤c) : 0<1+c*S.T t :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc hT)
  have hlog (c : ℝ) (hc : 0≤c) :
      Real.log (shiftedMass S c t).det=Real.log (shiftedMass S 0 t).det+Real.log (1+c*S.T t) := by
    rw [loaded_det_per_copy S c t ht,Real.log_mul h0.ne' (hload c hc).ne']
  have H := (((entropy_trace_derivative S (x+a+b) (by positivity) Λsq t ht).add
    (entropy_trace_derivative S x hx Λsq t ht)).sub
    (entropy_trace_derivative S (x+a) (by positivity) Λsq t ht)).sub
    (entropy_trace_derivative S (x+b) (by positivity) Λsq t ht)
  change HasDerivAt (entropyRectangle S x a b hx ha hb Λsq) _ t at H
  convert H using 1
  unfold staticDensity
  rw [S.dynamics_T,hlog (x+a+b) (by positivity),hlog x hx,
    hlog (x+a) (by positivity),hlog (x+b) (by positivity)]
  rw [Real.log_div (mul_ne_zero (hload _ (by positivity)).ne' (hload _ (by positivity)).ne')
    (mul_ne_zero (hload _ hx).ne' (hload _ (by positivity)).ne'),
    Real.log_mul (hload _ (by positivity)).ne' (hload _ (by positivity)).ne',
    Real.log_mul (hload _ hx).ne' (hload _ (by positivity)).ne']
  ring

private def entropyRemainder (y t : ℝ) : ℝ := (y+t)*Real.log (1+y/t)-y

theorem scalar_entropy_remainder_tends_zero (y : ℝ) (hy : 0<y) :
    Tendsto (entropyRemainder y) atTop (𝓝 0) := by
  have h := (Real.hasDerivAt_log (one_ne_zero : (1:ℝ)≠0)).tendsto_slope_zero_right
  have h1 : Tendsto (fun u : ℝ => Real.log (1+u)/u) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [Real.log_one,sub_zero,smul_eq_mul,inv_one,div_eq_mul_inv,mul_comm] using h
  have h2 : Tendsto (fun t : ℝ => y/t) atTop (𝓝 (0:ℝ)) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_const_nhds (x:=y)).mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have h3 : Tendsto (fun t : ℝ => y/t) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_pos hy ht
  have hx := (((tendsto_const_nhds (x:=(1:ℝ))).add h2).mul
    ((tendsto_const_nhds (x:=y)).mul (h1.comp h3))).sub (tendsto_const_nhds (x:=y))
  have hh : Tendsto (fun t : ℝ => (1+y/t)*(y*(Real.log (1+y/t)/(y/t)))-y) atTop (𝓝 0) := by
    simpa only [add_zero,mul_one,one_mul,sub_self,Function.comp_apply] using hx
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold entropyRemainder
  field_simp [hy.ne',ht.ne']
  ring

private theorem entropy_trace_remainder_split (S : SpectralPort ι) (c : ℝ) (hc : 0≤c)
    (Λsq t : ℝ) (ht : 0<t) :
    entropyTrace S c hc Λsq t =
      (Real.log t-Real.log Λsq)*((∑ i, S.mass i^2)+c+(Fintype.card ι : ℝ)*t) +
      ((∑ i, S.mass i^2)+c) + ∑ i, entropyRemainder ((loadedPort S c hc).mass i) t := by
  let m := (loadedPort S c hc).mass
  have H (i : ι) : (m i+t)*(Real.log (m i+t)-Real.log Λsq)=
      (Real.log t-Real.log Λsq)*(m i+t)+m i+entropyRemainder (m i) t := by
    have hp := (loadedPort S c hc).positive i
    have hlog : Real.log (m i+t)=Real.log t+Real.log (1+m i/t) := by
      rw [← Real.log_mul ht.ne' (by unfold m; positivity)]
      congr 1
      field_simp [ht.ne']
      ring
    unfold entropyRemainder
    rw [hlog]
    ring
  unfold entropyTrace
  change (∑ i, (m i+t)*(Real.log (m i+t)-Real.log Λsq))=_
  simp_rw [H,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  dsimp only [m]
  rw [loaded_trace_affine S c hc]

theorem entropy_rectangle_tends_zero (S : SpectralPort ι) (x a b : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (Λsq : ℝ) :
    Tendsto (entropyRectangle S x a b hx ha hb Λsq) atTop (𝓝 0) := by
  let r (c : ℝ) (hc : 0≤c) (t : ℝ) := ∑ i, entropyRemainder ((loadedPort S c hc).mass i) t
  have H (c : ℝ) (hc : 0≤c) : Tendsto (r c hc) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun i _ =>
        scalar_entropy_remainder_tends_zero _ ((loadedPort S c hc).positive i)))
  have h := (((H (x+a+b) (by positivity)).add (H x hx)).sub (H (x+a) (by positivity))).sub
    (H (x+b) (by positivity))
  simp only [add_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold entropyRectangle
  rw [entropy_trace_remainder_split _ _ _ _ _ ht,entropy_trace_remainder_split _ _ _ _ _ ht,
    entropy_trace_remainder_split _ _ _ _ _ ht,entropy_trace_remainder_split _ _ _ _ _ ht]
  dsimp only [r,Pi.add_apply,Pi.sub_apply]
  ring

#print axioms loaded_trace_affine
#print axioms entropy_rectangle_scale_invariant
#print axioms entropy_rectangle_derivative
#print axioms entropy_rectangle_tends_zero
end
end SAQG.Full.Dynamics.Section16StaticTrace
