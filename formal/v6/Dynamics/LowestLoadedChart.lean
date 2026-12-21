import Dynamics.LowestLoadedRayleigh
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A smooth scalar chart for the actual lowest eigenvalue of the
loaded rank-one port, including the unperturbed endpoint. The chart
clears the single secular pole before taking the inverse. -/
namespace SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open Matrix Set Filter
open scoped Matrix Topology
noncomputable section
set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def regularSum (S : SpectralPort ι) (j : ι) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, S.w i/(baseGap S i-t)

def regularSlope (S : SpectralPort ι) (j : ι) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, S.w i/(baseGap S i-t)^2

def chartDen (S : SpectralPort ι) (j : ι) (t : ℝ) : ℝ :=
  S.w j-(t-baseGap S j)*regularSum S j t

/-- This quantity is the applied load for the lowest root on the true
first-gap branch.  It is regular at the unperturbed first mass. -/
def loadChart (S : SpectralPort ι) (j : ι) (t : ℝ) : ℝ :=
  (t-baseGap S j)/chartDen S j t

def chartSlope (S : SpectralPort ι) (j : ι) (t : ℝ) : ℝ :=
  (S.w j+(t-baseGap S j)^2*regularSlope S j t)/(chartDen S j t)^2

omit [Nonempty ι] in
private theorem secular_split (S : SpectralPort ι) (j : ι) (t : ℝ) :
    secular S t = regularSum S j t+S.w j/(baseGap S j-t) := by
  unfold secular regularSum
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm

omit [Nonempty ι] in
private theorem slope_split (S : SpectralPort ι) (j : ι) (t : ℝ) :
    secularSlope S t = regularSlope S j t+S.w j/(baseGap S j-t)^2 := by
  unfold secularSlope regularSlope
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm

private theorem other_gap (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ)
    (hc : 0 ≤ c) (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S))
    (i : ι) (hi : i ≠ B.first) : lowest S c ≠ baseGap S i := by
  rcases hc.eq_or_lt with h|h
  · subst c
    rw [zero_load_first]
    exact hd.ne hi.symm
  · intro he
    exact loaded_eigenvalue_avoids_base S c h hv hd _ _
      ((lowest_eq S c hc).symm.trans he)

omit [Nonempty ι] in
private theorem regularSum_hasDerivAt (S : SpectralPort ι) (j : ι) (t : ℝ)
    (h : ∀ i, i ≠ j → t ≠ baseGap S i) :
    HasDerivAt (regularSum S j) (regularSlope S j t) t := by
  unfold regularSum regularSlope
  apply HasDerivAt.fun_sum
  intro i hi
  have hn : baseGap S i-t ≠ 0 := sub_ne_zero.mpr (h i (Finset.mem_erase.mp hi).1).symm
  have H := (hasDerivAt_const t (S.w i)).div ((hasDerivAt_id t).const_sub (baseGap S i)) hn
  change HasDerivAt ((fun _ : ℝ => S.w i) / fun y => baseGap S i-id y)
      (S.w i/(baseGap S i-t)^2) t
  simpa only [id_eq,zero_mul,mul_neg_one,zero_sub,neg_neg] using H

omit [Nonempty ι] in
private theorem regularSum_smooth (S : SpectralPort ι) (j : ι) (t : ℝ)
    (h : ∀ i, i ≠ j → t ≠ baseGap S i) : ContDiffAt ℝ 2 (regularSum S j) t := by
  unfold regularSum
  apply ContDiffAt.sum
  intro i hi
  have hn : baseGap S i-t ≠ 0 := sub_ne_zero.mpr (h i (Finset.mem_erase.mp hi).1).symm
  exact contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) hn

omit [Nonempty ι] in
private theorem chart_hasDerivAt (S : SpectralPort ι) (j : ι) (t : ℝ)
    (h : ∀ i, i ≠ j → t ≠ baseGap S i) (hn : chartDen S j t ≠ 0) :
    HasDerivAt (loadChart S j) (chartSlope S j t) t := by
  have hN := (hasDerivAt_id t).sub_const (baseGap S j)
  have hD := (hN.mul (regularSum_hasDerivAt S j t h)).const_sub (S.w j)
  have hQ := hN.div hD hn
  convert hQ using 1
  · rfl
  · unfold chartSlope chartDen
    simp only [id_eq,Pi.mul_apply]
    ring

omit [Nonempty ι] in
private theorem chart_smooth (S : SpectralPort ι) (j : ι) (t : ℝ)
    (h : ∀ i, i ≠ j → t ≠ baseGap S i) (hn : chartDen S j t ≠ 0) :
    ContDiffAt ℝ 2 (loadChart S j) t := by
  have hN : ContDiffAt ℝ 2 (fun y : ℝ => y-baseGap S j) t :=
    contDiffAt_id.sub contDiffAt_const
  exact hN.div (contDiffAt_const.sub (hN.mul (regularSum_smooth S j t h))) hn

private theorem chart_identity (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ)
    (hc : 0 ≤ c) (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) :
    c*chartDen S B.first (lowest S c) = lowest S c-baseGap S B.first := by
  rcases hc.eq_or_lt with h|h
  · subst c
    rw [zero_load_first S B, zero_mul, sub_self]
  · let t := lowest S c
    have ht : 0 < t-baseGap S B.first := sub_pos.mpr (lowest_in_first_gap S B c h hv hd).1
    have hG : secular S t = -c⁻¹ := by
      change secular S (lowest S c) = -c⁻¹
      rw [lowest_eq S c hc]
      exact loaded_secular_equation S c h hv hd _
    rw [secular_split S B.first t] at hG
    have hn : baseGap S B.first-t ≠ 0 := by linarith
    change c*chartDen S B.first t = t-baseGap S B.first
    unfold chartDen
    have hE := congrArg (fun v : ℝ => (c*(baseGap S B.first-t))*v) hG
    field_simp [h.ne',hn] at hE
    nlinarith

theorem chart_denom_nonzero (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ)
    (hc : 0 ≤ c) (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) :
    chartDen S B.first (lowest S c) ≠ 0 := by
  rcases hc.eq_or_lt with h|h
  · subst c
    unfold chartDen
    rw [zero_load_first S B,sub_self,zero_mul,sub_zero]
    exact (hv B.first).ne'
  · intro hz
    have hh := chart_identity S B c hc hv hd
    rw [hz,mul_zero] at hh
    exact (sub_pos.mpr (lowest_in_first_gap S B c h hv hd).1).ne' hh.symm

theorem chart_inverts_actual (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ)
    (hc : 0 ≤ c) (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) :
    loadChart S B.first (lowest S c) = c := by
  unfold loadChart
  apply (div_eq_iff (chart_denom_nonzero S B c hc hv hd)).2
  exact (chart_identity S B c hc hv hd).symm

omit [Nonempty ι] in
private theorem regularSlope_nonneg (S : SpectralPort ι) (j : ι) (t : ℝ) :
    0 ≤ regularSlope S j t := by
  exact Finset.sum_nonneg fun i _ => div_nonneg (S.w_nonneg i) (sq_nonneg _)

private theorem chart_slope_pos (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ)
    (hc : 0 ≤ c) (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) :
    0 < chartSlope S B.first (lowest S c) := by
  have ha := hv B.first
  have hb := regularSlope_nonneg S B.first (lowest S c)
  have hc' := chart_denom_nonzero S B c hc hv hd
  unfold chartSlope
  exact div_pos (add_pos_of_pos_of_nonneg ha (mul_nonneg (sq_nonneg _) hb))
    (sq_pos_of_ne_zero hc')

/-- The literal unperturbed point: the port projection on the first
loaded eigenvector is the physically measured bare first weight. -/
theorem zero_first_weight (S : SpectralPort ι) (B : BaseFirstTwo S)
    (hd : Function.Injective (baseGap S)) :
    (loadedPort S 0 le_rfl).p (firstIndex S 0 le_rfl) = S.w B.first := by
  let i := firstIndex S 0 le_rfl
  let u := eigenVec S 0 le_rfl i
  let e := spectralColumn S
  have ht : (loadedPort S 0 le_rfl).mass i = baseGap S B.first :=
    (lowest_eq S 0 le_rfl).symm.trans (zero_load_first S B)
  have hZero (k : ι) (hk : k ≠ B.first) : u k = 0 := by
    have h := loaded_coordinate_equation S 0 le_rfl i k
    rw [ht,neg_zero,zero_mul,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hd.ne hk))
  have hNorm := eigenVec_orthogonal S 0 le_rfl i i
  have hSum : (u ⬝ᵥ u) = u B.first*u B.first := by
    unfold dotProduct
    apply Finset.sum_eq_single B.first
    · exact fun k _ hk => by simp [hZero k hk]
    · simp
  have hu1 : u B.first^2 = 1 := by
    change u ⬝ᵥ u = _ at hNorm
    rw [hSum,ite_eq_left rfl] at hNorm
    simpa [pow_two] using hNorm
  have hEU : e ⬝ᵥ u = e B.first*u B.first := by
    unfold dotProduct
    apply Finset.sum_eq_single B.first
    · exact fun k _ hk => by simp [hZero k hk]
    · simp
  rw [loaded_weight_overlap]
  change (e ⬝ᵥ u)^2 = _
  rw [hEU,mul_pow,hu1,mul_one,spectralColumn_sq]

theorem chart_inverse_slope_weight (S : SpectralPort ι) (B : BaseFirstTwo S)
    (c : ℝ) (hc : 0 ≤ c) (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) :
    (chartSlope S B.first (lowest S c))⁻¹ = (loadedPort S c hc).p (firstIndex S c hc) := by
  rcases hc.eq_or_lt with h|h
  · subst c
    rw [zero_first_weight S B hd,zero_load_first S B]
    unfold chartSlope chartDen
    have hP := (hv B.first).ne'
    simp only [sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_mul,add_zero,sub_zero]
    field_simp [hP]
  · let t := lowest S c
    have ht : 0 < t-baseGap S B.first := sub_pos.mpr (lowest_in_first_gap S B c h hv hd).1
    have ht' : baseGap S B.first-t ≠ 0 := by linarith
    have hchart : chartDen S B.first t = (t-baseGap S B.first)/c := by
      apply (eq_div_iff h.ne').2
      rw [mul_comm]
      exact chart_identity S B c hc hv hd
    have hS : chartSlope S B.first t = c^2*secularSlope S t := by
      unfold chartSlope
      rw [hchart,slope_split S B.first t]
      field_simp [ht.ne',ht',h.ne']
      ring
    change (chartSlope S B.first t)⁻¹ = _
    rw [hS]
    change (c^2*secularSlope S (lowest S c))⁻¹ = _
    rw [lowest_eq S c hc]
    exact (loaded_weight_secular S c h hv hd (firstIndex S c hc)).symm

/-- Existence of a C² scalar eigenvalue chart through every actual
nonnegative load, with the exact loaded projector as its derivative.
At zero it is a real extension agreeing with the physical branch only
on the allowed nonnegative load side. -/
theorem actual_lowest_local_chart (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ)
    (hc : 0 ≤ c) (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) :
    ∃ f : ℝ → ℝ, ContDiffAt ℝ 2 f c ∧ f =ᶠ[𝓝[Ici 0] c] lowest S ∧
      HasDerivAt f ((loadedPort S c hc).p (firstIndex S c hc)) c := by
  let t := lowest S c
  let q := chartSlope S B.first t
  let g := loadChart S B.first
  have hn := chart_denom_nonzero S B c hc hv hd
  have hC := chart_smooth S B.first t (other_gap S B c hc hv hd) hn
  have hD := chart_hasDerivAt S B.first t (other_gap S B c hc hv hd) hn
  have hP : q ≠ 0 := (chart_slope_pos S B c hc hv hd).ne'
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 q hP)
  have hA : HasFDerivAt g (A : ℝ →L[ℝ] ℝ) t := by
    exact hD.hasFDerivAt_equiv hP
  have hC₀ : (2 : WithTop ENat) ≠ 0 := by norm_num
  let f := hC.localInverse hA hC₀
  have hgt : g t = c := chart_inverts_actual S B c hc hv hd
  have hStrict : HasStrictDerivAt g q t := hC.hasStrictDerivAt hD hC₀
  have hSmooth := hC.to_localInverse hA hC₀
  change ContDiffAt ℝ 2 f (g t) at hSmooth
  rw [hgt] at hSmooth
  have hdF := hStrict.to_localInverse hP
  change HasStrictDerivAt f q⁻¹ (g t) at hdF
  rw [hgt,chart_inverse_slope_weight S B c hc hv hd] at hdF
  refine ⟨f,hSmooth,?_,hdF.hasDerivAt⟩
  have hTc : Tendsto (lowest S) (𝓝[Ici 0] c) (𝓝 t) :=
    ((lowest_lip_domain S).continuousOn c hc)
  have hLeft : ∀ᶠ y in 𝓝 t, f (g y) = y := hStrict.eventually_left_inverse hP
  filter_upwards [hTc.eventually hLeft,self_mem_nhdsWithin] with y hy hy'
  have H : g (lowest S y) = y := chart_inverts_actual S B y hy' hv hd
  rwa [H] at hy

/-- The nonzero derivative equals the true projector weight at each
strictly positive load. -/
theorem lowest_hasDerivAt (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ)
    (hc : 0 < c) (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) :
    HasDerivAt (lowest S) ((loadedPort S c hc.le).p (firstIndex S c hc.le)) c := by
  obtain ⟨f,_,he,hf⟩ := actual_lowest_local_chart S B c hc.le hv hd
  have hF : Set.Ici (0:ℝ) ∈ 𝓝 c := mem_of_superset (Ioi_mem_nhds hc) Ioi_subset_Ici_self
  rw [nhdsWithin_eq_nhds.2 hF] at he
  exact hf.congr_of_eventuallyEq he.symm

omit [Nonempty ι] in
theorem loaded_projector_positive (S : SpectralPort ι) (c : ℝ) (hc : 0 < c)
    (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) (i : ι) :
    0 < (loadedPort S c hc.le).p i := by
  rw [loaded_weight_secular S c hc hv hd]
  apply inv_pos.mpr
  apply mul_pos (by positivity)
  unfold secularSlope
  refine Finset.sum_pos' (fun j _ => div_nonneg (S.w_nonneg j) (sq_nonneg _)) ?_
  refine ⟨i,Finset.mem_univ i, div_pos (hv i) (sq_pos_of_ne_zero ?_)⟩
  exact sub_ne_zero.mpr (loaded_eigenvalue_avoids_base S c hc hv hd i i).symm

/-- Strict load monotonicity on the literal closed physical half-line.
The left endpoint uses continuity, not differentiation through a
pole of the uncleared secular function. -/
theorem lowest_strictMonoOn (S : SpectralPort ι) (B : BaseFirstTwo S)
    (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) :
    StrictMonoOn (lowest S) (Ici (0:ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (lowest_lip_domain S).continuousOn
  intro c hc
  rw [interior_Ici] at hc
  change 0 < c at hc
  rw [(lowest_hasDerivAt S B c hc hv hd).deriv]
  exact loaded_projector_positive S c hc hv hd _

#print axioms lowest_hasDerivAt
#print axioms lowest_strictMonoOn

#print axioms chart_inverts_actual
#print axioms zero_first_weight
#print axioms actual_lowest_local_chart

end
end SAQG.Full.Dynamics.LowestLoadedChart
