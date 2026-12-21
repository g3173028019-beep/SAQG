import Dynamics.MovingShearCentred

/-! §30: exact recentered inverse load chart and strict first-pair/pole
contrast from the same moving spectral port. -/
namespace SAQG.Full.Dynamics.MovingShearGapChart
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.MovingShearCentred SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Full.Dynamics.LowestLoadedRatio SAQG.Release.MeasuredFirstBranch
open SAQG.Release.FirstBandContactMeasure Matrix Set Filter
open scoped Matrix BigOperators Topology
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def gapAt (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0 ≤ x) : ℝ :=
  (loadedPort S x hx).mass (secondIndex S B x hx)-lowest S x

theorem actual_gapAt_pos (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0 ≤ x)
    (hw : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S)) :
    0 < gapAt S B x hx :=
  sub_pos.mpr (intercept_lowest_strict S x hx hw hd _ (secondIndex_spec S B x hx).1)

theorem actual_first_projector_pos (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0 ≤ x)
    (hw : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S)) :
    0 < chartWeight S B x := by
  rw [chartWeight_eq S B x hx hw hd]
  exact intercept_projector_positive S x hx hw hd _

theorem return_denom_pos (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0 ≤ x)
    {h : ℝ} (hh : h < gapAt S B x hx) (i : ι) (hi : i ≠ firstIndex S x hx) :
    0 < (loadedPort S x hx).mass i-lowest S x-h := by
  have hk := (secondIndex_spec S B x hx).2 i hi
  unfold gapAt at hh
  linarith

theorem original_return_positive (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0 ≤ x)
    (hw : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S)) {h : ℝ}
    (hh : h < gapAt S B x hx) :
    0 < higherReturn S x hx h ∧ 0 ≤ higherReturnSlope S x hx h := by
  unfold higherReturn higherReturnSlope
  have hD (i : ι) (hi : i ∈ Finset.univ.erase (firstIndex S x hx)) :=
    return_denom_pos S B x hx hh i (Finset.mem_erase.mp hi).1
  have hP (i : ι) := intercept_projector_positive S x hx hw hd i
  refine ⟨Finset.sum_pos' (fun i hi => (div_pos (hP i) (hD i hi)).le) ?_,
    Finset.sum_nonneg (fun i _ => div_nonneg (hP i).le (sq_nonneg _))⟩
  let j := secondIndex S B x hx
  have he : j ∈ Finset.univ.erase (firstIndex S x hx) :=
    Finset.mem_erase.mpr ⟨(secondIndex_spec S B x hx).1,Finset.mem_univ _⟩
  exact ⟨j,he,div_pos (hP j) (hD j he)⟩

def centredRatio (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0 ≤ x) (h : ℝ) : ℝ :=
  (chartWeight S B x-h*higherReturn S x hx h)/
    (chartWeight S B x+h^2*higherReturnSlope S x hx h)

def centredWeight (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0 ≤ x) (h : ℝ) : ℝ :=
  (chartWeight S B x-h*higherReturn S x hx h)^2/
    (chartWeight S B x+h^2*higherReturnSlope S x hx h)

theorem original_rank_one_opening_data (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x τ : ℝ) (hx : 0 ≤ x) (hτ : 0 < τ)
    (hw : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (hwin : lowest S (x+τ)-lowest S x < gapAt S B x hx) :
    let h := lowest S (x+τ)-lowest S x
    τ = h/(chartWeight S B x-h*higherReturn S x hx h) ∧
    chartWeight S B (x+τ) = centredWeight S B x hx h ∧
    τ*chartWeight S B (x+τ)/h = centredRatio S B x hx h ∧
    0 < centredRatio S B x hx h ∧ centredRatio S B x hx h < 1 := by
  intro h
  let q := chartWeight S B x
  let X := higherReturn S x hx h
  let Y := higherReturnSlope S x hx h
  let v := chartWeight S B (x+τ)
  have c : 0 ≤ x+τ := add_nonneg hx hτ.le
  have hp : 0 < h := sub_pos.mpr (lowest_strictMonoOn S B hw hd hx c (by linarith))
  have hq : 0 < q := actual_first_projector_pos S B x hx hw hd
  obtain ⟨hX,hY⟩ := original_return_positive S B x hx hw hd hwin
  have hWin' : lowest S (x+τ) < (loadedPort S x hx).mass (secondIndex S B x hx) := by
    unfold gapAt at hwin
    linarith
  obtain ⟨hSec,hNorm⟩ := original_centre_secular_tomography S B x τ hx hτ hw hd hWin'
  change q/h-τ⁻¹=X at hSec
  change v*(τ^2*(q/h^2+Y))=1 at hNorm
  have hN : q-h*X = h/τ := by
    field_simp [hp.ne',hτ.ne'] at hSec ⊢
    linarith
  have hD : 0 < q+h^2*Y := add_pos_of_pos_of_nonneg hq (mul_nonneg (sq_nonneg _) hY)
  have hA : 0 < q-h*X := hN ▸ div_pos hp hτ
  have he : τ = h/(q-h*X) := by
    rw [hN]; field_simp [hp.ne',hτ.ne']
  have hK : v = (q-h*X)^2/(q+h^2*Y) := by
    apply (eq_div_iff hD.ne').2
    rw [hN]
    field_simp [hp.ne',hτ.ne'] at hNorm ⊢
    linear_combination hNorm
  have hR : τ*v/h = (q-h*X)/(q+h^2*Y) := by
    rw [hK,hN]
    field_simp [hp.ne',hτ.ne',hD.ne']
  refine ⟨he,hK,hR,div_pos hA hD,(div_lt_one hD).2 ?_⟩
  linarith [mul_pos hp hX,mul_nonneg (sq_nonneg h) hY]

theorem original_window_ratio_centre (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (h : ℝ) (hh : h ∈ Ioo (0:ℝ) (lowest S (x+min a b)-lowest S x))
    (hwin : h < gapAt S B x hx) :
    regularRatio S B.first (lowest S x+h) (lowest S x) = centredRatio S B x hx h ∧
    inverseGap (lowest S) x a b h = h/(chartWeight S B x-h*higherReturn S x hx h) ∧
    0 < centredRatio S B x hx h ∧ centredRatio S B x hx h < 1 := by
  let d := min a b
  let L := lowest S
  let τ := inverseGap L x a b h
  let f := gapOutline L x
  have hd' : 0 < d := lt_min ha hb
  have hf : ContinuousOn f (Icc (0:ℝ) d) :=
    ((lowest_lip_domain S).continuousOn.comp (by fun_prop)
      (fun t (ht : t ∈ Icc (0:ℝ) d) => show x+t ∈ Ici (0:ℝ) from add_nonneg hx ht.1)).sub
        continuousOn_const
  have him : h ∈ f '' Icc (0:ℝ) d := by
    apply intermediate_value_Icc hd'.le hf
    change h ∈ Icc (L (x+0)-L x) (L (x+d)-L x)
    simpa only [add_zero,sub_self] using (Ioo_subset_Icc_self hh)
  have ht : τ ∈ Icc (0:ℝ) d := Function.invFunOn_mem (by
    obtain ⟨t,ht,ht'⟩ := him
    exact ⟨t,ht,ht'⟩)
  have he : f τ = h := Function.invFunOn_eq (by
    obtain ⟨t,ht,ht'⟩ := him
    exact ⟨t,ht,ht'⟩)
  change L (x+τ)-L x = h at he
  have hτ : 0 < τ := by
    apply ht.1.lt_of_ne
    intro hz
    have eq : h=0 := by simpa [← hz] using he.symm
    exact hh.1.ne' eq
  have hWin : lowest S (x+τ)-lowest S x < gapAt S B x hx := by
    rw [show lowest S (x+τ)-lowest S x=h from he]; exact hwin
  obtain ⟨hInv,_,hR,hPos,hLt⟩ :=
    original_rank_one_opening_data S B x τ hx hτ hw hd hWin
  rw [he] at hInv hR hPos hLt
  refine ⟨?_,hInv,hPos,hLt⟩
  rw [← actual_loadRatio_eq S B x a b hx ha hb hw hd h hh]
  exact hR

theorem actual_return_derivative (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x : ℝ) (hx : 0 ≤ x) {h : ℝ} (hh : h < gapAt S B x hx) :
    HasDerivAt (higherReturn S x hx) (higherReturnSlope S x hx h) h := by
  unfold higherReturn higherReturnSlope
  apply HasDerivAt.fun_sum
  intro i hi
  have h0 := (return_denom_pos S B x hx hh i (Finset.mem_erase.mp hi).1).ne'
  have ha := (hasDerivAt_id h).const_sub ((loadedPort S x hx).mass i-lowest S x)
  have H := (hasDerivAt_const h ((loadedPort S x hx).p i)).div ha h0
  change HasDerivAt ((fun _ : ℝ => (loadedPort S x hx).p i) /
    fun y => (loadedPort S x hx).mass i-lowest S x-id y)
    ((loadedPort S x hx).p i / ((loadedPort S x hx).mass i-lowest S x-h)^2) h
  simpa only [id_eq,zero_mul,mul_neg_one,zero_sub,neg_neg] using H

theorem slope_cont_at (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x : ℝ) (hx : 0 ≤ x) {h : ℝ} (hh : h < gapAt S B x hx) :
    ContDiffAt ℝ 1 (higherReturnSlope S x hx) h := by
  unfold higherReturnSlope
  apply ContDiffAt.sum
  intro i hi
  exact contDiffAt_const.div ((contDiffAt_const.sub contDiffAt_id).pow 2)
    (pow_ne_zero _ (return_denom_pos S B x hx hh i (Finset.mem_erase.mp hi).1).ne')

#print axioms actual_gapAt_pos
#print axioms original_return_positive
#print axioms original_rank_one_opening_data
#print axioms original_window_ratio_centre
#print axioms actual_return_derivative
#print axioms slope_cont_at
end
end SAQG.Full.Dynamics.MovingShearGapChart
