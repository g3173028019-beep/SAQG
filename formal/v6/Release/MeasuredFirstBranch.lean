import Release.FirstBandContactMeasure
import Dynamics.LowestLoadedRatio

/-! Compose the actual loaded first branch with the measured 11 cut.
Every scalar entering the branch chart belongs to the actual rank-one
loaded matrix and its port, including zero load. -/
namespace SAQG.Release.MeasuredFirstBranch
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.FirstBandIsolation SAQG.Release.FirstBandContactMeasure
open SAQG.Release.FirstBandRelease SAQG.Release.ReleasedAnalyticIdentity
open SAQG.Release.ReleasedOpenBand SAQG.Release.MeasuredTimelike
open Matrix Set Filter MeasureTheory
open scoped Matrix ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1100000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Actual macroscopic lowest-mode weight, expressed in its scalar chart
rather than by differentiating the ordering of an eigenbasis. -/
def chartWeight (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ) : ℝ :=
  (chartSlope S B.first (lowest S c))⁻¹

theorem chartWeight_measurable (S : SpectralPort ι) (B : BaseFirstTwo S) :
    Measurable (chartWeight S B) := by
  unfold chartWeight chartSlope chartDen regularSum regularSlope
  have hm := lowest_measurable S
  fun_prop

theorem chartWeight_eq (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ) (hc : 0 ≤ c)
    (hv : ∀ i, 0 < S.w i) (hDist : Function.Injective (baseGap S)) :
    chartWeight S B c = (loadedPort S c hc).p (firstIndex S c hc) :=
  chart_inverse_slope_weight S B c hc hv hDist

/-- The actual lowest chart verifies the source's MeasuredElevenCut
interface, rather than passing the 11-branch identification as
an assumption. -/
theorem clamped_eleven_from_actual_matrix (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i) (hDist : Function.Injective (baseGap S))
    (j₂ : ι) (h₂ : ∀ i, i ≠ firstIndex S x hx →
      (loadedPort S x hx).mass j₂ ≤ (loadedPort S x hx).mass i) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let lo := 4*lowest S x
    let hi := min (4*lowest S (x+min a b))
      ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass j₂))^2)
    MeasuredElevenCut P (lowest S) (chartWeight S B) (inverseGap (lowest S) x a b) M x lo hi := by
  intro P lo hi
  exact actual_band_eleven S M x a b δ hx ha hb hd hg (chartWeight S B)
    (chartWeight_measurable S B) (fun c hc => chartWeight_eq S B c hc hv hDist)
    (lowest_strictMonoOn S B hv hDist)
    (fun c hc => by rw [chartWeight_eq S B c hc.le hv hDist]; exact lowest_hasDerivAt S B c hc hv hDist)
    j₂ h₂

/-- The chart's regular ratio is exactly the source load ratio throughout
the currently loaded first-contact range. This equality does not
require choosing the loaded frame at more than one point. -/
theorem actual_loadRatio_eq (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < S.w i) (hDist : Function.Injective (baseGap S))
    (h : ℝ) (hh : h ∈ Ioo (0:ℝ) (lowest S (x+min a b)-lowest S x)) :
    Threshold.loadRatio (inverseGap (lowest S) x a b) (chartWeight S B) x h =
      regularRatio S B.first (lowest S x+h) (lowest S x) := by
  let d := min a b
  let L := lowest S
  let v := L x
  let f := gapOutline L x
  let u := inverseGap L x a b h
  let C := loadChart S B.first
  have hd : 0 < d := lt_min ha hb
  have hC : ContinuousOn f (Icc (0:ℝ) d) := by
    exact ((lowest_lip_domain S).continuousOn.comp (by fun_prop)
      (fun t (ht : t ∈ Icc (0:ℝ) d) => show x+t ∈ Ici (0:ℝ) from add_nonneg hx ht.1)).sub continuousOn_const
  have hImage := intermediate_value_Icc hd.le hC
  have him : h ∈ f '' Icc (0:ℝ) d := hImage (by
    change h ∈ Icc (L (x+0)-L x) (L (x+d)-L x)
    simpa only [add_zero,sub_self] using (Ioo_subset_Icc_self hh))
  have hu : u ∈ Icc (0:ℝ) d := Function.invFunOn_mem (by
    obtain ⟨t,ht,ht'⟩ := him
    exact ⟨t,ht,ht'⟩)
  have hufu : f u = h := Function.invFunOn_eq (by
    obtain ⟨t,ht,ht'⟩ := him
    exact ⟨t,ht,ht'⟩)
  have hEq : L (x+u) = v+h := by
    change L (x+u)-v = h at hufu
    linarith
  have hxu : 0 ≤ x+u := by linarith [hu.1]
  have hD₁ : C (v+h) = x+u := by
    rw [← hEq]
    exact chart_inverts_actual S B (x+u) hxu hv hDist
  have hD₂ : C v = x := chart_inverts_actual S B x hx hv hDist
  have hn₁ : chartDen S B.first (v+h) ≠ 0 := by
    rw [← hEq]
    exact chart_denom_nonzero S B (x+u) hxu hv hDist
  have hn₂ : chartDen S B.first v ≠ 0 :=
    chart_denom_nonzero S B x hx hv hDist
  have hGap (t : ℝ) (ht : x ≤ t) (ht' : t ≤ x+d) (i : ι) (hi : i ≠ B.first) :
      L t ≠ baseGap S i := by
    have hd' : 0 < x+d := add_pos_of_nonneg_of_pos hx hd
    exact (lt_of_le_of_lt (lowest_monotone S (hx.trans ht) ht')
      ((lowest_in_first_gap S B (x+d) hd' hv hDist).2.trans_le (B.second_le i hi))).ne
  have h₁ : ∀ i, i ≠ B.first → v+h ≠ baseGap S i := by
    intro i hi
    rw [← hEq]
    exact hGap _ (by linarith [hu.1]) (by linarith [hu.2]) i hi
  have h₂ : ∀ i, i ≠ B.first → v ≠ baseGap S i := fun i hi =>
    hGap x le_rfl (by linarith) i hi
  have hne : v+h ≠ v := by linarith [hh.1]
  rw [← loadRatio_regular_eq S B.first (v+h) v h₁ h₂ hne hn₁ hn₂]
  change Threshold.loadRatio (inverseGap L x a b) (chartWeight S B) x h =
    ((C (v+h)-C v)/(v+h-v))*(chartSlope S B.first (v+h))⁻¹
  rw [hD₁,hD₂,show v+h-v=h by ring,show x+u-x=u by ring]
  unfold Threshold.loadRatio
  change u*chartWeight S B (x+u)/h =
    u/h*(chartSlope S B.first (v+h))⁻¹
  change u*(chartSlope S B.first (L (x+u)))⁻¹/h = _
  rw [hEq]
  ring

/-- Zero-load first eigenspace is also genuinely one-dimensional.
The positive-load secular noncollision proof is not used at c=0. -/
private theorem zero_lowest_mode_unique (S : SpectralPort ι) (B : BaseFirstTwo S)
    (hDist : Function.Injective (baseGap S)) {i : ι}
    (hi : (loadedPort S 0 le_rfl).mass i = lowest S 0) :
    i = firstIndex S 0 le_rfl := by
  let j := firstIndex S 0 le_rfl
  let u := eigenVec S 0 le_rfl i
  let v := eigenVec S 0 le_rfl j
  have hj : (loadedPort S 0 le_rfl).mass j = lowest S 0 := (lowest_eq S 0 le_rfl).symm
  have hzero (k : ι) (hk : (loadedPort S 0 le_rfl).mass k = lowest S 0)
      (l : ι) (hl : l ≠ B.first) : eigenVec S 0 le_rfl k l = 0 := by
    have h := loaded_coordinate_equation S 0 le_rfl k l
    rw [hk,zero_load_first S B,neg_zero,zero_mul,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hDist.ne hl))
  have hu0 (l : ι) (hl : l ≠ B.first) : u l = 0 := hzero i hi l hl
  have hv0 (l : ι) (hl : l ≠ B.first) : v l = 0 := hzero j hj l hl
  have hsingle (w z : ι → ℝ) (hw : ∀ l, l ≠ B.first → w l = 0) :
      w ⬝ᵥ z = w B.first*z B.first := by
    unfold dotProduct
    apply Finset.sum_eq_single B.first
    · exact fun l _ hl => by simp [hw l hl]
    · simp
  have hu : u B.first*u B.first = 1 := by
    rw [← hsingle u u hu0]
    exact (eigenVec_orthogonal S 0 le_rfl i i).trans (ite_eq_left rfl)
  have hv : v B.first*v B.first = 1 := by
    rw [← hsingle v v hv0]
    exact (eigenVec_orthogonal S 0 le_rfl j j).trans (ite_eq_left rfl)
  have hu' : u B.first ≠ 0 := by intro h; simp [h] at hu
  have hv' : v B.first ≠ 0 := by intro h; simp [h] at hv
  by_contra hn
  have h := eigenVec_orthogonal S 0 le_rfl i j
  change u ⬝ᵥ v = _ at h
  rw [hsingle u v hu0,ite_eq_right hn] at h
  exact (mul_ne_zero hu' hv') h

def secondIndex (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0 ≤ x) : ι :=
  Classical.choose (Finset.exists_min_image (Finset.univ.erase (firstIndex S x hx))
    (loadedPort S x hx).mass (by
      by_cases h : B.first = firstIndex S x hx
      · exact ⟨B.second,Finset.mem_erase.mpr ⟨fun he => B.different (h.trans he.symm),Finset.mem_univ _⟩⟩
      · exact ⟨B.first,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩))

theorem secondIndex_spec (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0 ≤ x) :
    secondIndex S B x hx ≠ firstIndex S x hx ∧
    ∀ i ≠ firstIndex S x hx, (loadedPort S x hx).mass (secondIndex S B x hx) ≤
       (loadedPort S x hx).mass i := by
  classical
  unfold secondIndex
  generalize_proofs hN
  have h := Classical.choose_spec hN
  exact ⟨(Finset.mem_erase.mp h.1).1,
    fun i hi => h.2 i (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)⟩

private theorem first_lt_second (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0 ≤ x)
    (hv : ∀ i, 0 < S.w i) (hDist : Function.Injective (baseGap S)) :
    lowest S x < (loadedPort S x hx).mass (secondIndex S B x hx) := by
  have h := (secondIndex_spec S B x hx).1
  apply (by rw [lowest_eq S x hx]; exact firstIndex_min S x hx _ :
    lowest S x ≤ (loadedPort S x hx).mass (secondIndex S B x hx)).lt_of_ne
  intro he
  rcases hx.eq_or_lt with hx|hx
  · subst x
    exact h (zero_lowest_mode_unique S B hDist he.symm)
  · rw [lowest_eq S x hx.le] at he
    exact h ((loaded_simple S x hx hv hDist he).symm)

theorem physical_first_window_nonempty (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < S.w i) (hDist : Function.Injective (baseGap S)) :
    4*lowest S x < min (4*lowest S (x+min a b))
      ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2) := by
  let l : ℝ := lowest S x
  let r : ℝ := lowest S (x+min a b)
  let v : ℝ := (loadedPort S x hx).mass (secondIndex S B x hx)
  change 4*l < min (4*r) ((Real.sqrt l+Real.sqrt v)^2)
  have hL := lowest_strictMonoOn S B hv hDist
  have h₁ : l < r := hL (show x ∈ Ici (0:ℝ) from hx)
    (show x+min a b ∈ Ici (0:ℝ) from add_nonneg hx (lt_min ha hb).le)
    (show x < x+min a b by linarith [lt_min ha hb])
  have hl : 0 ≤ l := by
    change 0 ≤ lowest S x
    rw [lowest_eq S x hx]
    exact ((loadedPort S x hx).positive _).le
  have h₂ : Real.sqrt l < Real.sqrt v :=
    Real.sqrt_lt_sqrt hl (first_lt_second S B x hx hv hDist)
  have hSq : (Real.sqrt l+Real.sqrt l)^2 = 4*l := by
    nlinarith [Real.sq_sqrt hl]
  apply lt_min (mul_lt_mul_of_pos_left h₁ (by norm_num : 0 < (4:ℝ)))
  rw [← hSq]
  exact pow_lt_pow_left₀ (show Real.sqrt l+Real.sqrt l < Real.sqrt l+Real.sqrt v by linarith)
    (add_nonneg (Real.sqrt_nonneg l) (Real.sqrt_nonneg l)) (by norm_num : (2:ℕ) ≠ 0)

#print axioms secondIndex_spec
#print axioms physical_first_window_nonempty

/-- Whole literal first-window released measure from the actual loaded
matrix, for positive weights on distinct visible bare levels. There
is no independent first-window cut or load-ratio regularity premise. -/
theorem actual_first_window_released (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i) (hDist : Function.Injective (baseGap S)) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia P M
    let lo := 4*lowest S x
    let hi := min (4*lowest S (x+min a b))
      ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2)
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (FirstBandProfile.density R lo) (spectralDensity P)
    ∃ N : Measure ℝ,
      (∀ᵐ y ∂N, 4*δ ≤ y) ∧
      (∀ z ∈ retardedDomain, Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N ∧
        (clampedComplex P M z)⁻¹ = ((F:ℂ)*z)⁻¹+∫ y, ((y:ℂ)+z)⁻¹ ∂N) ∧
      (∀ s ∈ Ioo lo hi, N {s} = 0) ∧
      N.restrict (Ioo lo hi) =
        (volume.restrict (Ioo lo hi)).withDensity (fun s => ENNReal.ofReal (bandDensity p M lo hi s)) := by
  intro P F lo hi R p
  let lam := lowest S
  let q := chartWeight S B
  let τ := inverseGap lam x a b
  let j₂ := secondIndex S B x hx
  let μ₂ := fun _ : ℝ => Real.sqrt ((loadedPort S x hx).mass j₂)
  let d := min a b
  have hd' : 0 < d := lt_min ha hb
  have h₀ : 0 < lam x := by
    change 0 < lowest S x
    rw [lowest_eq S x hx]
    exact (loadedPort S x hx).positive _
  have hBand : lo < hi := physical_first_window_nonempty S B x a b hx ha hb hv hDist
  obtain ⟨hRm,_,⟨C,hLip⟩,η,hη,hLower⟩ := lowest_ratio_regular S B x d hx hd' hv hDist
  have hsmall : (hi-lo)/4 ≤ lowest S (x+d)-lowest S x := by
    have hB : hi ≤ 4*lowest S (x+d) := min_le_left _ _
    unfold lo
    linarith
  have hMatch (h : ℝ) (hh : h ∈ Ioo (0:ℝ) ((hi-lo)/4)) :
      Threshold.loadRatio τ q x h = R h :=
    actual_loadRatio_eq S B x a b hx ha hb hv hDist h ⟨hh.1,hh.2.trans_le hsmall⟩
  have hPos (h : ℝ) (hh : h ∈ Ioo (0:ℝ) ((hi-lo)/4)) : η ≤ R h :=
    hLower h ⟨hh.1.le,hh.2.le.trans hsmall⟩
  have hLip' : LipschitzOnWith C R (Icc (0:ℝ) ((hi-lo)/4)) :=
    hLip.mono (Icc_subset_Icc_right hsmall)
  have hCut : MeasuredElevenCut P lam q τ M x lo hi :=
    clamped_eleven_from_actual_matrix S B M x a b δ hx ha hb hd hg hv hDist j₂
      (secondIndex_spec S B x hx).2
  exact physical_first_eleven_released S lam q τ R μ₂ M x a b δ η hM hx ha hb hd hg
    hRm hη h₀ hBand hCut hMatch ⟨C,hLip'⟩ hPos

#print axioms actual_first_window_released

#print axioms clamped_eleven_from_actual_matrix
#print axioms actual_loadRatio_eq

end
end SAQG.Release.MeasuredFirstBranch
