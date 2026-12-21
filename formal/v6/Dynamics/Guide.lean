import Dynamics.Analytic
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Order.MonotoneContinuity

noncomputable section
open Filter
open scoped Topology
namespace SAQG.Full.Dynamics

/-! Shape of the inverse guide function in §6, using the port weights derived in
Dynamics.Spectral. No arbitrary probability calibration or fitted response enters. -/

def guideF (P : Support ℝ) (L : ℝ) : ℝ := (guideMom P L 1)⁻¹

theorem guideF_matches (P : Support ℝ) (L : ℝ) (hL : 0 ≤ L) :
    guideF P L = (portResponse P L)⁻¹ := by
  unfold guideF
  rw [guide_response P L hL]

private theorem deriv_moment_list (P : Support ℝ) (L : ℝ) (hL : 0 ≤ L)
    (xs : List (Level ℝ)) (n : ℕ) :
    HasDerivAt (fun x => total xs (fun j => portWeight P j * ((x+j.mass^2)⁻¹)^n))
      (-(n:ℝ)*total xs (fun j => portWeight P j*((L+j.mass^2)⁻¹)^(n+1))) L := by
  induction xs with
  | nil => simpa [total] using hasDerivAt_const L (0:ℝ)
  | cons j js ih =>
    let m := j.mass^2
    have hm : 0 < m := sq_pos_of_pos j.mass_pos
    have hne : L+m ≠ 0 := by positivity
    have hg : HasDerivAt (fun x : ℝ => x+m) 1 L := by
      simpa using (hasDerivAt_id L).add_const m
    have hx' := ((hg.inv hne).pow n).const_mul (portWeight P j)
    have hx : HasDerivAt (fun x => portWeight P j*((x+m)⁻¹)^n)
      (-(n:ℝ)*(portWeight P j*((L+m)⁻¹)^(n+1))) L := by
      convert hx' using 1
      have hZ : (L+m)^2 ≠ 0 := pow_ne_zero _ hne
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_sub_one,pow_succ,Pi.inv_apply]
        field_simp
    have ha := hx.add ih
    convert ha using 1
    · rfl
    · simp only [total,m]
      ring

theorem derivative_guide_moment (P : Support ℝ) (L : ℝ) (hL : 0 ≤ L) (n : ℕ) :
    HasDerivAt (fun x => guideMom P x n) (-(n:ℝ)*guideMom P L (n+1)) L :=
  deriv_moment_list P L hL P.levels n

private theorem guideMom_one_pos (P : Support ℝ) (L delta : ℝ) (hL : 0 ≤ L)
    (hd : 0 < delta) (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    0 < guideMom P L 1 := by
  rw [← guide_response P L hL]
  have H := (compressedPort_bound P 0 L delta (by norm_num) hL hd hg).1
  simpa [compressedPort] using H

/-- The inverse of the measured normalized guide has the exact derivative S₂/S₁². -/
theorem derivative_guide_f (P : Support ℝ) (L delta : ℝ) (hL : 0 ≤ L) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    HasDerivAt (guideF P) (guideMom P L 2/(guideMom P L 1)^2) L := by
  have hp := guideMom_one_pos P L delta hL hd hg
  have H := (derivative_guide_moment P L hL 1).inv hp.ne'
  convert H using 1
  · funext x; rfl
  · norm_num

/-- Differentiates the actual first-derivative formula. The expression is
defined for all regular L, including its smooth algebraic extension near 0. -/
theorem derivative_guide_f_slope (P : Support ℝ) (L delta : ℝ) (hL : 0 ≤ L) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    HasDerivAt (fun x => guideMom P x 2/(guideMom P x 1)^2)
      (2*((guideMom P L 2)^2-guideMom P L 1*guideMom P L 3)/(guideMom P L 1)^3) L := by
  have hp := guideMom_one_pos P L delta hL hd hg
  have h1 := (derivative_guide_moment P L hL 1).pow 2
  have h2 := derivative_guide_moment P L hL 2
  convert h2.div h1 (pow_ne_zero _ hp.ne') using 1
  norm_num [Pi.pow_apply]
  field_simp
  ring


private def doubleTotal (xs : List (Level ℝ)) (f : Level ℝ → Level ℝ → ℝ) : ℝ :=
  total xs (fun i => total xs (f i))

private theorem doubleTotal_add (xs : List (Level ℝ)) (f g : Level ℝ → Level ℝ → ℝ) :
    doubleTotal xs (fun i j => f i j+g i j) = doubleTotal xs f+doubleTotal xs g := by
  unfold doubleTotal
  rw [← total_add]
  exact total_congr _ _ _ fun i _ => total_add _ _ _

private theorem doubleTotal_mul (xs : List (Level ℝ)) (f : Level ℝ → Level ℝ → ℝ) (c : ℝ) :
    doubleTotal xs (fun i j => f i j*c) = doubleTotal xs f*c := by
  unfold doubleTotal
  rw [← total_mul]
  exact total_congr _ _ _ (fun i _ => total_mul _ _ _)

private theorem doubleTotal_swap (xs : List (Level ℝ)) (f : Level ℝ → Level ℝ → ℝ) :
    doubleTotal xs (fun i j => f j i)=doubleTotal xs f :=
  total_swap _ _ _

private theorem two_moment_defect (xs : List (Level ℝ)) (w r : Level ℝ → ℝ) :
    2*((total xs w)*(total xs (fun j => w j*(r j)^2))-(total xs (fun j => w j*r j))^2) =
      doubleTotal xs (fun i j => w i*w j*(r i-r j)^2) := by
  let A := fun (i j : Level ℝ) => w i*(w j*(r j)^2)
  let B := fun (i j : Level ℝ) => (w i*r i)*(w j*r j)
  have he : ∀ i j, w i*w j*(r i-r j)^2 = (A i j + A j i) + B i j*(-2) := by
    intro i j
    unfold A B
    ring
  simp_rw [he,doubleTotal_add,doubleTotal_mul,doubleTotal_swap xs A]
  unfold doubleTotal A B
  simp_rw [total_prod]
  ring

private theorem moment_cs (xs : List (Level ℝ)) (w r : Level ℝ → ℝ)
    (hw : ∀ i ∈ xs, 0 ≤ w i) :
    (total xs (fun j => w j*r j))^2 ≤ (total xs w)*(total xs (fun j => w j*(r j)^2)) := by
  have H : 0 ≤ doubleTotal xs (fun i j => w i*w j*(r i-r j)^2) := by
    unfold doubleTotal
    apply total_nonneg xs
    intro i hi
    apply total_nonneg xs
    intro j hj
    exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  rw [← two_moment_defect] at H
  linarith

private theorem moment_one_two (P : Support ℝ) (L : ℝ) :
    (guideMom P L 1)^2 ≤ guideMom P L 2 := by
  have := moment_cs P.levels (portWeight P) (fun j => (L+j.mass^2)⁻¹)
    (fun j _ => portWeight_nonneg P j)
  rw [portWeight_normalized, one_mul] at this
  simpa [guideMom] using this

private theorem moment_two_three (P : Support ℝ) (L : ℝ) (hL : 0 ≤ L) :
    (guideMom P L 2)^2 ≤ guideMom P L 1 * guideMom P L 3 := by
  let r := fun (j : Level ℝ) => (L+j.mass^2)⁻¹
  let w := fun (j : Level ℝ) => portWeight P j*r j
  have hh : ∀ j ∈ P.levels, 0 ≤ w j := by
    intro j _
    have hq := portWeight_nonneg P j
    have hm : 0 < j.mass^2 := sq_pos_of_pos j.mass_pos
    unfold w r
    positivity
  have H := moment_cs P.levels w r hh
  change _ ≤ _ at H
  have H1 : total P.levels w = guideMom P L 1 := by simp [w,r,guideMom]
  have H2 : total P.levels (fun j => w j*r j) = guideMom P L 2 := by
    apply total_congr; intro j _; unfold w r; ring
  have H3 : total P.levels (fun j => w j*(r j)^2) = guideMom P L 3 := by
    apply total_congr; intro j _; unfold w r; ring
  rwa [H1,H2,H3] at H

/-- The actual reciprocal guide has slope ≥1 and nonpositive second
derivative on the whole regular branch, not only at a calibration point. -/
theorem guide_derivative_signs (P : Support ℝ) (L delta : ℝ) (hL : 0 ≤ L) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    1 ≤ guideMom P L 2/(guideMom P L 1)^2 ∧
    2*((guideMom P L 2)^2-guideMom P L 1*guideMom P L 3)/(guideMom P L 1)^3 ≤ 0 := by
  have hp := guideMom_one_pos P L delta hL hd hg
  constructor
  · have H := moment_one_two P L
    exact (le_div_iff₀ (by positivity)).2 (by simpa)
  · have H := moment_two_three P L hL
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)


private theorem scale_level_limit (m : ℝ) :
    Tendsto (fun L : ℝ => L*(L+m)⁻¹) atTop (𝓝 1) := by
  have H : Tendsto (fun L : ℝ => 1+m*L⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜:=ℝ)))
  have Hi := H.inv₀ one_ne_zero
  rw [inv_one] at Hi
  apply Hi.congr'
  filter_upwards [eventually_gt_atTop (max (0:ℝ) (-m))] with L h
  have hL : 0 < L := lt_of_le_of_lt (le_max_left _ _) h
  have hd : 0 < L+m := by linarith [lt_of_le_of_lt (le_max_right (0:ℝ) (-m)) h]
  have hd2 : 1+m*L⁻¹ ≠ 0 := by
    intro hz
    have hzz := congrArg (· * L) hz
    rw [zero_mul,add_mul,one_mul,mul_assoc,inv_mul_cancel₀ hL.ne',mul_one] at hzz
    linarith
  field_simp [hd.ne',hL.ne',hd2]

private theorem scaled_moment_limit_list (P : Support ℝ) (n : ℕ) (xs : List (Level ℝ)) :
    Tendsto (fun L : ℝ => total xs (fun j => portWeight P j*(L*(L+j.mass^2)⁻¹)^n))
      atTop (𝓝 (total xs (portWeight P))) := by
  induction xs with
  | nil => exact tendsto_const_nhds
  | cons j js ih =>
    have H := (scale_level_limit (j.mass^2)).pow n
    have K := (tendsto_const_nhds (x:=portWeight P j)).mul H
    have H1 : Tendsto (fun L : ℝ => portWeight P j * (L*(L+j.mass^2)⁻¹)^n)
        atTop (𝓝 (portWeight P j)) := by
      simpa only [one_pow,mul_one] using K
    simpa only [total] using H1.add ih

theorem scaled_moment_limit (P : Support ℝ) (n : ℕ) :
    Tendsto (fun L : ℝ => L^n*guideMom P L n) atTop (𝓝 1) := by
  have H := scaled_moment_limit_list P n P.levels
  rw [portWeight_normalized] at H
  apply H.congr'
  filter_upwards with L
  unfold guideMom
  rw [mul_comm (L^n),← total_mul]
  apply total_congr
  intro j _
  rw [mul_pow]
  ring

/-- The limiting slope at infinity has the manuscript's absolute unit residue.
Normalized weights are proved, not fitted to a high-frequency point. -/
theorem guide_slope_limit (P : Support ℝ) :
    Tendsto (fun L : ℝ => guideMom P L 2/(guideMom P L 1)^2) atTop (𝓝 1) := by
  have H2 := scaled_moment_limit P 2
  have H1 := (scaled_moment_limit P 1).pow 2
  have H := H2.div H1 (by norm_num)
  simp only [one_pow,div_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  have hlone : L ≠ 0 := hL.ne'
  change L^2*guideMom P L 2/(L^1*guideMom P L 1)^2 = _
  rw [mul_pow, pow_one,mul_div_mul_left]
  exact pow_ne_zero _ hlone


/-- The lower compliance gap is the inverse squared static first-order moment. -/
theorem guideF_at_zero (P : Support ℝ) :
    guideF P 0 = ((total P.levels (fun j => j.weight/j.mass))^2)⁻¹ := by
  rw [guideF_matches _ _ (by norm_num)]
  unfold portResponse alpha
  simp only [zero_mul,add_zero]
  congr 2
  apply total_congr
  intro j _
  unfold alphaPart
  simp only [zero_add]
  field_simp [j.mass_pos.ne']

open Set MeasureTheory
private def Slope (P : Support ℝ) (L : ℝ) : ℝ := guideMom P L 2/(guideMom P L 1)^2
private theorem slope_pos (P : Support ℝ) (L delta : ℝ) (hL : 0 ≤ L) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) : 0 < Slope P L :=
  (show (0:ℝ)<1 by norm_num).trans_le (guide_derivative_signs P L delta hL hd hg).1

private theorem f_cont (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) : ContinuousOn (guideF P) (Ici 0) :=
  fun L hL => (derivative_guide_f P L delta hL hd hg).continuousAt.continuousWithinAt

private theorem f_strictMono (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) : StrictMonoOn (guideF P) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) (f_cont P delta hd hg) (fun L hL => by
    have hL' : 0 ≤ L := interior_subset hL
    rw [(derivative_guide_f P L delta hL' hd hg).deriv]
    exact slope_pos P L delta hL' hd hg)

private theorem slope_anti (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) : AntitoneOn (Slope P) (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun L hL => (derivative_guide_f_slope P L delta hL hd hg).continuousAt.continuousWithinAt
  · exact fun L hL => (derivative_guide_f_slope P L delta (interior_subset hL) hd hg).differentiableAt.differentiableWithinAt
  · intro L hL
    have hL' : 0 ≤ L := interior_subset hL
    unfold Slope
    rw [(derivative_guide_f_slope P L delta hL' hd hg).deriv]
    exact (guide_derivative_signs P L delta hL' hd hg).2

private theorem f_atTop (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) : Tendsto (guideF P) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
  have H := compressedPort_bound P 0 L delta (by norm_num) hL hd hg
  have H2 : portResponse P L ≤ (L+delta)⁻¹ := by simpa [compressedPort] using H.2
  have H1 : 0 < portResponse P L := by simpa [compressedPort] using H.1
  have h := inv_anti₀ H1 H2
  rw [inv_inv] at h
  rw [guideF_matches _ _ hL]
  change L ≤ _
  linarith

private theorem f_image (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    guideF P '' Ici 0 = Ici (guideF P 0) :=
  (f_cont P delta hd hg).image_Ici_of_monotoneOn (f_strictMono P delta hd hg).monotoneOn
    (f_atTop P delta hd hg)

def GuideOrderIso (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) : Ici (0:ℝ) ≃o Ici (guideF P 0) := by
  let F : Ici (0:ℝ) → Ici (guideF P 0) := fun x => ⟨guideF P x, by
    apply (f_strictMono P delta hd hg).monotoneOn (by simp) x.2 x.2⟩
  have hmo : StrictMono F := fun a b hab => (f_strictMono P delta hd hg) a.2 b.2 hab
  refine OrderIso.ofSurjective (OrderEmbedding.ofStrictMono F hmo) ?_
  intro y
  have hh : y.val ∈ guideF P '' Ici 0 := (f_image P delta hd hg).symm ▸ y.2
  obtain ⟨s,hs,he⟩ := hh
  exact ⟨⟨s,hs⟩, Subtype.ext he⟩

/-- Exact inverse, with uniqueness, on the support edge y₀ through infinity. -/
theorem guide_inverse_exists (P : Support ℝ) (delta y : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) (hy : guideF P 0 ≤ y) :
    ∃! L, 0 ≤ L ∧ guideF P L = y := by
  let h := GuideOrderIso P delta hd hg
  let x : Ici (0:ℝ) := h.symm ⟨y,hy⟩
  have hx : guideF P x.1 = y := congrArg Subtype.val (h.apply_symm_apply ⟨y,hy⟩)
  refine ⟨x.1, ⟨x.2,hx⟩, ?_⟩
  intro s hs
  exact (f_strictMono P delta hd hg).injOn hs.1 x.2 (hs.2.trans hx.symm)

private def backGuide (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) (y : ℝ) : Ici (0:ℝ) :=
  (GuideOrderIso P delta hd hg).symm ⟨max y (guideF P 0), (show guideF P 0 ≤ max y (guideF P 0) from le_max_right _ _)⟩

private theorem back_atTop (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    Tendsto (fun y => (backGuide P delta hd hg y).val) atTop atTop := by
  let E := GuideOrderIso P delta hd hg
  refine tendsto_atTop.2 (fun r => ?_)
  let x : Ici (0:ℝ) := ⟨max 0 r, (show (0:ℝ) ≤ max 0 r from le_max_left _ _)⟩
  filter_upwards [eventually_ge_atTop (E x).val] with y hy
  have hxy : E x ≤ (⟨max y (guideF P 0), (show guideF P 0 ≤ max y (guideF P 0) from le_max_right _ _)⟩ : Ici (guideF P 0)) :=
    hy.trans (le_max_left _ _)
  have hh := E.symm.monotone hxy
  rw [E.symm_apply_apply] at hh
  exact (le_max_right 0 r).trans (show x.val ≤ (backGuide P delta hd hg y).val from hh)

private def positiveReadout (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) (y : ℝ) : ℝ :=
  (Slope P (backGuide P delta hd hg y).val)⁻¹

private theorem readout_pos (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) (y : ℝ) :
    0 < positiveReadout P delta hd hg y :=
  inv_pos.2 <| slope_pos P _ delta (backGuide P delta hd hg y).2 hd hg

private theorem readout_mono (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) : Monotone (positiveReadout P delta hd hg) := by
  intro x y hxy
  let E := GuideOrderIso P delta hd hg
  have hm : backGuide P delta hd hg x ≤ backGuide P delta hd hg y := by
    unfold backGuide
    apply E.symm.monotone
    change max x (guideF P 0) ≤ max y (guideF P 0)
    exact max_le_max hxy le_rfl
  have h := slope_anti P delta hd hg (backGuide P delta hd hg x).2
    (backGuide P delta hd hg y).2 hm
  exact inv_anti₀ (slope_pos P _ delta (backGuide P delta hd hg y).2 hd hg) h

private theorem readout_cont (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) : Continuous (positiveReadout P delta hd hg) := by
  have h_slope : Continuous (fun L : Ici (0:ℝ) => Slope P L) := by
    change Continuous (Set.domRestrict (Ici (0:ℝ)) (Slope P))
    apply continuousOn_iff_continuous_domRestrict.1
    exact fun L hL => (derivative_guide_f_slope P L delta hL hd hg).continuousAt.continuousWithinAt
  have hclip : Continuous (fun y : ℝ => (⟨max y (guideF P 0), (show guideF P 0 ≤ max y (guideF P 0) from le_max_right _ _)⟩ : Ici (guideF P 0))) := by
    exact (continuous_id.max continuous_const).subtype_mk _
  have hBack : Continuous (backGuide P delta hd hg) :=
    (GuideOrderIso P delta hd hg).symm.continuous.comp hclip
  have hc := h_slope.comp hBack
  refine hc.inv₀ (fun y => ?_)
  exact (slope_pos P _ delta (backGuide P delta hd hg y).2 hd hg).ne'

/-- The physical choice dν = dr is the Stieltjes measure of this actual
right-continuous readout. Values below the threshold are set to zero, not
continued with the constant value of the readout at the endpoint. -/
def guideCDF (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) : StieltjesFunction ℝ where
  toFun y := if guideF P 0 ≤ y then positiveReadout P delta hd hg y else 0
  mono' := by
    intro u v huv
    by_cases hu : guideF P 0 ≤ u
    · simp only [ite_eq_left hu,ite_eq_left (hu.trans huv)]
      exact readout_mono P delta hd hg huv
    · by_cases hv : guideF P 0 ≤ v
      · simp only [ite_eq_right hu,ite_eq_left hv]
        exact (readout_pos P delta hd hg v).le
      · simp [hu,hv]
  right_continuous' := by
    intro y
    by_cases hy : guideF P 0 ≤ y
    · apply (readout_cont P delta hd hg).continuousAt.continuousWithinAt.congr
      · intro z hz
        exact ite_eq_left (hy.trans hz)
      · exact ite_eq_left hy
    · have hy' : y < guideF P 0 := lt_of_not_ge hy
      apply ContinuousAt.continuousWithinAt
      apply continuousAt_const.congr
      filter_upwards [Iio_mem_nhds hy'] with z hz
      exact (ite_eq_right (not_le_of_gt hz)).symm

private theorem guideCDF_bot (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    Tendsto (guideCDF P delta hd hg) atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot (guideF P 0)] with y hy
  show (0:ℝ) = ite (guideF P 0 ≤ y) _ _
  rw [ite_eq_right (not_le_of_gt hy)]

private theorem guideCDF_top (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    Tendsto (guideCDF P delta hd hg) atTop (𝓝 1) := by
  have hs : Tendsto (Slope P) atTop (𝓝 1) := guide_slope_limit P
  have hh := (hs.comp (back_atTop P delta hd hg)).inv₀ one_ne_zero
  rw [inv_one] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (guideF P 0)] with y hy
  show positiveReadout P delta hd hg y = ite (guideF P 0 ≤ y) _ _
  rw [ite_eq_left hy]

theorem guide_measure_unit (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    (guideCDF P delta hd hg).measure univ = 1 := by
  rw [StieltjesFunction.measure_univ _ (guideCDF_bot P delta hd hg) (guideCDF_top P delta hd hg)]
  norm_num

theorem guide_measure_below (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) (y : ℝ) (hy : y < guideF P 0) :
    (guideCDF P delta hd hg).measure (Iic y) = 0 := by
  rw [StieltjesFunction.measure_Iic _ (guideCDF_bot P delta hd hg)]
  change ENNReal.ofReal ((if guideF P 0 ≤ y then _ else 0)-0) = 0
  rw [ite_eq_right (not_le_of_gt hy),sub_zero,ENNReal.ofReal_zero]


theorem guideCDF_eval (P : Support ℝ) (delta L : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) (hL : 0 ≤ L) :
    guideCDF P delta hd hg (guideF P L) = (Slope P L)⁻¹ := by
  let E := GuideOrderIso P delta hd hg
  have hY : guideF P 0 ≤ guideF P L :=
    (f_strictMono P delta hd hg).monotoneOn (by simp) hL hL
  let q : Ici (0:ℝ) := ⟨L,hL⟩
  change (if guideF P 0 ≤ guideF P L then _ else 0) = _
  rw [ite_eq_left hY]
  unfold positiveReadout backGuide
  have H : (⟨max (guideF P L) (guideF P 0), (show guideF P 0 ≤ max (guideF P L) (guideF P 0) from le_max_right _ _)⟩ : Ici (guideF P 0)) = E q := by
    apply Subtype.ext
    change max (guideF P L) (guideF P 0) = guideF P L
    exact max_eq_left hY
  change (Slope P ↑(E.symm _))⁻¹ = _
  rw [H,E.symm_apply_apply]

/-- The bottom atom is positive and exactly the reciprocal initial slope.
Continuity of the right branch does not erase its jump from zero below y₀. -/
theorem guide_measure_edge_atom (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    (guideCDF P delta hd hg).measure {guideF P 0} = ENNReal.ofReal ((Slope P 0)⁻¹) := by
  let c := guideCDF P delta hd hg
  let y := guideF P 0
  rw [StieltjesFunction.measure_singleton]
  have hy : Tendsto c (𝓝[<] y) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    show (0:ℝ) = ite (y ≤ z) _ _
    rw [ite_eq_right (not_le_of_gt (show z < y from hz))]
  have hl := leftLim_eq_of_tendsto hy
  change ENNReal.ofReal (c y-Function.leftLim c y) = _
  rw [hl,sub_zero]
  exact congrArg ENNReal.ofReal (guideCDF_eval P delta 0 hd hg (by norm_num))

private theorem f_image_open (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    guideF P '' Ioi 0 = Ioi (guideF P 0) := by
  have h := f_strictMono P delta hd hg
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact h (by simp) (show x ∈ Ici (0:ℝ) from le_of_lt (show 0 < x from hx)) hx
  · intro hy
    obtain ⟨x,⟨hx,he⟩,_⟩ := guide_inverse_exists P delta y hd hg (le_of_lt hy)
    have hp : 0 < x := by
      by_contra hh
      have hz : x = 0 := le_antisymm (le_of_not_gt hh) hx
      rw [hz] at he
      exact (ne_of_gt hy) he.symm
    exact ⟨x,hp,he⟩

/-- The nonlinear change of variables in post:stieltjes uses the same
positive readout later used to build ν. It does not presuppose the second
step of integration by parts against that measure. -/
theorem guide_change_of_variables (P : Support ℝ) (delta c : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    (∫ L in Ioi (0:ℝ), ((guideF P L+c)^2)⁻¹) =
      ∫ y in Ioi (guideF P 0), guideCDF P delta hd hg y*((y+c)^2)⁻¹ := by
  let g := fun y => guideCDF P delta hd hg y*((y+c)^2)⁻¹
  change _ = ∫ y in Ioi (guideF P 0), g y
  rw [← f_image_open P delta hd hg]
  rw [integral_image_eq_integral_abs_deriv_smul (s:=Ioi (0:ℝ)) (f':=Slope P) measurableSet_Ioi
    (fun L hL => (derivative_guide_f P L delta (le_of_lt hL) hd hg).hasDerivWithinAt)
    ((f_strictMono P delta hd hg).injOn.mono Ioi_subset_Ici_self) g]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro L hL
  change _ = |Slope P L| * g (guideF P L)
  have hnon := (slope_pos P L delta (le_of_lt hL) hd hg)
  rw [abs_of_pos hnon]
  unfold g
  rw [guideCDF_eval P delta L hd hg (le_of_lt hL)]
  rw [← mul_assoc, mul_inv_cancel₀ hnon.ne', one_mul]

/-- ν is exactly zero on the open half-line below its first atom. -/
theorem guide_measure_open_below (P : Support ℝ) (delta : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    (guideCDF P delta hd hg).measure (Iio (guideF P 0)) = 0 := by
  let c := guideCDF P delta hd hg
  let y := guideF P 0
  have hy : Tendsto c (𝓝[<] y) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    show (0:ℝ) = ite (y ≤ z) _ _
    rw [ite_eq_right (not_le_of_gt (show z < y from hz))]
  rw [StieltjesFunction.measure_Iio _ (guideCDF_bot P delta hd hg), leftLim_eq_of_tendsto hy]
  norm_num

private theorem tail_integral (c y : ℝ) (hy : 0 < y+c) :
    (∫⁻ t in Ici y, ENNReal.ofReal (((t+c)^2)⁻¹)) = ENNReal.ofReal ((y+c)⁻¹) := by
  let f := fun t : ℝ => ((t)^2)⁻¹
  have eqF (t : ℝ) (ht : t ∈ Ioi (y+c)) : f t = t ^ (-2:ℝ) := by
    unfold f
    rw [Real.rpow_neg (by linarith [show y+c<t from ht]),Real.rpow_two]
  have hF := (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hy).congr_fun (fun t ht => (eqF t ht).symm) measurableSet_Ioi
  have hm : (fun t : ℝ => t+c) '' Ioi y = Ioi (y+c) := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      change y+c < u+c
      linarith [show y < u from hu]
    · intro ht; refine ⟨t-c,?_ , by ring⟩
      change y < t-c
      linarith [show y+c < t from ht]
  have hD : ∀ t ∈ Ioi y, HasDerivWithinAt (fun t : ℝ => t+c) (1:ℝ) (Ioi y) t :=
    fun t _ => by simpa using ((hasDerivAt_id t).add_const c).hasDerivWithinAt
  have hInj : InjOn (fun t : ℝ => t+c) (Ioi y) := (add_left_injective c).injOn
  have hint := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hD hInj f).1 (hm.symm ▸ hF)
  simp only [abs_one,one_smul] at hint
  have Htail := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hD hInj f
  rw [hm] at Htail
  simp only [abs_one,one_smul] at Htail
  have Hpow := integral_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hy
  have Hei : (∫ t in Ioi (y+c), f t) = (y+c)⁻¹ := by
    rw [← show (∫ t in Ioi (y+c), f t) = ∫ t in Ioi (y+c), t^(-2:ℝ) from
      setIntegral_congr_fun measurableSet_Ioi eqF] at Hpow
    rw [Hpow]
    norm_num [Real.rpow_neg hy.le,Real.rpow_one]
  have hset : (Ici y : Set ℝ) =ᵐ[(volume : Measure ℝ)] Ioi y := by
    rw [← Ioi_union_left]
    exact union_ae_eq_left_of_ae_eq_empty (by simp)
  rw [Measure.restrict_congr_set hset]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (fun t => by dsimp [f]; positivity))]
  rw [← Htail,Hei]

/-- Integration by parts in post:stieltjes, proved by nonnegative Tonelli:
write (y+c)⁻¹ as the tail integral of (t+c)⁻², swap t and ν, and obtain
the right-continuous CDF from ν(Iic t). This explicitly retains the edge atom. -/
theorem guide_stieltjes_transform (P : Support ℝ) (delta c : ℝ) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) (hc : 0 < guideF P 0+c) :
    (∫ L in Ioi (0:ℝ), ((guideF P L+c)^2)⁻¹) =
      ∫ y, (y+c)⁻¹ ∂(guideCDF P delta hd hg).measure := by
  let C := guideCDF P delta hd hg
  let e := guideF P 0
  let A := fun t : ℝ => ENNReal.ofReal (((t+c)^2)⁻¹)
  let μ := C.measure
  let _ : IsFiniteMeasure μ := ⟨by simp [μ,C,guide_measure_unit P delta hd hg]⟩
  have hSupport : ∀ᵐ y ∂μ, e ≤ y := by
    rw [ae_iff]
    simp only [not_le]
    change μ (Iio e) = 0
    exact guide_measure_open_below P delta hd hg
  have hMeasA : Measurable A := by unfold A; fun_prop
  let K : ℝ → ℝ → ENNReal := fun t y => (Iic t).indicator (fun _ => A t) y
  have hMeasK : Measurable (Function.uncurry K) := by
    change Measurable (fun q : ℝ×ℝ => (Iic q.1).indicator (fun _ => A q.1) q.2)
    have H : IsClosed {q : ℝ×ℝ | q.2 ≤ q.1} := isClosed_le continuous_snd continuous_fst
    exact (hMeasA.comp measurable_fst).indicator H.measurableSet
  rw [guide_change_of_variables P delta c hd hg]
  have h1 : (∫⁻ t, ∫⁻ y, K t y ∂μ) =
      ∫⁻ t, ENNReal.ofReal (C t*((t+c)^2)⁻¹) := by
    apply lintegral_congr
    intro t
    unfold K μ
    rw [lintegral_indicator_const measurableSet_Iic, C.measure_Iic (guideCDF_bot P delta hd hg)]
    rw [sub_zero, mul_comm]
    unfold A
    have hh : 0 ≤ C t := by
      change 0 ≤ if e ≤ t then _ else 0
      split
      · exact (readout_pos P delta hd hg _).le
      · exact le_rfl
    rw [ENNReal.ofReal_mul hh]
  have h2 : (∫⁻ y, (∫⁻ t, K t y) ∂μ) = ∫⁻ y, ENNReal.ofReal ((y+c)⁻¹) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hSupport] with y hy
    have hry : (∫⁻ t, K t y) = ∫⁻ t in Ici y, A t := by
      rw [← lintegral_indicator measurableSet_Ici]
      exact lintegral_congr (fun t => rfl)
    rw [hry, tail_integral c y (by linarith)]
  have ht := lintegral_lintegral_swap (μ:=(volume : Measure ℝ)) (ν:=μ) (f:=K) hMeasK.aemeasurable
  rw [h1,h2] at ht
  have hmNonneg : ∀ᵐ y ∂μ, 0 ≤ (y+c)⁻¹ := hSupport.mono (fun y hy => by
    apply inv_nonneg.2
    linarith)
  have hmMeas : Measurable (fun y : ℝ => (y+c)⁻¹) := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae hmNonneg hmMeas.aestronglyMeasurable, ← ht]
  have hNonneg : ∀ᵐ y : ℝ, 0 ≤ C y*((y+c)^2)⁻¹ := by
    filter_upwards with y
    apply mul_nonneg _ (by positivity)
    change 0 ≤ if e ≤ y then _ else _
    split
    · exact (readout_pos P delta hd hg _).le
    · exact le_rfl
  have hMeas : Measurable (fun y : ℝ => C y*((y+c)^2)⁻¹) :=
    C.mono.measurable.mul (by fun_prop)
  have hRestr : ∀ᵐ y ∂(volume.restrict (Ioi e)), 0 ≤ C y*((y+c)^2)⁻¹ :=
    ae_restrict_of_ae hNonneg
  change (∫ y in Ioi e, C y*((y+c)^2)⁻¹) = _
  rw [integral_eq_lintegral_of_nonneg_ae hRestr hMeas.aestronglyMeasurable, ← lintegral_indicator measurableSet_Ioi]
  congr 1
  apply lintegral_congr_ae
  have hNe : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ e := by
    rw [ae_iff]
    rw [show ({a : ℝ | ¬ a ≠ e} : Set ℝ) = {e} by ext a; simp]
    exact measure_singleton e
  filter_upwards [hNe] with y hne
  by_cases h : e < y
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    have hy : ¬ e ≤ y := by intro he; exact hne (le_antisymm (le_of_not_gt h) he)
    show 0 = ENNReal.ofReal ((if e ≤ y then _ else 0)*((y+c)^2)⁻¹)
    simp [hy]

#print axioms guide_stieltjes_transform

#print axioms guide_measure_edge_atom
#print axioms guide_change_of_variables

#print axioms guide_measure_unit
#print axioms guide_measure_below

#print axioms guide_inverse_exists

#print axioms guide_slope_limit

#print axioms derivative_guide_f_slope
#print axioms guide_derivative_signs

end SAQG.Full.Dynamics
