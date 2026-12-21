import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §27, lines 7548–7562, the actual two-dimensional time evolution
(A,V)'=(V,−P̄/(4FA)) with initial rest. Independently re-derived after reset.
Local before caustics, not an assertion of global positive solvability. -/
noncomputable section
set_option autoImplicit false
open Set Metric Function ODE
open scoped NNReal Topology
namespace SAQG.Full.Gravity.ProductScreen.AreaODE

def meanAreaField (F : ℝ) (P : ℝ → ℝ) (u : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, -P u/(4*F*x.1))

def meanAreaRateBound (F C : ℝ) : ℝ := 1+C/F
def meanAreaDuration (F C : ℝ) : ℝ := min 1 (1/(2*meanAreaRateBound F C))

private theorem rate_at_least_one (F C : ℝ) (hF : 0<F) (hC : 0≤C) :
    1≤meanAreaRateBound F C := le_add_of_nonneg_right (div_nonneg hC hF.le)

theorem original_mean_area_time_positive (F C : ℝ) (hF : 0<F) (hC : 0≤C) :
    0<meanAreaDuration F C := by
  have hk := rate_at_least_one F C hF hC
  exact lt_min (by norm_num) (div_pos one_pos (by linarith))

theorem original_mean_area_tube (x : ℝ × ℝ)
    (hx : x∈closedBall ((1:ℝ),(0:ℝ)) (1/2)) :
    1/2≤x.1 ∧ x.1≤3/2 ∧ |x.2|≤1/2 := by
  rw [Metric.mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at hx
  obtain ⟨h₁,h₂⟩ := hx
  rw [abs_le] at h₁
  exact ⟨by linarith only [h₁.1],by linarith only [h₁.2],by simpa only [sub_zero] using h₂⟩

private theorem meanAreaField_dist_le (F C : ℝ) (P : ℝ → ℝ) (hF : 0<F) (hC : 0≤C)
    (u : ℝ) (hu : |P u|≤C) (x y : ℝ×ℝ)
    (hx : x∈closedBall ((1:ℝ),(0:ℝ)) (1/2)) (hy : y∈closedBall ((1:ℝ),(0:ℝ)) (1/2)) :
    dist (meanAreaField F P u x) (meanAreaField F P u y) ≤
      meanAreaRateBound F C * dist x y := by
  have hx' : 1/2≤x.1 := (original_mean_area_tube x hx).1
  have hy' : 1/2≤y.1 := (original_mean_area_tube y hy).1
  have hxpos : 0<x.1 := by linarith
  have hypos : 0<y.1 := by linarith
  have hxy : 1≤4*x.1*y.1 := by
    have := mul_le_mul hx' hy' (by norm_num : (0:ℝ)≤1/2) hxpos.le
    nlinarith only [this]
  have hDen : F≤4*F*x.1*y.1 := by
    have hm := mul_le_mul_of_nonneg_left hxy hF.le
    nlinarith only [hm]
  have hEq : -P u/(4*F*x.1)-(-P u/(4*F*y.1)) =
      P u*(x.1-y.1)/(4*F*x.1*y.1) := by
    field_simp [hF.ne',hxpos.ne',hypos.ne']; ring
  have hG : |P u|/(4*F*x.1*y.1)≤meanAreaRateBound F C := by
    calc
      _ ≤ C/(4*F*x.1*y.1) := div_le_div_of_nonneg_right hu (by positivity)
      _ ≤ C/F := div_le_div_of_nonneg_left hC hF hDen
      _ ≤ meanAreaRateBound F C := le_add_of_nonneg_left zero_le_one
  have hK := rate_at_least_one F C hF hC
  rw [Prod.dist_eq,Prod.dist_eq,max_le_iff]
  constructor
  · change dist x.2 y.2≤_
    exact (le_max_right (dist x.1 y.1) (dist x.2 y.2)).trans
      (le_mul_of_one_le_left (le_trans dist_nonneg (le_max_right _ _)) hK)
  · change dist (-P u/(4*F*x.1)) (-P u/(4*F*y.1))≤_
    rw [Real.dist_eq,hEq,abs_div,abs_mul,abs_of_pos (show 0<4*F*x.1*y.1 by positivity)]
    calc
      _ = (|P u|/(4*F*x.1*y.1))*dist x.1 y.1 := by rw [Real.dist_eq]; ring
      _ ≤ meanAreaRateBound F C * dist x.1 y.1 := mul_le_mul_of_nonneg_right hG dist_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hK)

private theorem meanAreaField_norm_le (F C : ℝ) (P : ℝ → ℝ) (hF : 0<F) (hC : 0≤C)
    (u : ℝ) (hu : |P u|≤C) (x : ℝ×ℝ) (hx : x∈closedBall ((1:ℝ),(0:ℝ)) (1/2)) :
    ‖meanAreaField F P u x‖ ≤ meanAreaRateBound F C := by
  obtain ⟨hl,_,hv⟩ := original_mean_area_tube x hx
  have hK := rate_at_least_one F C hF hC
  have hP : 0<x.1 := by linarith
  have hD : F≤4*F*x.1 := by nlinarith only [mul_le_mul_of_nonneg_left hl hF.le,hF]
  change max ‖x.2‖ ‖-P u/(4*F*x.1)‖ ≤ _
  refine max_le ((show ‖x.2‖≤1/2 by simpa only [Real.norm_eq_abs] using hv).trans
      ((show (1:ℝ)/2≤1 by norm_num).trans hK)) ?_
  rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (show 0<4*F*x.1 by positivity)]
  exact ((div_le_div_of_nonneg_right hu (by positivity)).trans
    (div_le_div_of_nonneg_left hC hF hD)).trans (le_add_of_nonneg_left zero_le_one)

theorem original_mean_area_picard_state
    (F C u₀ : ℝ) (P : ℝ → ℝ) (hF : 0<F) (hC : 0≤C) (hP : Continuous P)
    (hb : ∀ u∈Icc (u₀-1) (u₀+1),|P u|≤C) :
    ∃ X : ℝ→ℝ×ℝ, Continuous X ∧ X u₀=(1,0) ∧
      (∀ u∈Icc (u₀-meanAreaDuration F C) (u₀+meanAreaDuration F C),
        X u∈closedBall ((1:ℝ),(0:ℝ)) (1/2)) ∧
      ∀ u∈Ioo (u₀-meanAreaDuration F C) (u₀+meanAreaDuration F C),
        HasDerivAt X (meanAreaField F P u (X u)) u := by
  let d := meanAreaDuration F C
  let s := Icc (u₀-d) (u₀+d)
  have hd : 0<d := original_mean_area_time_positive F C hF hC
  have hd₁ : d≤1 := min_le_left _ _
  let t₀ : s := ⟨u₀,by exact ⟨by linarith,by linarith⟩⟩
  let k : ℝ≥0 := ⟨meanAreaRateBound F C,(zero_le_one.trans (rate_at_least_one F C hF hC))⟩
  have hb' : ∀ u∈s, |P u|≤C := by
    intro u hu
    exact hb u ⟨by linarith only [hu.1,hd₁],by linarith only [hu.2,hd₁]⟩
  have hs : IsPicardLindelof (meanAreaField F P) t₀ ((1:ℝ),(0:ℝ)) (1/2) 0 k k := by
    constructor
    · intro u hu
      exact LipschitzOnWith.of_dist_le_mul (fun x hx y hy =>
        meanAreaField_dist_le F C P hF hC u (hb' u hu) x y hx hy)
    · intro x _
      exact (continuous_const.prodMk (hP.neg.div_const (4*F*x.1))).continuousOn
    · intro u hu x hx
      exact meanAreaField_norm_le F C P hF hC u (hb' u hu) x hx
    · have hk : 0<(k:ℝ) := zero_lt_one.trans_le (rate_at_least_one F C hF hC)
      have hm : d≤1/(2*(k:ℝ)) := min_le_right _ _
      have hm' := (le_div_iff₀ (show 0<2*(k:ℝ) by positivity)).mp hm
      change (k:ℝ)*max (u₀+d-u₀) (u₀-(u₀-d))≤(1/2:ℝ)-0
      rw [add_sub_cancel_left,sub_sub_cancel,max_self]
      nlinarith only [hm']
  have hinit : ((1:ℝ),(0:ℝ)) ∈ closedBall ((1:ℝ),(0:ℝ)) (0:ℝ) := by simp
  obtain ⟨g,hg⟩ := ODE.FunSpace.exists_isFixedPt_next hs hinit
  have hFixed := (ODE.FunSpace.isFixedPt_next_iff hs hinit).mp hg
  let X := g.compProj
  have hEq : ∀ t∈s, X t = ODE.picard (meanAreaField F P) u₀ (1,0) X t := by
    intro t ht
    rw [show X t=g ⟨t,ht⟩ from ODE.FunSpace.compProj_of_mem ht]
    exact hFixed ⟨t,ht⟩
  have hmem (u : ℝ) : X u ∈ closedBall ((1:ℝ),(0:ℝ)) (1/2) :=
    g.compProj_mem_closedBall hs.mul_max_le
  refine ⟨X,g.continuous_compProj, ?_,fun u _=>hmem u, ?_⟩
  · rw [hEq u₀ t₀.property]
    exact ODE.picard_apply₀
  · intro u hu
    have hU : u∈s := Ioo_subset_Icc_self hu
    have hf : ContinuousOn (uncurry (meanAreaField F P)) (s ×ˢ closedBall (1,0) (1/2)) :=
      continuousOn_prod_of_continuousOn_lipschitzOnWith' _ k hs.lipschitzOnWith hs.continuousOn
    have hz := ODE.hasDerivWithinAt_picard_Icc t₀.property hf
      g.continuous_compProj.continuousOn (fun u _=>hmem u) (1,0) hU
    have hx := hz.congr hEq (hEq u hU)
    exact hx.hasDerivAt (Icc_mem_nhds hu.1 hu.2)

theorem original_prescribed_mean_positive_area_local
    (F C u₀ : ℝ) (P : ℝ → ℝ) (hF : 0<F) (hC : 0≤C) (hP : Continuous P)
    (hb : ∀ u∈Icc (u₀-1) (u₀+1),|P u|≤C) :
    let U := Ioo (u₀-meanAreaDuration F C) (u₀+meanAreaDuration F C)
    ∃ A : ℝ→ℝ, ContDiffOn ℝ 2 A U ∧ A u₀=1 ∧ deriv A u₀=0 ∧
      ∀ u∈U, (1/2≤A u ∧ A u≤3/2 ∧ |deriv A u|≤1/2) ∧
        -4*F*A u*deriv (deriv A) u=P u := by
  dsimp only
  let d := meanAreaDuration F C
  let U := Ioo (u₀-d) (u₀+d)
  obtain ⟨X,hX,h₀,htube,hD⟩ := original_mean_area_picard_state F C u₀ P hF hC hP hb
  let A : ℝ→ℝ := fun u => (X u).1
  let V : ℝ→ℝ := fun u => (X u).2
  have hAu (u) (hu : u∈U) : HasDerivAt A (V u) u := by
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hD u hu)
  have hVu (u) (hu : u∈U) : HasDerivAt V (-P u/(4*F*A u)) u := by
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hD u hu)
  have hBounds (u) (hu : u∈U) := original_mean_area_tube (X u) (htube u (Ioo_subset_Icc_self hu))
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_Ioo _ _
  have hB : ContinuousOn (fun u => -P u/(4*F*A u)) U := by
    refine hP.neg.continuousOn.div (by exact (continuous_const.mul hX.fst).continuousOn) ?_
    intro u hu
    exact (mul_pos (mul_pos (by norm_num) hF) (lt_of_lt_of_le (by norm_num) (hBounds u hu).1)).ne'
  have hV1 : ContDiffOn ℝ 1 V U := by
    apply (contDiffOn_one_iff_derivWithin hU).mpr
    refine ⟨fun u hu=>(hVu u hu).differentiableAt.differentiableWithinAt, ?_⟩
    exact hB.congr (fun u hu=>(hVu u hu).hasDerivWithinAt.derivWithin (hU u hu))
  have hA2 : ContDiffOn ℝ 2 A U := by
    change ContDiffOn ℝ (1+1) A U
    apply (contDiffOn_succ_iff_derivWithin hU).mpr
    refine ⟨fun u hu=>(hAu u hu).differentiableAt.differentiableWithinAt,by simp, ?_⟩
    exact hV1.congr (fun u hu=>(hAu u hu).hasDerivWithinAt.derivWithin (hU u hu))
  have h₀U : u₀∈U := by
    have hd : 0<d := original_mean_area_time_positive F C hF hC
    exact ⟨by linarith,by linarith⟩
  refine ⟨A,hA2,congrArg Prod.fst h₀, (hAu u₀ h₀U).deriv.trans (congrArg Prod.snd h₀),?_⟩
  intro u hu
  have he : deriv A =ᶠ[𝓝 u] V := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
    exact (hAu s hs).deriv
  have hDD : deriv (deriv A) u = -P u/(4*F*A u) :=
    he.deriv_eq.trans (hVu u hu).deriv
  obtain ⟨hl,hh,hv⟩ := hBounds u hu
  refine ⟨⟨hl,hh,by rwa [(hAu u hu).deriv]⟩,?_⟩
  have hp : 0<A u := by linarith only [hl]
  rw [hDD]
  field_simp [hF.ne',hp.ne']

#print axioms original_mean_area_time_positive
#print axioms original_mean_area_tube
#print axioms original_mean_area_picard_state
#print axioms original_prescribed_mean_positive_area_local
end SAQG.Full.Gravity.ProductScreen.AreaODE
