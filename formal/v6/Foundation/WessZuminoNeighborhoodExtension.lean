import Foundation.WessZuminoField
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Thickening

/-! A smooth saturation of a closed cube through any prescribed
open neighborhood. It turns an actual local SU(3) homotopy into an
ambient one without changing any field or matched trace on the cube.
The construction stays inside the given SU(3)-valued domain; no
group interpolation or topology is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

noncomputable def wzLeftSaturate (h x : ℝ) : ℝ :=
  let b := Real.smoothTransition ((x+h)/h)
  b*x+(1-b)*(-h/2)

theorem wzLeftSaturate_eq (h x : ℝ) (hh : 0 < h) (hx : 0 ≤ x) :
    wzLeftSaturate h x = x := by
  have hb : Real.smoothTransition ((x+h)/h) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hh]
    linarith
  simp [wzLeftSaturate,hb]

theorem wzLeftSaturate_lower (h x : ℝ) (hh : 0 < h) : -h ≤ wzLeftSaturate h x := by
  let b := Real.smoothTransition ((x+h)/h)
  have hb := Real.smoothTransition.nonneg ((x+h)/h)
  have hb' := Real.smoothTransition.le_one ((x+h)/h)
  by_cases hx : x+h ≤ 0
  · have he : b = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hh.le)
    unfold wzLeftSaturate
    change -h ≤ b*x+(1-b)*(-h/2)
    rw [he]
    linarith
  · have hm := mul_nonneg hb (le_of_lt (lt_of_not_ge hx))
    have hn := mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ h/2 by positivity)
    change -h ≤ b*x+(1-b)*(-h/2)
    change 0 ≤ b*(x+h) at hm
    change 0 ≤ (1-b)*(h/2) at hn
    nlinarith

theorem wzLeftSaturate_upper (h x : ℝ) (hh : 0 < h) :
    wzLeftSaturate h x ≤ max 0 x := by
  by_cases hx : 0 ≤ x
  · rw [wzLeftSaturate_eq h x hh hx,max_eq_right hx]
  · have hle : x ≤ 0 := le_of_lt (lt_of_not_ge hx)
    have hb := Real.smoothTransition.nonneg ((x+h)/h)
    have hb' := Real.smoothTransition.le_one ((x+h)/h)
    rw [max_eq_left hle]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hb hle)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb') (by linarith))

theorem wzLeftSaturate_contDiff (h : ℝ) : ContDiff ℝ 2 (wzLeftSaturate h) := by
  have hb : ContDiff ℝ 2 (fun x : ℝ => Real.smoothTransition ((x+h)/h)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const h)
  exact (hb.mul contDiff_id).add ((contDiff_const.sub hb).mul contDiff_const)

noncomputable def wzBoxSaturate (h x : ℝ) : ℝ := 1-wzLeftSaturate h (1-wzLeftSaturate h x)

theorem wzBoxSaturate_eq (h x : ℝ) (hh : 0 < h) (hx : x ∈ Icc (0:ℝ) 1) :
    wzBoxSaturate h x = x := by
  rw [wzBoxSaturate,wzLeftSaturate_eq h x hh hx.1,wzLeftSaturate_eq h _ hh (sub_nonneg.mpr hx.2)]
  ring

theorem wzBoxSaturate_bounds (h x : ℝ) (hh : 0 < h) :
    wzBoxSaturate h x ∈ Icc (-h) (1+h) := by
  have hL := wzLeftSaturate_lower h x hh
  have hr := wzLeftSaturate_lower h (1-wzLeftSaturate h x) hh
  have ht := wzLeftSaturate_upper h (1-wzLeftSaturate h x) hh
  have ht' : wzLeftSaturate h (1-wzLeftSaturate h x) ≤ 1+h :=
    ht.trans (max_le (by linarith) (by linarith))
  exact ⟨by unfold wzBoxSaturate; linarith,by unfold wzBoxSaturate; linarith⟩

theorem wzBoxSaturate_contDiff (h : ℝ) : ContDiff ℝ 2 (wzBoxSaturate h) :=
  contDiff_const.sub ((wzLeftSaturate_contDiff h).comp
    (contDiff_const.sub (wzLeftSaturate_contDiff h)))

theorem wzCube_nearby_clamp {n : ℕ} (h : ℝ) (hh : 0 ≤ h) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Icc (-h) (1+h)) :
    x ∈ Metric.cthickening h (Icc (0 : Fin n → ℝ) 1) := by
  let y : Fin n → ℝ := fun i => max 0 (min 1 (x i))
  have hy : y ∈ Icc (0 : Fin n → ℝ) 1 :=
    ⟨fun i => le_max_left _ _,fun i => max_le zero_le_one (min_le_left _ _)⟩
  apply Metric.mem_cthickening_of_dist_le x y h _ hy
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hh).2
  intro i
  change ‖x i-y i‖ ≤ h
  rw [Real.norm_eq_abs,abs_le]
  by_cases h0 : x i ≤ 0
  · have he : y i = 0 := by
      unfold y
      rw [min_eq_right (h0.trans zero_le_one),max_eq_left h0]
    rw [he,sub_zero]
    exact ⟨(hx i).1,h0.trans hh⟩
  · have h0' : 0 ≤ x i := le_of_lt (lt_of_not_ge h0)
    by_cases h1 : 1 ≤ x i
    · have he : y i = 1 := by
        unfold y
        rw [min_eq_left h1,max_eq_right zero_le_one]
      rw [he]
      constructor <;> linarith [(hx i).2]
    · have h1' : x i ≤ 1 := le_of_lt (lt_of_not_ge h1)
      have he : y i = x i := by
        unfold y
        rw [min_eq_right h1',max_eq_right h0']
      rw [he,sub_self]
      exact ⟨neg_nonpos.mpr hh,hh⟩

theorem wzCube_smooth_saturation {n : ℕ} (O : Set (Fin n → ℝ)) (ho : IsOpen O)
    (hK : Icc (0 : Fin n → ℝ) 1 ⊆ O) :
    ∃ f : (Fin n → ℝ) → (Fin n → ℝ), ContDiff ℝ 2 f ∧
      MapsTo f univ O ∧ EqOn f id (Icc 0 1) := by
  obtain ⟨h,hh,hC⟩ := (isCompact_Icc (a := (0:Fin n → ℝ)) (b := 1)).exists_cthickening_subset_open ho hK
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => wzBoxSaturate h (x i)
  refine ⟨f,?_,?_,?_⟩
  · apply contDiff_pi.2
    intro i
    exact (wzBoxSaturate_contDiff h).comp (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff
  · intro x _
    apply hC
    exact wzCube_nearby_clamp h hh.le (f x) (fun i => wzBoxSaturate_bounds h (x i) hh)
  · intro x hx
    funext i
    exact wzBoxSaturate_eq h (x i) hh ⟨hx.1 i,hx.2 i⟩

theorem wzLocalCubicalHomotopy_extend {n : ℕ} (O : Set (Fin n → ℝ)) (ho : IsOpen O)
    (hK : Icc (0 : Fin n → ℝ) 1 ⊆ O) (F : ℝ × (Fin n → ℝ) → Mat3)
    (hf : ContDiffOn ℝ 2 F ((univ : Set ℝ) ×ˢ O))
    (hU : ∀ p ∈ (univ : Set ℝ) ×ˢ O, F p ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    ∃ U : SmoothSU3 (ℝ × (Fin n → ℝ)), EqOn U.field F ((univ : Set ℝ) ×ˢ Icc 0 1) := by
  obtain ⟨f,hfC,hfO,hfK⟩ := wzCube_smooth_saturation O ho hK
  let q : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun x => (x.1,f x.2)
  have hq : ContDiff ℝ 2 q := contDiff_fst.prodMk (hfC.comp contDiff_snd)
  have hmaps : MapsTo q univ ((univ : Set ℝ) ×ˢ O) := fun x _ =>
    ⟨mem_univ _,hfO (mem_univ x.2)⟩
  let U : SmoothSU3 (ℝ × (Fin n → ℝ)) :=
    ⟨F ∘ q,contDiffOn_univ.mp (hf.comp hq.contDiffOn hmaps),
      fun x => hU (q x) (hmaps (mem_univ x))⟩
  refine ⟨U,?_⟩
  intro x hx
  change F (x.1,f x.2) = F x
  rw [hfK hx.2]
  rfl

end SAQG.Foundation.WessZumino
