import Dynamics.GuideAbsoluteTest

/-! §6 absolute test on the literal first-order guide of the manuscript.
The Stieltjes measure here is not a fitted copy or a particle continuum. -/
namespace SAQG.Full.Dynamics
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1200000

def measuredAbsoluteGuide (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j ∈ P.levels, δ≤j.mass^2) (c : ℝ) : ℝ :=
  inverseGuideMoment (guideCDF P δ hδ hg).measure 1 c

theorem guide_edge_positive (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j ∈ P.levels, δ≤j.mass^2) : 0<guideF P 0 := by
  have h := (compressedPort_bound P 0 0 δ (by norm_num) (by norm_num) hδ hg).1
  rw [guideF_matches P 0 (by norm_num)]
  exact inv_pos.mpr (by simpa [compressedPort] using h)

theorem measuredAbsoluteGuide_whole_certificate (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j ∈ P.levels, δ≤j.mass^2) :
    let μ := (guideCDF P δ hδ hg).measure
    let e := guideF P 0
    let G := measuredAbsoluteGuide P δ hδ hg
    μ univ=1 ∧ μ (Iio e)=0 ∧ 0<e ∧
    (∀ c>-e, 0<G c ∧ G c≤(e+c)⁻¹ ∧
      ∀ n : ℕ, 0<(-1:ℝ)^n*iteratedDeriv n G c) ∧
    StrictAntiOn G (Ioi (-e)) ∧
    Tendsto (fun c : ℝ => c*G c) atTop (𝓝 1) ∧
    (∀ x a b : ℝ, 0≤x → 0≤a → 0≤b →
      8*Real.pi*guideWorkJ P x a b = ∫ r, G (x+r.1+r.2) ∂exposureMeasure a b) := by
  intro μ e G
  have hu : μ univ=1 := guide_measure_unit P δ hδ hg
  letI : IsProbabilityMeasure μ := ⟨hu⟩
  have hμ : μ (Iio e) = 0 := guide_measure_open_below P δ hδ hg
  have hY : ∀ᵐ y ∂μ, e≤y := by
    rw [ae_iff]
    have hs : {y : ℝ | ¬ e ≤ y} = Iio e := by ext y; simp [not_le]
    rw [hs]
    exact hμ
  have he : 0<e := guide_edge_positive P δ hδ hg
  have hw : ∀ᵐ y ∂μ, 0≤y := hY.mono fun y hy => he.le.trans hy
  refine ⟨hu,hμ,he,?_,?_,inverseGuide_unit_residue μ hw,?_⟩
  · intro c hc
    have hp : 0<e+c := by linarith
    let f := fun y : ℝ => (c+y)⁻¹
    have hf : Integrable f μ := by
      refine (integrable_const ((e+c)⁻¹:ℝ)).mono' (by unfold f; fun_prop) ?_
      filter_upwards [hY] with y hy
      have hy' : 0<c+y := by linarith
      rw [Real.norm_eq_abs,abs_of_pos (show 0<f y from inv_pos.mpr hy')]
      exact inv_anti₀ hp (by linarith)
    have hle : G c≤(e+c)⁻¹ := by
      have h := integral_mono_ae hf (integrable_const ((e+c)⁻¹:ℝ))
        (hY.mono (fun y hy => inv_anti₀ hp (show e+c≤c+y by linarith)))
      have hreal : μ.real univ = 1 := by simp [Measure.real, hu]
      simpa only [G,measuredAbsoluteGuide,inverseGuideMoment,pow_one, f,
        integral_const,hreal,one_smul] using h
    exact ⟨inverseGuideMoment_positive μ 1 e c hY hc,hle,
      fun n => inverseGuide_strict_sign μ e hY n c hc⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ioi (-e))
    · intro c hc
      exact (inverseGuideMoment_derivative μ 1 e c hY hc).continuousAt.continuousWithinAt
    · intro c hc
      rw [interior_Ioi] at hc
      change deriv (inverseGuideMoment μ 1) c < 0
      rw [(inverseGuideMoment_derivative μ 1 e c hY hc).deriv]
      have hpos := inverseGuideMoment_positive μ 2 e c hY hc
      simpa using neg_neg_of_pos hpos
  · intro x a b hx ha hb
    simpa only [G,measuredAbsoluteGuide,inverseGuideMoment,pow_one,add_comm]
      using static_guide_full_stieltjes P x a b δ hx ha hb hδ hg


theorem measuredGuide_no_atoms_above (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j ∈ P.levels, δ≤j.mass^2) (y : ℝ) (hy : guideF P 0<y) :
    (guideCDF P δ hδ hg).measure {y}=0 := by
  let e := guideF P 0
  let E := GuideOrderIso P δ hδ hg
  let z : ℝ → Ici e := fun t => ⟨max t e, mem_Ici.mpr (le_max_right t e)⟩
  let slope := fun L : ℝ => guideMom P L 2/(guideMom P L 1)^2
  let r := fun L : Ici (0:ℝ) => (slope L)⁻¹
  have hR : Continuous r := by
    have hS : Continuous (fun L : Ici (0:ℝ) => slope L) := by
      have hs : ContinuousOn slope (Ici (0:ℝ)) := fun L hL =>
        (derivative_guide_f_slope P L δ hL hδ hg).continuousAt.continuousWithinAt
      change Continuous (Set.domRestrict (Ici (0:ℝ)) slope)
      exact continuousOn_iff_continuous_domRestrict.mp hs
    exact hS.inv₀ (fun L => ((show (0:ℝ)<1 by norm_num).trans_le
      (guide_derivative_signs P L δ L.2 hδ hg).1).ne')
  have hz : Continuous z := (continuous_id.max continuous_const).subtype_mk _
  have hC : ContinuousAt (guideCDF P δ hδ hg) y := by
    apply (hR.comp (E.symm.continuous.comp hz)).continuousAt.congr
    filter_upwards [Ioi_mem_nhds hy] with t ht
    have hEq : guideF P (E.symm (z t)).val=t := by
      have H := congrArg Subtype.val (E.apply_symm_apply (z t))
      change guideF P (E.symm (z t)).val=max t e at H
      exact H.trans (max_eq_left (mem_Ioi.mp ht).le)
    change (slope (E.symm (z t)).val)⁻¹ = guideCDF P δ hδ hg t
    calc
      _ = guideCDF P δ hδ hg (guideF P (E.symm (z t)).val) :=
        (guideCDF_eval P δ _ hδ hg (E.symm (z t)).2).symm
      _ = _ := congrArg (fun u : ℝ => guideCDF P δ hδ hg u) hEq
  rw [StieltjesFunction.measure_singleton, leftLim_eq_of_tendsto hC.continuousWithinAt]
  simp

theorem measuredGuide_edge_atom_pos (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j ∈ P.levels, δ≤j.mass^2) :
    0 < (guideCDF P δ hδ hg).measure {guideF P 0} := by
  rw [guide_measure_edge_atom]
  apply ENNReal.ofReal_pos.mpr
  change 0 < (guideMom P 0 2 / (guideMom P 0 1)^2)⁻¹
  apply inv_pos.mpr
  exact (by norm_num : (0:ℝ)<1).trans_le
    (guide_derivative_signs P 0 δ le_rfl hδ hg).1

#print axioms measuredGuide_no_atoms_above
#print axioms measuredGuide_edge_atom_pos

#print axioms guide_edge_positive
#print axioms measuredAbsoluteGuide_whole_certificate
end
end SAQG.Full.Dynamics
