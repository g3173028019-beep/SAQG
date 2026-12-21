import Foundation.LogPolar
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Full angular-fibre Hilbert representation, with Fubini rather than
an ad hoc angular average. No angular information is quotiented out. -/
set_option autoImplicit false
namespace SAQG.Foundation.FibreHilbert
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal
open AreaHilbert LogPolar

noncomputable abbrev Fibres := Lp LogL2 2 angles

noncomputable local instance : MeasurableSpace LogL2 := borel _
local instance : BorelSpace LogL2 := ⟨rfl⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
local instance : SecondCountableTopology LogL2 :=
  MeasureTheory.Lp.SecondCountableTopology

local instance : IsFiniteMeasure angles := by
  refine ⟨?_⟩
  unfold angles
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

theorem lp_norm_sq {X : Type} [MeasurableSpace X] {μ : Measure X}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : Lp E 2 μ) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  have h := congrArg Complex.re (MeasureTheory.L2.inner_def (𝕜 := ℂ) f f)
  have hr := integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)
  simp only [RCLike.re_eq_complex_re] at hr
  rw [← hr] at h
  simpa only [← RCLike.re_eq_complex_re, ← @norm_sq_eq_re_inner ℂ] using h

noncomputable def sectionRep (f : ℝ × ℝ → ℂ) (θ : ℝ) : LogL2 := by
  classical
  exact if h : MemLp (fun u => f (u,θ)) 2 (volume : Measure ℝ) then h.toLp _ else 0

theorem sectionRep_coe {f : ℝ × ℝ → ℂ} {θ : ℝ}
    (h : MemLp (fun u => f (u,θ)) 2 (volume : Measure ℝ)) :
    sectionRep f θ =ᵐ[volume] fun u => f (u,θ) := by
  rw [sectionRep,dite_eq_left h]
  exact h.coeFn_toLp

theorem sectionRep_valid_set {f : ℝ × ℝ → ℂ} (hf : Measurable f) :
    MeasurableSet {θ : ℝ | MemLp (fun u => f (u,θ)) 2 (volume : Measure ℝ)} := by
  have hθ (θ : ℝ) : AEStronglyMeasurable (fun u => f (u,θ)) (volume : Measure ℝ) :=
    (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hE : Measurable (fun p : ℝ×ℝ => ‖f p‖ₑ ^ ((2 : ℝ≥0∞).toReal)) :=
    hf.eNorm.pow_const _
  have hm := hE.lintegral_prod_left' (μ := (volume : Measure ℝ))
  change MeasurableSet {θ | MemLp (fun u => f (u,θ)) 2 (volume : Measure ℝ)}
  simp_rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by simp : (2 : ℝ≥0∞) ≠ ∞) (hθ _)]
  exact measurableSet_lt hm measurable_const

theorem measurable_of_dist_to_points {X Y : Type} [MeasurableSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (h : ∀ y, Measurable (fun x => dist (f x) y)) :
    Measurable f := by
  apply measurable_of_isOpen
  intro s hs
  have hb : ∀ y : s, ∃ r : ℝ, 0 < r ∧ Metric.ball y.val r ⊆ s :=
    fun y => Metric.isOpen_iff.1 hs y.val y.property
  choose r rpos hr using hb
  have hu : (⋃ y : s, Metric.ball y.val (r y)) = s := by
    apply Subset.antisymm
    · exact iUnion_subset hr
    · intro y hy
      exact mem_iUnion.mpr ⟨⟨y,hy⟩,Metric.mem_ball_self (rpos ⟨y,hy⟩)⟩
  obtain ⟨T,hT,hcov⟩ := isOpen_iUnion_countable (fun y : s => Metric.ball y.val (r y))
    (fun _ => Metric.isOpen_ball)
  rw [← hu, ← hcov]
  simp only [preimage_iUnion]
  exact MeasurableSet.biUnion hT (fun y _ => measurableSet_lt (h y.val) measurable_const)

theorem sectionRep_measurable {f : ℝ×ℝ → ℂ} (hf : Measurable f) :
    Measurable (sectionRep f) := by
  classical
  apply measurable_of_dist_to_points
  intro g
  have hg : Measurable (g : ℝ → ℂ) := (Lp.stronglyMeasurable g).measurable
  let D : ℝ×ℝ → ℝ := fun p => ‖f p - g p.1‖^2
  have hd : Measurable D := ((hf.sub (hg.comp measurable_fst)).norm.pow_const 2)
  have hi : Measurable (fun θ : ℝ => ∫ u : ℝ, D (u,θ)) :=
    hd.stronglyMeasurable.integral_prod_left'.measurable
  let A : Set ℝ := {θ | MemLp (fun u => f (u,θ)) 2 (volume : Measure ℝ)}
  have he : (fun θ => dist (sectionRep f θ) g) =
    A.piecewise (fun θ => Real.sqrt (∫ u : ℝ, D (u,θ))) (fun _ => dist 0 g) := by
    funext θ
    by_cases hh : θ ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hh, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), lp_norm_sq]
      congr 1
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (sectionRep f θ) g, sectionRep_coe hh] with u hu hv
      change ‖(sectionRep f θ - g) u‖^2 = D (u,θ)
      rw [hu]
      change ‖sectionRep f θ u - g u‖^2 = ‖f (u,θ) - g u‖^2
      rw [hv]
    · have hhn : ¬ MemLp (fun u => f (u,θ)) 2 (volume : Measure ℝ) := hh
      rw [piecewise_eq_of_notMem _ _ _ hh, sectionRep,dite_eq_right hhn]
  rw [he]
  exact (Real.continuous_sqrt.measurable.comp hi).piecewise (sectionRep_valid_set hf) measurable_const

theorem sectionRep_ae_mem {f : ℝ×ℝ → ℂ} (hf : Measurable f) (hm : MemLp f 2 cyl) :
    ∀ᵐ θ ∂angles, MemLp (fun u => f (u,θ)) 2 (volume : Measure ℝ) := by
  have hh := ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hm).prod_left_ae
  filter_upwards [hh] with θ hθ
  exact (memLp_two_iff_integrable_sq_norm
    (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).2 hθ

theorem sectionRep_norm_sq_ae {f : ℝ×ℝ → ℂ} (hf : Measurable f) (hm : MemLp f 2 cyl) :
    (fun θ => ‖sectionRep f θ‖^2) =ᵐ[angles] fun θ => ∫ u : ℝ, ‖f (u,θ)‖^2 ∂(volume : Measure ℝ) := by
  filter_upwards [sectionRep_ae_mem hf hm] with θ hθ
  rw [lp_norm_sq]
  exact integral_congr_ae ((sectionRep_coe hθ).mono (fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h))

theorem sectionRep_memLp {f : ℝ×ℝ → ℂ} (hf : Measurable f) (hm : MemLp f 2 cyl) :
    MemLp (sectionRep f) 2 angles := by
  apply (memLp_two_iff_integrable_sq_norm (sectionRep_measurable hf).aestronglyMeasurable).2
  exact ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hm).integral_prod_right.congr
    (sectionRep_norm_sq_ae hf hm).symm

noncomputable def curry (f : CylinderL2) : Fibres :=
  (sectionRep_memLp (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).toLp _

theorem curry_coe (f : CylinderL2) : curry f =ᵐ[angles] sectionRep f :=
  (sectionRep_memLp (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).coeFn_toLp

theorem curry_norm (f : CylinderL2) : ‖curry f‖ = ‖f‖ := by
  have he : ‖curry f‖^2 = ‖f‖^2 := by
    rw [lp_norm_sq, lp_norm_sq]
    calc
      _ = ∫ θ, ‖sectionRep f θ‖^2 ∂angles :=
        integral_congr_ae ((curry_coe f).mono (fun _ h => congrArg (fun z : LogL2 => ‖z‖^2) h))
      _ = ∫ θ, (∫ u : ℝ, ‖f (u,θ)‖^2 ∂(volume : Measure ℝ)) ∂angles :=
        integral_congr_ae (sectionRep_norm_sq_ae (Lp.stronglyMeasurable f).measurable (Lp.memLp f))
      _ = _ := by
        exact (integral_prod_symm _ ((memLp_two_iff_integrable_sq_norm
          (Lp.aestronglyMeasurable f)).1 (Lp.memLp f))).symm
  nlinarith [norm_nonneg (curry f), norm_nonneg f]

theorem ae_radial_slices {P : ℝ×ℝ → Prop} (h : ∀ᵐ p ∂cyl, P p) :
    ∀ᵐ θ ∂angles, ∀ᵐ u ∂(volume : Measure ℝ), P (u,θ) := by
  have hs : MeasurePreserving Prod.swap (angles.prod (volume : Measure ℝ)) cyl :=
    Measure.measurePreserving_swap
  exact Measure.ae_ae_of_ae_prod (hs.quasiMeasurePreserving.ae h)

theorem curry_ae_radial (f : CylinderL2) :
    ∀ᵐ θ ∂angles, curry f θ =ᵐ[volume] fun u => f (u,θ) := by
  filter_upwards [curry_coe f,
    sectionRep_ae_mem (Lp.stronglyMeasurable f).measurable (Lp.memLp f)] with θ hθ hm
  rw [hθ]
  exact sectionRep_coe hm

theorem curry_add (f g : CylinderL2) : curry (f+g) = curry f+curry g := by
  apply Lp.ext
  filter_upwards [curry_ae_radial (f+g),curry_ae_radial f,curry_ae_radial g,
    ae_radial_slices (Lp.coeFn_add f g),Lp.coeFn_add (curry f) (curry g)] with θ hab hfa hga hfg hh
  rw [hh]
  change curry (f+g) θ = curry f θ + curry g θ
  apply Lp.ext
  filter_upwards [hab,hfa,hga,hfg,Lp.coeFn_add (curry f θ) (curry g θ)] with u ha hf hg hs hu
  rw [ha,hu]
  change (f+g) (u,θ) = curry f θ u + curry g θ u
  rw [hf,hg]
  exact hs

theorem curry_smul (c : ℂ) (f : CylinderL2) : curry (c • f) = c • curry f := by
  apply Lp.ext
  filter_upwards [curry_ae_radial (c • f),curry_ae_radial f,
    ae_radial_slices (Lp.coeFn_smul c f),Lp.coeFn_smul c (curry f)] with θ hab hfa hfg hh
  rw [hh]
  change curry (c • f) θ = c • curry f θ
  apply Lp.ext
  filter_upwards [hab,hfa,hfg,Lp.coeFn_smul c (curry f θ)] with u ha hf hs hu
  rw [ha,hu]
  change (c • f) (u,θ) = c • curry f θ u
  rw [hf]
  exact hs

noncomputable def curryIsometry : CylinderL2 →ₗᵢ[ℂ] Fibres where
  toFun := curry
  map_add' := curry_add
  map_smul' := curry_smul
  norm_map' := curry_norm

theorem curry_indicator_range (g : LogL2) {s : Set ℝ} (hs : MeasurableSet s)
    (hμ : angles s ≠ ∞) : indicatorConstLp 2 hs hμ g ∈ Set.range curryIsometry := by
  let R : Set (ℝ×ℝ) := Prod.snd ⁻¹' s
  have hR : MeasurableSet R := measurable_snd hs
  let f : ℝ×ℝ → ℂ := R.indicator (fun p => g p.1)
  have hf : MemLp f 2 cyl := ((Lp.memLp g).comp_fst angles).indicator hR.nullMeasurableSet
  let F : CylinderL2 := hf.toLp f
  refine ⟨F,?_⟩
  change curry F = _
  apply Lp.ext
  filter_upwards [curry_ae_radial F, ae_radial_slices hf.coeFn_toLp,
    indicatorConstLp_coeFn (p := 2) (μ := angles) (hs := hs) (hμs := hμ) (c := g)] with θ hθ hfθ hI
  rw [hI]
  apply Lp.ext
  by_cases hm : θ ∈ s
  · rw [indicator_of_mem hm]
    exact hθ.trans (hfθ.mono (fun u hu => hu.trans (show f (u,θ) = g u from indicator_of_mem (show (u,θ) ∈ R from hm) _)))
  · rw [indicator_of_notMem hm]
    have hz : (fun u => F (u,θ)) =ᵐ[volume] (fun _ => (0 : ℂ)) := hfθ.mono (fun u hu =>
      hu.trans (show f (u,θ) = 0 from indicator_of_notMem (show (u,θ) ∉ R from hm) _))
    exact hθ.trans (hz.trans (Lp.coeFn_zero ℂ 2 volume).symm)

theorem curry_surjective : Function.Surjective curryIsometry := by
  let P : Fibres → Prop := fun v => v ∈ Set.range curryIsometry
  refine Lp.induction (p := 2) (by simp) P ?_ ?_ curryIsometry.isometry.isClosedEmbedding.isClosed_range
  · intro g s hs hμ
    simpa [P] using curry_indicator_range g hs hμ.ne
  · rintro a b ha hb _ ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q, by rw [map_add,hp,hq]⟩

/-- True direct integral decomposition with all angular fibres retained. -/
noncomputable def fibreUnitary : CylinderL2 ≃ₗᵢ[ℂ] Fibres :=
  LinearIsometryEquiv.ofSurjective curryIsometry curry_surjective

end SAQG.Foundation.FibreHilbert
