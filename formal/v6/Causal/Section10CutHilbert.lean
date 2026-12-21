import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic

/-! §10.3. The pure frame is actual L² of log radius with values in the
unsplit Hilbert space. Measurable fibrewise conjugation is implemented as
a unitary, not just conjugation of scalar phase formulas. The strongly
continuous unitary group is suitable even for an unbounded bulk charge. -/
open MeasureTheory Filter Set
open scoped ENNReal
namespace SAQG.Causal.Section10
set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure FramePhaseGroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  atFrame : ℝ → H ≃ₗᵢ[ℂ] H
  phase_zero : ∀ x, atFrame 0 x=x
  phase_add : ∀ t u x, atFrame (t+u) x=atFrame t (atFrame u x)
  phase_jointContinuous : Continuous (fun p : ℝ × H => atFrame p.1 p.2)

theorem strong_frame_phase_jointly_continuous
    (D : ℝ → H ≃ₗᵢ[ℂ] H) (h : ∀ v, Continuous (fun t => D t v)) :
    Continuous (fun p : ℝ×H => D p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε e
  obtain ⟨δ,d,Q⟩ := (Metric.continuousAt_iff.mp (h x.2).continuousAt) (ε/2) (by positivity)
  refine ⟨min δ (ε/2),lt_min d (by positivity),?_⟩
  intro y hy
  rw [Prod.dist_eq] at hy
  have htime : dist y.1 x.1 < δ :=
    (le_max_left _ _).trans_lt (hy.trans_le (min_le_left _ _))
  have hstate : dist y.2 x.2 < ε/2 :=
    (le_max_right _ _).trans_lt (hy.trans_le (min_le_right _ _))
  calc
    dist (D y.1 y.2) (D x.1 x.2) ≤
        dist (D y.1 y.2) (D y.1 x.2) + dist (D y.1 x.2) (D x.1 x.2) := dist_triangle _ _ _
    _ = dist y.2 x.2 + dist (D y.1 x.2) (D x.1 x.2) := by rw [(D y.1).isometry.dist_eq]
    _ < ε := by linarith [Q htime]

theorem FramePhaseGroup.phase_inverse (D : FramePhaseGroup H) (x : H) (t : ℝ) :
    D.atFrame (-t) (D.atFrame t x)=x := by
  rw [← D.phase_add, neg_add_cancel, D.phase_zero]

abbrev RadialBulkL2 (H : Type*) [NormedAddCommGroup H] :=
  Lp (α:=ℝ) H 2 (volume : Measure ℝ)

def phaseMultiplierPoint (D : FramePhaseGroup H) (f : ℝ → H) (x : ℝ) : H :=
  D.atFrame x (f x)

theorem phaseMultiplier_memLp (D : FramePhaseGroup H) (f : RadialBulkL2 H) :
    MemLp (phaseMultiplierPoint D f) 2 volume :=
  (Lp.memLp f).congr_norm
    (D.phase_jointContinuous.comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f)))
    (Eventually.of_forall fun x => by simp [phaseMultiplierPoint])

def phaseMultiplier (D : FramePhaseGroup H) (f : RadialBulkL2 H) : RadialBulkL2 H :=
  (phaseMultiplier_memLp D f).toLp _

theorem phaseMultiplier_ae (D : FramePhaseGroup H) (f : RadialBulkL2 H) :
    phaseMultiplier D f =ᵐ[volume] phaseMultiplierPoint D f :=
  (phaseMultiplier_memLp D f).coeFn_toLp

def inversePhaseGroup (D : FramePhaseGroup H) : FramePhaseGroup H where
  atFrame t := D.atFrame (-t)
  phase_zero := by simpa using D.phase_zero
  phase_add t u x := by rw [neg_add, D.phase_add]
  phase_jointContinuous := D.phase_jointContinuous.comp (continuous_fst.neg.prodMk continuous_snd)

private theorem phaseMultiplier_inverse (D : FramePhaseGroup H) (f : RadialBulkL2 H) :
    phaseMultiplier (inversePhaseGroup D) (phaseMultiplier D f)=f := by
  apply Lp.ext
  filter_upwards [phaseMultiplier_ae (inversePhaseGroup D) (phaseMultiplier D f),
    phaseMultiplier_ae D f] with t ht hu
  rw [ht]
  unfold phaseMultiplierPoint at *
  rw [hu]
  exact D.phase_inverse (f t) t

def radialDress (D : FramePhaseGroup H) : RadialBulkL2 H ≃ₗᵢ[ℂ] RadialBulkL2 H where
  toFun := phaseMultiplier D
  invFun := phaseMultiplier (inversePhaseGroup D)
  left_inv := phaseMultiplier_inverse D
  right_inv f := by
    apply Lp.ext
    filter_upwards [phaseMultiplier_ae D (phaseMultiplier (inversePhaseGroup D) f),
      phaseMultiplier_ae (inversePhaseGroup D) f] with t ht hu
    rw [ht]
    unfold phaseMultiplierPoint at *
    rw [hu]
    change D.atFrame t (D.atFrame (-t) (f t)) = f t
    rw [← D.phase_add, add_neg_cancel, D.phase_zero]
  map_add' f g := by
    apply Lp.ext
    filter_upwards [phaseMultiplier_ae D (f+g), phaseMultiplier_ae D f, phaseMultiplier_ae D g,
      Lp.coeFn_add f g, Lp.coeFn_add (phaseMultiplier D f) (phaseMultiplier D g)] with t a b c d e
    rw [a,e]
    change D.atFrame t ((f+g) t)=phaseMultiplier D f t+phaseMultiplier D g t
    change (f+g) t=f t+g t at d
    rw [d,map_add,b,c]
    rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [phaseMultiplier_ae D (c • f), phaseMultiplier_ae D f, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (phaseMultiplier D f)] with t a b d e
    change phaseMultiplier D (c • f) t = (c • phaseMultiplier D f) t
    rw [a,e]
    change D.atFrame t ((c • f) t)=c • phaseMultiplier D f t
    change (c • f) t=c • f t at d
    rw [d,map_smul,b]
    rfl
  norm_map' f := by
    change ‖phaseMultiplier D f‖=‖f‖
    rw [Lp.norm_def,Lp.norm_def, eLpNorm_congr_ae (phaseMultiplier_ae D f)]
    congr 1
    exact eLpNorm_congr_norm_ae (phaseMultiplier_memLp D f).aestronglyMeasurable
      (Lp.aestronglyMeasurable f) (Eventually.of_forall fun x => by simp [phaseMultiplierPoint])

def translationMap (t : ℝ) : RadialBulkL2 H →ₗᵢ[ℂ] RadialBulkL2 H :=
  Lp.compMeasurePreservingₗᵢ (𝕜:=ℂ) (fun x : ℝ => x+t) (measurePreserving_add_right volume t)

theorem translationMap_ae (t : ℝ) (f : RadialBulkL2 H) :
    translationMap t f =ᵐ[volume] fun x => f (x+t) :=
  Lp.coeFn_compMeasurePreserving _ _

def dressedTranslation (D : FramePhaseGroup H) (t : ℝ) (f : RadialBulkL2 H) : RadialBulkL2 H :=
  radialDress D (translationMap t ((radialDress D).symm f))

theorem original_dressed_translation_readback (D : FramePhaseGroup H) (t : ℝ) (f : RadialBulkL2 H) :
    dressedTranslation D t f =ᵐ[volume] fun x => D.atFrame (-t) (f (x+t)) := by
  have A := (measurePreserving_add_right volume t).quasiMeasurePreserving.ae
    (phaseMultiplier_ae (inversePhaseGroup D) f)
  filter_upwards [phaseMultiplier_ae D (translationMap t (phaseMultiplier (inversePhaseGroup D) f)),
    translationMap_ae t (phaseMultiplier (inversePhaseGroup D) f), A] with x h j k
  change dressedTranslation D t f x = _ at h
  rw [h]
  change D.atFrame x (translationMap t (phaseMultiplier (inversePhaseGroup D) f) x) = _
  rw [j]
  have k' : phaseMultiplier (inversePhaseGroup D) f (x+t) =
      D.atFrame (-(x+t)) (f (x+t)) := k
  rw [k', ← D.phase_add]
  congr 2
  ring

def bulkPointwiseUnitary (U : H ≃ₗᵢ[ℂ] H) : RadialBulkL2 H ≃ₗᵢ[ℂ] RadialBulkL2 H := by
  let T : RadialBulkL2 H →ₗᵢ[ℂ] RadialBulkL2 H :=
    ⟨U.toContinuousLinearEquiv.toContinuousLinearMap.compLpₗ 2 volume,
      fun f => ContinuousLinearMap.norm_compLp_of_isometry
        (L := U.toContinuousLinearEquiv.toContinuousLinearMap) U.isometry f⟩
  apply LinearIsometryEquiv.ofSurjective T
  intro g
  refine ⟨U.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLp g,?_⟩
  apply Lp.ext
  filter_upwards [U.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp'
      (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLp g),
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp' g] with x h j
  change T _ x = g x
  change _ = U _ at h
  change _ = U.symm _ at j
  rw [show T (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLp g) x =
    U (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLp g x) from h, j,
      U.apply_symm_apply]

def dressedCutStep (D₁ D₂ : FramePhaseGroup H) (U : H ≃ₗᵢ[ℂ] H) :
    RadialBulkL2 H ≃ₗᵢ[ℂ] RadialBulkL2 H :=
  (radialDress D₁).symm.trans ((bulkPointwiseUnitary U).trans (radialDress D₂))

theorem original_dressed_cut_step_preserves_relative_frame (A B : FramePhaseGroup H)
    (U : H ≃ₗᵢ[ℂ] H) (t : ℝ) (f : RadialBulkL2 H) :
    dressedCutStep A B U (dressedTranslation A t f) =
      dressedTranslation B t (dressedCutStep A B U f) := by
  have C (g : RadialBulkL2 H) :
      (bulkPointwiseUnitary U g : ℝ → H) =ᵐ[volume] fun x => U (g x) :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp' g
  have X (g : RadialBulkL2 H) :
      bulkPointwiseUnitary U (translationMap t g) =
        translationMap t (bulkPointwiseUnitary U g) := by
    have h₁ := (measurePreserving_add_right volume t).quasiMeasurePreserving.ae (C g)
    apply Lp.ext
    filter_upwards [C (translationMap t g),translationMap_ae t g,
      translationMap_ae t (bulkPointwiseUnitary U g),h₁] with x a b c d
    rw [a,b,c]
    exact d.symm
  simp only [dressedCutStep,dressedTranslation,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]
  exact congrArg (radialDress B) (X _)


theorem bulkPointwiseUnitary_ae (U : H ≃ₗᵢ[ℂ] H) (g : RadialBulkL2 H) :
    (bulkPointwiseUnitary U g : ℝ → H) =ᵐ[volume] fun x => U (g x) :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp' g

theorem original_dressed_cut_joint_composition
    (A B C : FramePhaseGroup H) (U V : H ≃ₗᵢ[ℂ] H) (f : RadialBulkL2 H) :
    dressedCutStep B C V (dressedCutStep A B U f) = dressedCutStep A C (U.trans V) f := by
  simp only [dressedCutStep,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
  apply congrArg (radialDress C)
  let g := (radialDress A).symm f
  change bulkPointwiseUnitary V (bulkPointwiseUnitary U g) = bulkPointwiseUnitary (U.trans V) g
  apply Lp.ext
  filter_upwards [bulkPointwiseUnitary_ae V (bulkPointwiseUnitary U g),
    bulkPointwiseUnitary_ae U g, bulkPointwiseUnitary_ae (U.trans V) g] with x a b c
  rw [a,b,c]
  rfl

/-- Full equality being an intertwining of multiplication and every
translation, not just invariance along one orbit or agreement of means. -/
theorem original_no_frame_propagation_unique
    (D : FramePhaseGroup H) (T : ℝ → H → H) (U : H → H)
    (base : T 0=U)
    (cov : ∀ x t v, T (x+t) (D.atFrame t v) = D.atFrame t (T x v)) (x : ℝ) (v : H) :
    T x v = D.atFrame x (U (D.atFrame (-x) v)) := by
  have q := cov 0 x (D.atFrame (-x) v)
  simpa [base, ← D.phase_add, D.phase_zero] using q

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.strong_frame_phase_jointly_continuous
#print axioms SAQG.Causal.Section10.radialDress
#print axioms SAQG.Causal.Section10.original_dressed_translation_readback
#print axioms SAQG.Causal.Section10.original_dressed_cut_step_preserves_relative_frame
#print axioms SAQG.Causal.Section10.original_no_frame_propagation_unique

#print axioms SAQG.Causal.Section10.original_dressed_cut_joint_composition
