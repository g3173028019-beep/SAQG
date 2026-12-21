import Gravity.Section27TorusFourierPoisson
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! General-source time regularity of the actual flat spatial inverse.
The first link is differentiation of the genuine normalized Fourier
coefficient under compact spatial integration. -/
namespace SAQG.Gravity.Section27Fourier
open MeasureTheory Complex Function Set Filter Metric
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 2000000

abbrev SpaceTime := ℝ × Plane

def SpatiallyPeriodic {E : Type*} (F : SpaceTime→E) : Prop :=
  ∀ t : ℝ, LatticePeriodic (fun x=>F (t,x))

def timePartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime→E) (p : SpaceTime) : E := fderiv ℝ F p (1,0)

def timePower (k : ℕ) (F : SpaceTime→ℂ) : SpaceTime→ℂ :=
  (timePartial^[k]) F

theorem unitSquare_compact : IsCompact unitSquare :=
  isCompact_univ_pi fun _=>isCompact_Icc

theorem unitSquare_measurable : MeasurableSet unitSquare :=
  MeasurableSet.pi countable_univ (fun _ _=>measurableSet_Icc)

theorem unitSquare_volume : (volume : Measure Plane) unitSquare=1 := by
  unfold unitSquare
  rw [pi_univ_Icc,Real.volume_Icc_pi]
  simp

theorem exact_sourceCoeff_square (F : Plane→ℂ) (P : LatticePeriodic F) (n : Wave) :
    sourceCoeff F n = ∫ x in unitSquare, mode (-n) x • F x := by
  have J := UnitAddTorus.mFourierCoeff_eq_integral (descend F) n (fun _=>0)
  simp only [zero_add] at J
  change UnitAddTorus.mFourierCoeff (descend F) n =
    ∫ x : Plane in {x : Plane | ∀ i,x i∈Ioc (0:ℝ) 1}, mode (-n) x • descend F (wrap x) at J
  simp_rw [descend_wrap F P] at J
  unfold sourceCoeff
  rw [J]
  have Q : {x : Plane | ∀ i,x i∈Ioc (0:ℝ) 1} = univ.pi (fun _ : Fin 2=>Ioc (0:ℝ) 1) := by
    ext x
    simp
  rw [Q]
  exact setIntegral_congr_set (Measure.pi_Ioc_ae_eq_pi_Icc
    (μ:=fun _ : Fin 2=>(volume : Measure ℝ)) (s:=Set.univ)
    (f:=fun _ : Fin 2 => (0:ℝ)) (g:=fun _ : Fin 2 => (1:ℝ)))

theorem timePartial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime→E) (H : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (timePartial F) :=
  (H.fderiv_right (by simp : (∞ : ℕ∞ω)+1≤(∞ : ℕ∞ω))).clm_apply contDiff_const

theorem timePartial_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime→E) (H : Differentiable ℝ F) (t : ℝ) (x : Plane) :
    HasDerivAt (fun u=>F (u,x)) (timePartial F (t,x)) t := by
  exact (H (t,x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

theorem timePartial_spatialPeriodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SpaceTime→E) (H : Differentiable ℝ F) (P : SpatiallyPeriodic F) :
    SpatiallyPeriodic (timePartial F) := by
  intro t k x
  have G₁ := timePartial_hasDerivAt F H t (x+lattice k)
  have G₂ := timePartial_hasDerivAt F H t x
  have E : (fun u=>F (u,x+lattice k))=(fun u=>F (u,x)) := funext (fun u=>P u k x)
  rw [E] at G₁
  exact G₁.unique G₂

theorem timePower_smooth_periodic (F : SpaceTime→ℂ) (H : ContDiff ℝ ∞ F)
    (P : SpatiallyPeriodic F) (k : ℕ) :
    ContDiff ℝ ∞ (timePower k F) ∧ SpatiallyPeriodic (timePower k F) := by
  induction k with
  | zero => exact ⟨H,P⟩
  | succ k ih =>
    unfold timePower at *
    rw [Function.iterate_succ_apply']
    exact ⟨timePartial_smooth _ ih.1,timePartial_spatialPeriodic _ (ih.1.differentiable (by simp)) ih.2⟩

/-- Uniform size of a jointly continuous function on a closed time
window times the fixed compact spatial square, proved by compactness. -/
theorem compact_box_uniform_bound (G : SpaceTime→ℂ) (HG : Continuous G) (a b : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ t∈Icc a b, ∀ x∈unitSquare, ‖G (t,x)‖≤C := by
  have B := ((isCompact_Icc (a:=a) (b:=b)).prod unitSquare_compact).bddAbove_image
    (HG.norm.continuousOn)
  obtain ⟨C,HC⟩ := B
  refine ⟨max C 0,le_max_right _ _,fun t T x X=>?_⟩
  exact (HC (mem_image_of_mem _ (show (t,x)∈Icc a b ×ˢ unitSquare from ⟨T,X⟩))).trans
    (le_max_left _ _)

def timedCoeff (F : SpaceTime→ℂ) (n : Wave) (t : ℝ) : ℂ :=
  sourceCoeff (fun x=>F (t,x)) n

/-- The time derivative is the coefficient of the derivative of the
actual source, not an assumed differential law for its amplitudes. -/
theorem hasTimeDerivAt_timedCoeff (F : SpaceTime→ℂ) (H : ContDiff ℝ ∞ F)
    (P : SpatiallyPeriodic F) (n : Wave) (t : ℝ) :
    HasDerivAt (timedCoeff F n) (timedCoeff (timePartial F) n t) t := by
  let f := fun u : ℝ => fun x : Plane=>mode (-n) x • F (u,x)
  let df := fun u : ℝ => fun x : Plane=>mode (-n) x • timePartial F (u,x)
  let μ : Measure Plane := volume.restrict unitSquare
  let K := Icc (t-1) (t+1)
  have HK : K ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have HD : Differentiable ℝ F := H.differentiable (by simp)
  have HC : Continuous (timePartial F) := (timePartial_smooth F H).continuous
  obtain ⟨C,C0,Bound⟩ := compact_box_uniform_bound (timePartial F) HC (t-1) (t+1)
  have FCont (u : ℝ) : Continuous (f u) :=
    (mode_smooth (-n)).continuous.smul (H.continuous.comp (continuous_const.prodMk continuous_id))
  have GCont (u : ℝ) : Continuous (df u) :=
    (mode_smooth (-n)).continuous.smul (HC.comp (continuous_const.prodMk continuous_id))
  have M : (volume : Measure Plane) unitSquare≠⊤ := by rw [unitSquare_volume]; simp
  have Int : Integrable (f t) μ := (FCont t).continuousOn.integrableOn_compact unitSquare_compact
  have Bnd : ∀ᵐ x ∂μ,∀ u∈K, ‖df u x‖≤C := by
    filter_upwards [ae_restrict_mem (μ:=volume) unitSquare_measurable] with x X u U
    change ‖mode (-n) x • timePartial F (u,x)‖≤C
    rw [norm_smul,mode,norm_mode_apply,one_mul]
    exact Bound u U x X
  have diff : ∀ᵐ x ∂μ,∀ u∈K, HasDerivAt (fun v=>f v x) (df u x) u :=
    Filter.Eventually.of_forall (fun x u _=>
      (timePartial_hasDerivAt F HD u x).const_smul (mode (-n) x))
  have J := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (bound:=fun _=>C) HK
    (Filter.Eventually.of_forall fun u=>(FCont u).aestronglyMeasurable) Int
    (GCont t).aestronglyMeasurable Bnd (integrableOn_const M) diff).2
  have A : (fun u=>∫ x, f u x ∂μ)=timedCoeff F n := funext fun u=>
    (exact_sourceCoeff_square (fun x=>F (u,x)) (P u) n).symm
  have B : (∫ x, df t x ∂μ)=timedCoeff (timePartial F) n t :=
    (exact_sourceCoeff_square _ (timePartial_spatialPeriodic F HD P t) n).symm
  rwa [A,B] at J

theorem timedCoeff_timePower (F : SpaceTime→ℂ) (H : ContDiff ℝ ∞ F)
    (P : SpatiallyPeriodic F) (n : Wave) (k : ℕ) :
    iteratedDeriv k (timedCoeff F n) = timedCoeff (timePower k F) n := by
  induction k with
  | zero => simp [timePower]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    obtain ⟨H',P'⟩ := timePower_smooth_periodic F H P k
    funext t
    unfold timePower
    rw [Function.iterate_succ_apply']
    exact (hasTimeDerivAt_timedCoeff (timePower k F) H' P' n t).deriv

#print axioms timePartial_hasDerivAt
#print axioms timePartial_spatialPeriodic
#print axioms exact_sourceCoeff_square
#print axioms hasTimeDerivAt_timedCoeff
#print axioms timedCoeff_timePower

end
end SAQG.Gravity.Section27Fourier
