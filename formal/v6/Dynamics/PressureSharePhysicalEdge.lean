import Dynamics.PressureShareReadings
import Dynamics.PressureMeasuredWindow
import Dynamics.PressureShareRigidEdge

/-! The measured first pressure branch and the actual finite-port
orientation branch are compared at the same physical lowest threshold.
An arbitrarily small nonzero pressure fraction changes the leading power. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open Filter Set Topology MeasureTheory SAQG.Quantum PressureLineMoments
open SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.MeasuredFirstBranch SAQG.Release.MeasuredFirstOpening
open scoped Topology
set_option maxHeartbeats 1300000

theorem resolved_proper_frequency_stays_on_first_pressure_branch
    (y a b ω : ℝ) (hy : 0<y) (ha : 0<a) (hb : 0<b)
    (hlo : 2*Real.sqrt y<ω)
    (hhi : ω-2*Real.sqrt y < 2*min (Real.sqrt (y+a)-Real.sqrt y)
      (Real.sqrt (y+b)-Real.sqrt y)) :
    4*y<ω^2 ∧ shiftedPressureCut y a b (ω^2)=majoranaCut y (ω^2) := by
  have hω : 0<ω := (show 0<2*Real.sqrt y by positivity).trans hlo
  have hA : ω<2*Real.sqrt (y+a) := by
    have H := mul_le_mul_of_nonneg_left
      (min_le_left (Real.sqrt (y+a)-Real.sqrt y) (Real.sqrt (y+b)-Real.sqrt y))
      (by norm_num : (0:ℝ)≤2)
    linarith
  have hB : ω<2*Real.sqrt (y+b) := by
    have H := mul_le_mul_of_nonneg_left
      (min_le_right (Real.sqrt (y+a)-Real.sqrt y) (Real.sqrt (y+b)-Real.sqrt y))
      (by norm_num : (0:ℝ)≤2)
    linarith
  have h0 : 4*y<ω^2 := by
    have H := pow_lt_pow_left₀ hlo (by positivity : 0≤2*Real.sqrt y) (by decide : (2:ℕ)≠0)
    rw [mul_pow,Real.sq_sqrt hy.le] at H
    nlinarith
  have hAB : ω^2≤4*(y+min a b) := by
    rw [add_min,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤4)]
    apply le_min
    · have H := pow_lt_pow_left₀ hA hω.le (by decide : (2:ℕ)≠0)
      rw [mul_pow,Real.sq_sqrt (by positivity)] at H
      nlinarith
    · have H := pow_lt_pow_left₀ hB hω.le (by decide : (2:ℕ)≠0)
      rw [mul_pow,Real.sq_sqrt (by positivity)] at H
      nlinarith
  exact ⟨h0,shifted_pressure_first_band y a b (ω^2) ha hb h0 hAB⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_positive_pressure_share_changes_measured_opening (S : SpectralPort ι)
    (B : BaseFirstTwo S) (M x a b δ u v ε : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (hv : ∀ i,0<S.w i)
    (hDist : Function.Injective (baseGap S)) (hu : 0<u) (hw : 0<v)
    (hε : 0<ε) (hF : 0<M*guideWorkJ S.dynamics x a b/(4*Real.pi)) :
    let y := lowest S x
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let lo := 4*y
    let hi := min (4*lowest S (x+min a b))
      ((Real.sqrt y+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2)
    let R := fun h => regularRatio S B.first (y+h) y
    let p := (Ioo lo hi).piecewise (SAQG.Release.FirstBandProfile.density R lo) (spectralDensity P)
    let F := M*guideWorkJ S.dynamics x a b/(4*Real.pi)
    let w := 1/(4*Real.pi)
    let phase := fun h : ℝ => clampedPairAbsorption p M (lo+h)
    let combined := fun h : ℝ => (1-ε)*phase h+(ε*F/w)*shiftedPressureCut y u v (lo+h)
    Tendsto (fun h => phase h/(h*Real.sqrt h)) (𝓝[>] 0) (𝓝 (M*Real.sqrt lo/(96*Real.pi))) ∧
      Tendsto (fun h => phase h/Real.sqrt h) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => combined h/Real.sqrt h) (𝓝[>] 0) (𝓝 ((ε*F/w)*(y/(2*Real.sqrt lo)))) ∧
      0<(ε*F/w)*(y/(2*Real.sqrt lo)) := by
  intro y P lo hi R p F w phase combined
  have hy : 0<y := by
    unfold y
    rw [lowest_eq S x hx]
    exact (loadedPort S x hx).positive _
  have H : Tendsto (fun h => phase h/(h*Real.sqrt h)) (𝓝[>] 0) (𝓝 (M*Real.sqrt lo/(96*Real.pi))) :=
    (actual_first_edge_observables S B M x a b δ hM hx ha hb hd hg hv hDist).2.2.1
  have hZero : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have HP : Tendsto (fun h => phase h/Real.sqrt h) (𝓝[>] 0) (𝓝 0) := by
    have H := H.mul hZero
    rw [mul_zero] at H
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with h hh
    have h' : 0<h := hh
    field_simp [h'.ne',(Real.sqrt_pos.2 h').ne']
  have HL : Tendsto (fun h => shiftedPressureCut y u v (lo+h)/Real.sqrt h)
      (𝓝[>] 0) (𝓝 (y/(2*Real.sqrt lo))) :=
    shifted_pressure_actual_root_opening y u v hy hu hw
  have Hcomb := (HP.const_mul (1-ε)).add (HL.const_mul (ε*F/w))
  simp only [mul_zero,zero_add] at Hcomb
  refine ⟨H,HP,?_,?_⟩
  · apply Hcomb.congr
    intro h
    unfold combined
    ring
  · have hLo : 0<lo := by unfold lo; positivity
    dsimp only [F,w]
    positivity

/-- The source's one-rigid-level comparison holds with exactly the same
baseline mass and both actual load increments on the two outputs. -/
theorem actual_one_rigid_level_nonzero_share_changes_opening (y a b M F ε : ℝ)
    (hy : 0<y) (ha : 0<a) (hb : 0<b) (hM : 0<M) (hF : 0<F) (hε : 0<ε) :
    let lo := 4*y
    let w := (1:ℝ)/(4*Real.pi)
    let phase := fun h : ℝ => rigidOneLevelPhaseCut y a b M (lo+h)
    let combined := fun h : ℝ => (1-ε)*phase h+(ε*F/w)*shiftedPressureCut y a b (lo+h)
    Tendsto (fun h => phase h/(h*Real.sqrt h)) (𝓝[>] 0) (𝓝 (M*Real.sqrt lo/(96*Real.pi))) ∧
      Tendsto (fun h => combined h/Real.sqrt h) (𝓝[>] 0) (𝓝 ((ε*F/w)*(y/(2*Real.sqrt lo)))) ∧
      0<M*Real.sqrt lo/(96*Real.pi) ∧ 0<(ε*F/w)*(y/(2*Real.sqrt lo)) := by
  intro lo w phase combined
  have H : Tendsto (fun h => phase h/(h*Real.sqrt h)) (𝓝[>] 0)
      (𝓝 (M*Real.sqrt lo/(96*Real.pi))) :=
    original_single_rigid_loaded_phase_opens_three_halves y a b M hy ha hb
  have hZero : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have HP : Tendsto (fun h => phase h/Real.sqrt h) (𝓝[>] 0) (𝓝 0) := by
    have H := H.mul hZero
    rw [mul_zero] at H
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with h hh
    have h' : 0<h := hh
    field_simp [h'.ne',(Real.sqrt_pos.2 h').ne']
  have HL : Tendsto (fun h => shiftedPressureCut y a b (lo+h)/Real.sqrt h)
      (𝓝[>] 0) (𝓝 (y/(2*Real.sqrt lo))) :=
    shifted_pressure_actual_root_opening y a b hy ha hb
  have Hcomb := (HP.const_mul (1-ε)).add (HL.const_mul (ε*F/w))
  simp only [mul_zero,zero_add] at Hcomb
  refine ⟨H,?_,?_,?_⟩
  · apply Hcomb.congr
    intro h
    unfold combined
    ring
  · have hLo : 0<lo := by unfold lo; positivity
    positivity
  · have hLo : 0<lo := by unfold lo; positivity
    dsimp only [w]
    positivity

theorem empty_region_limit_disables_held_share
    (P L : PositiveShearMeasure) (C F w z : ℝ) (hF : 0<F) :
    Tendsto (fun n : ℝ => heldAlignedParallel P L C F (n*w/(3*F)) z)
      (𝓝[>] 0) (𝓝 (heldPressureKernel P C z)) := by
  have h : Continuous (fun n : ℝ => heldAlignedParallel P L C F (n*w/(3*F)) z) := by
    unfold heldAlignedParallel
    fun_prop
  have H : ContinuousWithinAt
      (fun n : ℝ => heldAlignedParallel P L C F (n*w/(3*F)) z) (Ioi (0:ℝ)) 0 :=
    h.continuousAt.continuousWithinAt
  simpa only [heldAlignedParallel,zero_mul,zero_div,sub_zero,one_mul,add_zero]
    using H.tendsto

#print axioms resolved_proper_frequency_stays_on_first_pressure_branch
#print axioms actual_positive_pressure_share_changes_measured_opening
#print axioms actual_one_rigid_level_nonzero_share_changes_opening
#print axioms empty_region_limit_disables_held_share
end SAQG.Full.Dynamics.PressureShare
