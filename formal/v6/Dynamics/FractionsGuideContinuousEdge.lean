import Dynamics.FractionsGuideMixture
import Dynamics.FractionsContinuousTriangle

/-! The edge of the actual continuous rigid reference measured by the
original guide. The two independent exposures are uniform in the real
loads u∈[0,a], v∈[0,b]. Their density 1/(ab) cancels the factor ab
in the calibrated line law. No residual spectral gap is postulated. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory SAQG.Full.Dynamics
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

def originalContinuousRigidAxial (ν : Measure ℝ) (M x a b s : ℝ) : ℝ :=
  M/(8*Real.pi)*(∫ y,(∫ u in (0:ℝ)..a,∫ v in (0:ℝ)..b,rigidAxialLine (y+x+u+v) s) ∂ν)

private theorem rpow_ratio_cut (y₀ ε y : ℝ) (hε : 0<ε) :
    (max 0 (ε-4*(y-y₀)))^(3/2:ℝ)=ε^(3/2:ℝ)*residualEdgeRatio y₀ ε y := by
  let r := 1-4*(y-y₀)/ε
  have hR : ε-4*(y-y₀)=ε*r := by
    dsimp only [r]
    rw [mul_sub ε 1 (4*(y-y₀)/ε),mul_one,←mul_div_assoc,mul_div_cancel_left₀ _ hε.ne']
  have hMax : max 0 (ε-4*(y-y₀))=ε*max 0 r := by
    rw [mul_max_of_nonneg 0 r hε.le,mul_zero,hR]
  calc
    _=(ε*max 0 r)^(3/2:ℝ) := congrArg (fun t : ℝ => t^(3/2:ℝ)) hMax
    _=_ := Real.mul_rpow hε.le (le_max_left 0 r)

private theorem residualEdgeRatio_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (y₀ ε : ℝ) (hε : 0<ε) (support : ∀ᵐ y ∂μ,y₀≤y) :
    Integrable (residualEdgeRatio y₀ ε) μ := by
  have hM : Measurable (residualEdgeRatio y₀ ε) := by
    unfold residualEdgeRatio
    have hC : Continuous (fun y : ℝ => max 0 (1-4*(y-y₀)/ε)) := by fun_prop
    exact ((Real.continuous_rpow_const (by norm_num : (0:ℝ)≤3/2)).comp hC).measurable
  apply Integrable.of_bound hM.aestronglyMeasurable 1
  filter_upwards [support] with y hy
  let r := max 0 (1-4*(y-y₀)/ε)
  have r₀ : 0≤r := le_max_left _ _
  have r₁ : r≤1 := max_le zero_le_one (by
    have h : 0≤4*(y-y₀)/ε := by positivity [sub_nonneg.mpr hy]
    linarith)
  change ‖r^(3/2:ℝ)‖≤1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg r₀ _)]
  exact Real.rpow_le_one r₀ r₁ (by norm_num)

theorem original_guide_continuous_rigid_axial_local
    (P : Support ℝ) (δ : ℝ) (hδ : 0<δ) (hg : ∀ j∈P.levels,δ≤j.mass^2)
    (M x a b ε : ℝ) (hw : 0<guideF P 0+x) (ha : 0≤a) (hb : 0≤b)
    (hε : 0<ε) (hA : ε≤4*a) (hB : ε≤4*b) :
    let ν := (guideCDF P δ hδ hg).measure
    let μ := guideResidual P δ hδ hg
    let s := 4*(guideF P 0+x)+ε
    originalContinuousRigidAxial ν M x a b s=
      reducedContinuousAxial μ M (guideAtomWeight P) (guideF P 0) x ε := by
  intro ν μ s
  let y₀ := guideF P 0
  let R := residualEdgeRatio y₀ ε
  let hμ : IsFiniteMeasure μ := actual_guide_residual_isFinite P δ hδ hg
  have hμS := actual_guide_residual_support P δ hδ hg
  have hνS : ∀ᵐ y ∂ν,y₀≤y := by
    simp only [ae_iff,not_le]
    change ν (Iio y₀)=0
    exact guide_measure_open_below P δ hδ hg
  have hs : 0<s := by dsimp only [s]; positivity
  have hR : Integrable R μ := residualEdgeRatio_integrable μ y₀ ε hε (hμS.mono (fun _ h => h.le))
  have hpoint (y : ℝ) (hy : y₀≤y) :
      (∫ u in (0:ℝ)..a,∫ v in (0:ℝ)..b,rigidAxialLine (y+x+u+v) s)=
        (Real.sqrt s*ε^(3/2:ℝ)/12)*R y := by
    have hAy : s-4*(y+x)≤4*a := by dsimp only [s,y₀] at *; linarith only [hy,hA]
    have hBy : s-4*(y+x)≤4*b := by dsimp only [s,y₀] at *; linarith only [hy,hB]
    rw [exact_continuous_rigid_axial_rectangle s y x a b hs ha hb hAy hBy]
    have e : s-4*(y+x)=ε-4*(y-y₀) := by dsimp only [s,y₀]; ring
    rw [e,rpow_ratio_cut y₀ ε y hε]
    dsimp only [R]
    ring
  unfold originalContinuousRigidAxial
  rw [integral_congr_ae (hνS.mono hpoint),integral_const_mul]
  change (M/(8*Real.pi))*((Real.sqrt s*ε^(3/2:ℝ)/12)*(∫ y,R y ∂ν))=_
  rw [actual_guide_integral_atom_residual P δ hδ hg R hR]
  have hAtom : R y₀=1 := by
    dsimp only [R,residualEdgeRatio]
    rw [sub_self,mul_zero,zero_div,sub_zero,max_eq_right zero_le_one,Real.one_rpow]
  rw [hAtom,mul_one]
  unfold reducedContinuousAxial
  dsimp only [R,s,y₀]
  ring

theorem original_guide_continuous_rigid_axial_edge
    (P : Support ℝ) (δ : ℝ) (hδ : 0<δ) (hg : ∀ j∈P.levels,δ≤j.mass^2)
    (M x a b : ℝ) (hx : 0≤x) (ha : 0<a) (hb : 0<b) :
    let s₀ := 4*(guideF P 0+x)
    Tendsto (fun ε => originalContinuousRigidAxial (guideCDF P δ hδ hg).measure M x a b (s₀+ε)/ε^(3/2:ℝ))
      (𝓝[>] (0:ℝ)) (𝓝 (M*guideAtomWeight P*Real.sqrt s₀/(96*Real.pi))) := by
  intro s₀
  have hw := add_pos_of_pos_of_nonneg (actual_guide_bottom_positive P δ hδ hg) hx
  let μ := guideResidual P δ hδ hg
  let hμ : IsFiniteMeasure μ := actual_guide_residual_isFinite P δ hδ hg
  have h := reducedContinuousAxial_edge_coefficient μ M (guideAtomWeight P) (guideF P 0) x
    (actual_guide_residual_support P δ hδ hg)
  have hA : ∀ᶠ ε in 𝓝 (0:ℝ),ε<4*a := Iio_mem_nhds (by positivity)
  have hB : ∀ᶠ ε in 𝓝 (0:ℝ),ε<4*b := Iio_mem_nhds (by positivity)
  apply h.congr'
  filter_upwards [show ∀ᶠ ε in 𝓝[>] (0:ℝ),0<ε from self_mem_nhdsWithin,
    hA.filter_mono nhdsWithin_le_nhds,hB.filter_mono nhdsWithin_le_nhds] with ε hε h₁ h₂
  rw [original_guide_continuous_rigid_axial_local P δ hδ hg M x a b ε hw ha.le hb.le hε h₁.le h₂.le]

#print axioms original_guide_continuous_rigid_axial_local
#print axioms original_guide_continuous_rigid_axial_edge
end
end SAQG.Full.Dynamics.Fractions
