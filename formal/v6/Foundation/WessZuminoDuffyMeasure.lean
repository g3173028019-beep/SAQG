import Foundation.WessZuminoDuffyJacobian
import Mathlib.MeasureTheory.Function.Jacobian

/-! Actual real Lebesgue/Bochner comparison between the Duffy cube
and affine simplex, retaining the positive Jacobian. Degenerate
faces are excluded only via an exact measure-zero argument. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
open Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ENNReal NNReal
namespace SAQG.Foundation.WessZumino

def wzClosedSimplex3 : Set Real3 :=
  {y | (∀ i, 0 ≤ y i) ∧ y 0+y 1+y 2 ≤ 1}

def wzSimplexTopAffine (x : Duffy2) : Real3 := ![x 0,x 1,1-x 0-x 1]

theorem wzSimplexTopAffine_differentiable : Differentiable ℝ wzSimplexTopAffine := by
  have h (i : Fin 2) : Differentiable ℝ (fun x : Duffy2 => x i) :=
    (ContinuousLinearMap.proj i : Duffy2 →L[ℝ] ℝ).differentiable
  apply differentiable_pi.2
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact ((differentiable_const (1:ℝ)).sub (h 0)).sub (h 1)

theorem wzSimplexTopAffine_volume_zero : volume (Set.range wzSimplexTopAffine) = 0 := by
  have hd : dimH (Set.range wzSimplexTopAffine) ≤ (2:ℝ≥0∞) := by
    simpa using wzSimplexTopAffine_differentiable.dimH_range_le
  have h3 : dimH (Set.range wzSimplexTopAffine) < ((3 : ℕ) : ℝ≥0∞) :=
    hd.trans_lt (by norm_num)
  have he : (Measure.hausdorffMeasure (3:ℝ) : Measure Real3) = volume := by
    simpa using (hausdorffMeasure_pi_real (ι := Fin 3))
  rw [← he]
  exact hausdorffMeasure_of_dimH_lt (d := (3:ℝ≥0)) (by simpa using h3)

theorem wzOpenSimplex3_ae_eq_closed : wzOpenSimplex3 =ᵐ[volume] wzClosedSimplex3 := by
  let bad : Set Real3 := (⋃ i : Fin 3, {x : Real3 | x i = 0}) ∪ Set.range wzSimplexTopAffine
  have hH (i : Fin 3) : volume {x : Real3 | x i = 0} = 0 := by
    simpa [volume_pi] using
      (Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i (0:ℝ))
  have hb : volume bad = 0 :=
    measure_union_null (measure_iUnion_null hH) wzSimplexTopAffine_volume_zero
  filter_upwards [compl_mem_ae_iff.2 hb] with x hx
  constructor
  · intro h
    exact ⟨fun i => (h.1 i).le,h.2.le⟩
  · intro h
    have hn : x ∉ bad := hx
    constructor
    · intro i
      refine lt_of_le_of_ne (h.1 i) ?_
      intro h0
      exact hn (Or.inl (Set.mem_iUnion_of_mem i h0.symm))
    · refine lt_of_le_of_ne h.2 ?_
      intro he
      apply hn
      right
      refine ⟨![x 0,x 1],?_⟩
      funext i
      fin_cases i
      · rfl
      · rfl
      · change 1-x 0-x 1 = x 2
        linarith

theorem wzOpenSimplex3_isOpen : IsOpen wzOpenSimplex3 := by
  have h0 : IsOpen {x : Real3 | ∀ i, 0 < x i} := by
    rw [show {x : Real3 | ∀ i, 0 < x i} = ⋂ i : Fin 3, {x : Real3 | 0 < x i} by ext x; simp]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  have h1 : IsOpen {x : Real3 | x 0+x 1+x 2<1} :=
    isOpen_lt (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)) continuous_const
  exact h0.inter h1

theorem wzOpenCube3_isOpen : IsOpen wzOpenCube3 := by
  rw [show wzOpenCube3 = ⋂ i : Fin 3, {x : Real3 | x i ∈ Ioo (0:ℝ) 1} by ext x; simp [wzOpenCube3]]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))

theorem wzOpenCube3_ae_eq_closed : wzOpenCube3 =ᵐ[volume] Icc (0 : Real3) 1 := by
  have hx : wzOpenCube3 = (Set.univ : Set (Fin 3)).pi (fun _ => Ioo (0:ℝ) 1) := by
    ext x
    simp [wzOpenCube3]
  rw [hx,volume_pi]
  exact Measure.univ_pi_Ioo_ae_eq_Icc

theorem wzDuffy_integral_changeVariables (f : Real3 → ℂ) :
    (∫ y in wzClosedSimplex3, f y) =
      ∫ x in Icc (0 : Real3) 1, ((1-x 0)^2*(1-x 1)) • f (wzDuffyCartesian x) := by
  calc
    _ = ∫ y in wzOpenSimplex3, f y := setIntegral_congr_set wzOpenSimplex3_ae_eq_closed.symm
    _ = ∫ y in wzDuffyCartesian '' wzOpenCube3, f y := by rw [wzDuffyCartesian_open_image]
    _ = ∫ x in wzOpenCube3, |(wzDuffyJacobianCLM x).det| • f (wzDuffyCartesian x) :=
      integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) wzOpenCube3_isOpen.measurableSet
        (fun x _ => (wzDuffyCartesian_hasFDerivAt x).hasFDerivWithinAt)
        wzDuffyCartesian_open_injective f
    _ = ∫ x in wzOpenCube3, ((1-x 0)^2*(1-x 1)) • f (wzDuffyCartesian x) := by
      apply setIntegral_congr_fun wzOpenCube3_isOpen.measurableSet
      intro x hx
      change |(wzDuffyJacobianCLM x).det| • f (wzDuffyCartesian x) =
        ((1-x 0)^2*(1-x 1)) • f (wzDuffyCartesian x)
      rw [abs_of_nonneg (wzDuffyJacobian_pos x hx).le,wzDuffyJacobian_det x]
    _ = _ := setIntegral_congr_set wzOpenCube3_ae_eq_closed

end SAQG.Foundation.WessZumino
