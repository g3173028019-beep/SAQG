import Causal.ActualHeightAlgebraicMeshError
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! TeX 3746–3748: quantitative L² error on the actual spectral
P² domain. The domain is defined by the exact Fourier multiplier
and is not imposed on the already verified all-state strong limit. -/
namespace SAQG.Causal
open MeasureTheory Filter Complex
open scoped Topology
noncomputable section
set_option maxHeartbeats 850000

def momentumSquareWeight (ħ k : ℝ) : ℝ := (2*Real.pi*ħ*k)^2

abbrev MomentumSquareDomain (ħ : ℝ) (f : Wave) : Prop :=
  MemLp (fun k : ℝ => (momentumSquareWeight ħ k:ℂ)*((Lp.fourierTransformₗᵢ ℝ ℂ) f) k) 2

def physicalMomentumSquare (ħ : ℝ) (f : Wave) (H : MomentumSquareDomain ħ f) : Wave :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (H.toLp (fun k => (momentumSquareWeight ħ k:ℂ)*((Lp.fourierTransformₗᵢ ℝ ℂ) f) k))

theorem phase_lipschitz_on_momentum_square (ħ t u k : ℝ) (H : 0<ħ) :
    ‖phase ħ t k-phase ħ u k‖≤(|t-u|/(2*ħ))*momentumSquareWeight ħ k := by
  have E := phase_add ħ (t-u) u k
  rw [sub_add_cancel] at E
  have F : phase ħ t k-phase ħ u k=(phase ħ (t-u) k-1)*phase ħ u k := by
    rw [E,sub_mul,one_mul]
  rw [F,norm_mul,phase_norm,mul_one]
  let θ := -(t-u)*momentumSquareWeight ħ k/(2*ħ)
  have D : phase ħ (t-u) k=Complex.exp (Complex.I*(θ:ℂ)) := by
    unfold phase θ momentumSquareWeight
    rw [mul_comm Complex.I]
  rw [D]
  have J := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=θ)
  rw [Real.norm_eq_abs] at J
  have Q : |θ|=(|t-u|/(2*ħ))*momentumSquareWeight ħ k := by
    unfold θ
    rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (show 0≤momentumSquareWeight ħ k from sq_nonneg _),abs_of_pos (by positivity : 0<2*ħ)]
    ring
  rw [Q] at J
  exact J

theorem reduced_unitary_lipschitz_on_momentum_square (ħ t u : ℝ) (H : 0<ħ)
    (f : Wave) (D : MomentumSquareDomain ħ f) :
    ‖reducedUnitary ħ t f-reducedUnitary ħ u f‖≤
      (|t-u|/(2*ħ))*‖physicalMomentumSquare ħ f D‖ := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  let g : Wave := D.toLp (fun k => (momentumSquareWeight ħ k:ℂ)*(F f) k)
  change ‖F.symm (fourierStep ħ t (F f))-F.symm (fourierStep ħ u (F f))‖≤
    (|t-u|/(2*ħ))*‖F.symm g‖
  rw [← map_sub,F.symm.norm_map,F.symm.norm_map]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have A : ∀ᵐ k : ℝ ∂volume, g k=(momentumSquareWeight ħ k:ℂ)*(F f) k := D.coeFn_toLp
  filter_upwards [Lp.coeFn_sub (fourierStep ħ t (F f)) (fourierStep ħ u (F f)),
    fourierStep_ae ħ t (F f),fourierStep_ae ħ u (F f),A] with k h ht hu hg
  rw [h]
  change ‖fourierStep ħ t (F f) k-fourierStep ħ u (F f) k‖≤ (|t-u|/(2*ħ))*‖g k‖
  rw [ht,hu,← sub_mul,hg,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0≤momentumSquareWeight ħ k from sq_nonneg _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (phase_lipschitz_on_momentum_square ħ t u k H) (norm_nonneg _)

namespace FacetTransport

theorem actual_height_refinement_norm_mesh_squared (ħ c : ℝ) (H : 0<ħ) (hc : 0<c)
    (a : RegisteredOpenHinge→ℝ)
    {b : Bool} {x y δ : ℝ} (X : 1≤x) (Y : y≤3) (P : ActualPositiveHeightPath b x y)
    (mesh : P.toTimePartition.fine δ) (f : Wave) (D : MomentumSquareDomain ħ f) :
    let C := actualRefinementClockCoeff c hc
    let E := (sourceReferenceEquatorRat:ℝ)
    let Z := (sourceReferencePolesRat:ℝ)
    ‖P.reducedTransfer ħ c a f-reducedUnitary ħ (refinedInterval C heightMetricA E Z x y) f‖≤
      (refinementDividedDefectBound C heightMetricA E Z*(y-x)*δ^2/3)/(2*ħ)*
        ‖physicalMomentumSquare ħ f D‖ := by
  let C := actualRefinementClockCoeff c hc
  let E := (sourceReferenceEquatorRat:ℝ)
  let Z := (sourceReferencePolesRat:ℝ)
  let T := refinedInterval C heightMetricA E Z x y
  let t := P.measuredTotal c a
  let M := refinementDividedDefectBound C heightMetricA E Z
  have J : 0≤T-t ∧ T-t≤M*(y-x)*δ^2/3 := actual_height_refinement_algebraic_mesh_squared c hc a X Y P mesh
  change ‖P.reducedTransfer ħ c a f-reducedUnitary ħ T f‖≤
    (M*(y-x)*δ^2/3)/(2*ħ)*‖physicalMomentumSquare ħ f D‖
  rw [actual_path_reduced_is_measured_total]
  calc
    _ ≤ (|t-T|/(2*ħ))*‖physicalMomentumSquare ħ f D‖ :=
      reduced_unitary_lipschitz_on_momentum_square ħ t T H f D
    _ ≤ _ := by
      rw [abs_sub_comm,abs_of_nonneg J.1]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right J.2 (by positivity)) (norm_nonneg _)

#print axioms SAQG.Causal.phase_lipschitz_on_momentum_square
#print axioms SAQG.Causal.reduced_unitary_lipschitz_on_momentum_square
#print axioms actual_height_refinement_norm_mesh_squared
end FacetTransport
end
end SAQG.Causal
