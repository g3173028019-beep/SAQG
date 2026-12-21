import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! §10, true integrated product collar, affine tetrahedral cofactor closure,
the per-face moment under a simultaneous frame shift, and fixed-area
normalization. The Lorentz continuation is the manuscript's physical input. -/
open Matrix Set MeasureTheory
open scoped Matrix
namespace SAQG.Causal.Section10
set_option autoImplicit false
noncomputable section

def collarDeficit (α : ℝ) : ℝ := 2*Real.pi*(1-α)
def collarScalar (f : ℝ → ℝ) (r : ℝ) : ℝ := -2*deriv (deriv f) r / f r
def collarAction (F A R : ℝ) (f : ℝ → ℝ) : ℝ :=
  F * (2*Real.pi*A * (∫ r in (0:ℝ)..R, collarScalar f r * f r))

theorem original_product_collar_curvature_integral
    (A R α : ℝ) (f : ℝ → ℝ) (hR : 0<R) (hf : ContDiff ℝ 2 f)
    (hp : ∀ r∈Ioc 0 R, 0<f r) (hin : deriv f 0=1) (hout : deriv f R=α) :
    2*Real.pi*A * (∫ r in (0:ℝ)..R, collarScalar f r * f r) =
      4*Real.pi*(1-α)*A := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv' (n:=1)
  have hc : Continuous (deriv (deriv f)) := hd.continuous_deriv (by norm_num)
  have H : (∫ r in (0:ℝ)..R, collarScalar f r * f r) =
      ∫ r in (0:ℝ)..R, -2 * deriv (deriv f) r := by
    rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    unfold collarScalar
    exact div_mul_cancel₀ _ (hp r hr).ne'
  rw [H, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub
      (fun r _ => hd.differentiable (by norm_num) r) (hc.intervalIntegrable _ _), hin, hout]
  ring

/-- For any literal area/volume-matched family with the same F,A and
deficit parameter d, the measured action has the 2FA slope. -/
theorem original_product_collar_measures_charge
    (F A R d : ℝ) (f : ℝ → ℝ → ℝ) (hR : 0<R)
    (hf : ∀ x, ContDiff ℝ 2 (f x)) (hp : ∀ x r, r∈Ioc 0 R → 0<f x r)
    (hin : ∀ x, deriv (f x) 0=1)
    (hout : ∀ x, collarDeficit (deriv (f x) R)=x) :
    HasDerivAt (fun x => collarAction F A R (f x)) (2*F*A) d := by
  have H : ∀ x, collarAction F A R (f x) = (2*F*A)*x := by
    intro x
    rw [collarAction, original_product_collar_curvature_integral A R (deriv (f x) R)
      (f x) hR (hf x) (hp x) (hin x) rfl]
    calc
      _ = (2*F*A)*collarDeficit (deriv (f x) R) := by
        unfold collarDeficit
        ring
      _ = _ := by rw [hout x]
  have D := ((hasDerivAt_id d).const_mul (2*F*A))
  change HasDerivAt (fun x : ℝ => (2*F*A)*x) ((2*F*A)*1) d at D
  have D' : HasDerivAt (fun x => collarAction F A R (f x)) ((2*F*A)*1) d :=
    D.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun x => H x))
  simpa only [mul_one] using D' 

/-- The exact density shift at fixed area across a finite list of charge
eigenvalues. This only concerns normalized weights, not Euclidean charge. -/
def fixedAreaModularWeight (ħ A c J : ℝ) := Real.exp (-2*Real.pi*(J+c*A)/ħ)

theorem original_fixed_area_modular_shift_invisible {ι : Type*} [Fintype ι] [Nonempty ι]
    (J : ι → ℝ) (ħ A c : ℝ) (i : ι) :
    fixedAreaModularWeight ħ A c (J i)/(∑ j, fixedAreaModularWeight ħ A c (J j)) =
      fixedAreaModularWeight ħ A 0 (J i)/(∑ j, fixedAreaModularWeight ħ A 0 (J j)) := by
  let b := Real.exp (-2*Real.pi*(c*A)/ħ)
  have he (j : ι) : fixedAreaModularWeight ħ A c (J j) =
      b*fixedAreaModularWeight ħ A 0 (J j) := by
    unfold fixedAreaModularWeight b
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

abbrev Spatial := Fin 3 → ℝ
abbrev Triad := Matrix (Fin 3) (Fin 3) ℝ

/-- The adjacent faces at the base vertex have outward conormals obtained
from the inverse affine registration, with the 1/2 area factor of the
reference triangle. The opposite face is the image of the reference face
with outward vector (1,1,1)/2. -/
def incidentFaceCofactors (E : Triad) : Triad :=
  (-(|E.det|/E.det)/2) • E.adjugateᵀ

def oppositeFaceCofactor (E : Triad) : Spatial := -(incidentFaceCofactors E *ᵥ fun _ => 1)

def faceCofactor (E : Triad) : Option (Fin 3) → Spatial
  | none => oppositeFaceCofactor E
  | some j => fun a => incidentFaceCofactors E a j

theorem original_affine_outward_area_vectors (E : Triad) (hE : E.det ≠ 0) :
    Eᵀ * incidentFaceCofactors E = (-|E.det|/2) • (1 : Triad) ∧
    Eᵀ *ᵥ oppositeFaceCofactor E = fun _ => |E.det|/2 := by
  have W : Eᵀ * incidentFaceCofactors E = (-|E.det|/2) • (1 : Triad) := by
    rw [incidentFaceCofactors, Matrix.mul_smul, ← Matrix.transpose_mul, Matrix.adjugate_mul,
      Matrix.transpose_smul, Matrix.transpose_one, smul_smul]
    congr 1
    field_simp
  refine ⟨W,?_⟩
  rw [oppositeFaceCofactor, Matrix.mulVec_neg, Matrix.mulVec_mulVec, W, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  funext a
  simp [Pi.smul_apply, neg_div]

theorem original_affine_tetra_cofactors_close (E : Triad) :
    (∑ f : Option (Fin 3), faceCofactor E f)=0 := by
  funext a
  simp [Fintype.sum_option, faceCofactor, oppositeFaceCofactor, Finset.sum_apply,
    Matrix.mulVec, dotProduct]

theorem original_affine_tetra_cell_gauge_leaves_common_mismatch
    (E : Triad) (hE : E.det ≠ 0) (x : Option (Fin 3) → ℝ) :
    (∑ f, x f • faceCofactor E f) = 0 ↔ ∀ j : Fin 3, x (some j)=x none := by
  have C := (original_affine_outward_area_vectors E hE).1
  have H : ∑ f, x f • faceCofactor E f =
      incidentFaceCofactors E *ᵥ (fun j => x (some j)-x none) := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_option,
      faceCofactor, oppositeFaceCofactor, Pi.neg_apply, Matrix.mulVec, dotProduct, mul_one]
    rw [mul_neg, Finset.mul_sum]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    simp_rw [mul_comm (x none), mul_comm (x (some _))]
    abel
  rw [H]
  constructor
  · intro h j
    have h0 := congrFun (congrArg (fun v => Eᵀ *ᵥ v) h) j
    rw [Matrix.mulVec_mulVec, C, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp h0).resolve_left
      (div_ne_zero (neg_ne_zero.mpr (abs_ne_zero.mpr hE)) (by norm_num))
  · intro h
    simp_rw [h, sub_self]
    exact Matrix.mulVec_zero _

/-- Contraction of the two field-space 2-forms with the same unit boost.
The third term is the measured support moment, not fitted by a mean. -/
def seamContraction (δJ₄ δJB δJe : ℝ) : ℝ := -δJ₄+δJB-δJe

theorem original_seam_common_boost_moment (δJ₄ δJB δJe : ℝ) :
    seamContraction δJ₄ δJB δJe = -(δJ₄-δJB+δJe) := by
  unfold seamContraction
  ring

theorem original_variable_face_mismatch_forces_equal_coefficients
    (F₄ FB dA : ℝ) (hA : dA ≠ 0) :
    seamContraction (2*F₄*dA) (2*FB*dA) 0=0 ↔ F₄=FB := by
  rw [original_seam_common_boost_moment, add_zero, neg_eq_zero, sub_eq_zero]
  constructor
  · intro h
    apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
    exact mul_right_cancel₀ hA h
  · intro h
    rw [h]

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.original_product_collar_curvature_integral
#print axioms SAQG.Causal.Section10.original_product_collar_measures_charge
#print axioms SAQG.Causal.Section10.original_fixed_area_modular_shift_invisible
#print axioms SAQG.Causal.Section10.original_affine_outward_area_vectors
#print axioms SAQG.Causal.Section10.original_affine_tetra_cofactors_close
#print axioms SAQG.Causal.Section10.original_affine_tetra_cell_gauge_leaves_common_mismatch
#print axioms SAQG.Causal.Section10.original_seam_common_boost_moment
#print axioms SAQG.Causal.Section10.original_variable_face_mismatch_forces_equal_coefficients
