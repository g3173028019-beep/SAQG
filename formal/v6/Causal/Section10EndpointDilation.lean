import Foundation.EndpointGeometry
import Foundation.LogPolar
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! §10.1–3 original ordered endpoint determinant, actual finite
Heisenberg dilation on its polynomial core, and the true planar
half-density's local radial charge. -/
open MeasureTheory
namespace SAQG.Causal.Section10
open SAQG.Foundation.EndpointGeometry
open SAQG.Foundation.LogPolar
set_option autoImplicit false
noncomputable section

abbrev QCoeffs := Coeff ℂ

def epQ₁ (d : ℝ) (f : QCoeffs) (n m : ℕ) : ℂ := (d:ℂ)⁻¹*x₁ f n m
def epQ₂ (d : ℝ) (f : QCoeffs) (n m : ℕ) : ℂ := (d:ℂ)⁻¹*x₂ f n m
def epP₁ (d : ℝ) (f : QCoeffs) : QCoeffs := momentum₁ (Complex.I*(d:ℂ)) f
def epP₂ (d : ℝ) (f : QCoeffs) : QCoeffs := momentum₂ (Complex.I*(d:ℂ)) f

def actualEndpointK (d : ℝ) (f : QCoeffs) (n m : ℕ) : ℂ :=
  (epQ₁ d (epP₁ d f) n m+epP₁ d (epQ₁ d f) n m+
    epQ₂ d (epP₂ d f) n m+epP₂ d (epQ₂ d f) n m)/4

theorem original_endpoint_K_is_ordered_euler (d : ℝ) (hd : d≠0) (f : QCoeffs) (n m : ℕ) :
    actualEndpointK d f n m = (-Complex.I/2)*eulerPlusOne f n m := by
  have D : (d:ℂ)≠0 := by exact_mod_cast hd
  cases n <;> cases m <;>
    (simp only [actualEndpointK, epQ₁,epQ₂,epP₁,epP₂,momentum₁,momentum₂,x₁,x₂,
      partial₁,partial₂,eulerPlusOne, ofN]
     field_simp; ring)

theorem original_endpoint_directed_determinant_and_face_charge
    (θ d a ħ : ℝ) (hd : d≠0) (ht : θ≠0) (ha : a≠0) (f : QCoeffs) (n m : ℕ) :
    let L := orientedOverlap (Complex.I*(θ:ℂ)/2) f n m
    let A := -((a/θ:ℝ):ℂ)*L
    let K := actualEndpointK d f n m
    L = -2*(θ:ℂ)*K ∧ (ħ:ℂ)*K = 2*((ħ/(4*a):ℝ):ℂ)*A := by
  dsimp only
  rw [original_endpoint_K_is_ordered_euler d hd,ordered_overlap]
  constructor
  · ring
  · have T : (θ:ℂ)≠0 := by exact_mod_cast ht
    have A : (a:ℂ)≠0 := by exact_mod_cast ha
    push_cast
    field_simp
    ring

def endpointBoostFactor (β : ℝ) (n m : ℕ) : ℂ :=
  Complex.exp (((β:ℂ)/2)*((n:ℂ)+(m:ℂ)+1))

def endpointBoost (β : ℝ) (f : QCoeffs) (n m : ℕ) : ℂ :=
  endpointBoostFactor β n m * f n m

private theorem endpointBoost_succ_left (β : ℝ) (n m : ℕ) :
    endpointBoostFactor β (n+1) m = Complex.exp ((β:ℂ)/2) * endpointBoostFactor β n m := by
  unfold endpointBoostFactor
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem endpointBoost_succ_right (β : ℝ) (n m : ℕ) :
    endpointBoostFactor β n (m+1) = Complex.exp ((β:ℂ)/2) * endpointBoostFactor β n m := by
  unfold endpointBoostFactor
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem actual_endpoint_Boost_action_on_QP
    (β d : ℝ) (f : QCoeffs) (n m : ℕ) :
    endpointBoost β (epQ₁ d f) n m = Complex.exp ((β:ℂ)/2)*epQ₁ d (endpointBoost β f) n m ∧
    endpointBoost β (epQ₂ d f) n m = Complex.exp ((β:ℂ)/2)*epQ₂ d (endpointBoost β f) n m ∧
    endpointBoost β (epP₁ d f) n m = Complex.exp (-(β:ℂ)/2)*epP₁ d (endpointBoost β f) n m ∧
    endpointBoost β (epP₂ d f) n m = Complex.exp (-(β:ℂ)/2)*epP₂ d (endpointBoost β f) n m := by
  refine ⟨?_,?_,?_,?_⟩
  · cases n with
    | zero => simp [endpointBoost,epQ₁,x₁]
    | succ k => simp only [endpointBoost,epQ₁,x₁,endpointBoost_succ_left]; ring
  · cases m with
    | zero => simp [endpointBoost,epQ₂,x₂]
    | succ k => simp only [endpointBoost,epQ₂,x₂,endpointBoost_succ_right]; ring
  · have E : Complex.exp (-(β:ℂ)/2)*Complex.exp ((β:ℂ)/2)=1 := by
      rw [← Complex.exp_add, show -(β:ℂ)/2+(β:ℂ)/2=0 by ring, Complex.exp_zero]
    simp only [endpointBoost,epP₁,momentum₁,partial₁,endpointBoost_succ_left]
    set w := endpointBoostFactor β n m
    set F := f (n+1) m
    calc
      _ = (Complex.exp (-(β:ℂ)/2)*Complex.exp ((β:ℂ)/2)) *
          (w * (-(Complex.I * (d:ℂ)) * ((ofN n + 1)*F))) := by rw [E,one_mul]
      _ = _ := by ring
  · have E : Complex.exp (-(β:ℂ)/2)*Complex.exp ((β:ℂ)/2)=1 := by
      rw [← Complex.exp_add, show -(β:ℂ)/2+(β:ℂ)/2=0 by ring, Complex.exp_zero]
    simp only [endpointBoost,epP₂,momentum₂,partial₂,endpointBoost_succ_right]
    set w := endpointBoostFactor β n m
    set F := f n (m+1)
    calc
      _ = (Complex.exp (-(β:ℂ)/2)*Complex.exp ((β:ℂ)/2)) *
          (w * (-(Complex.I * (d:ℂ)) * ((ofN m + 1)*F))) := by rw [E,one_mul]
      _ = _ := by ring

/-- The actual finite two-dimensional dilation is translated by β/2 in
the log radius with the angular coordinate unchanged. -/
theorem original_actual_Hilbert_radial_half_boost
    (ψ : ℝ×ℝ → ℂ) (β ell φ : ℝ) :
    halfDensity (planarDil (β/2) ψ) (ell,φ) =
      halfDensity ψ (ell+β/2,φ) :=
  halfDensity_intertwines ψ (β/2) (ell,φ)

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.original_endpoint_K_is_ordered_euler
#print axioms SAQG.Causal.Section10.original_endpoint_directed_determinant_and_face_charge
#print axioms SAQG.Causal.Section10.actual_endpoint_Boost_action_on_QP
#print axioms SAQG.Causal.Section10.original_actual_Hilbert_radial_half_boost
#print axioms SAQG.Foundation.EndpointGeometry.positive_end_bracket
#print axioms SAQG.Foundation.EndpointGeometry.negative_end_bracket
#print axioms SAQG.Foundation.EndpointGeometry.opposite_end_cross
#print axioms SAQG.Foundation.LogPolar.logPolarUnitary
