import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Original §35 lines 9222–9246. The open incident bright mode and the
record are the two active modes of the original rank-one pencil. This
source-normalized retarded response treats both orientations with the
same real bare matrix, without declaring an asymptotic wave operator. -/
namespace SAQG.Release.Section35Stationary
open Complex Matrix
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

def bare (u c : ℝ) : Two := !![(u:ℂ),(c:ℂ);(c:ℂ),0]
def free (V W : ℂ) : Two := !![V,0;0,W]
def recordReduced (u c : ℝ) (W : ℂ) : ℂ := u-(c:ℂ)^2*W
def denom (u c : ℝ) (V W : ℂ) : ℂ := 1 + recordReduced u c W*V
def transition (u c : ℝ) (V W : ℂ) : Two :=
  !![recordReduced u c W/denom u c V W,(c:ℂ)/denom u c V W;
     (c:ℂ)/denom u c V W,-(c:ℂ)^2*V/denom u c V W]

theorem actual_two_orientation_transition (u c : ℝ) (V W : ℂ)
    (hd : denom u c V W ≠ 0) :
    (1+bare u c*free V W)*transition u c V W=bare u c ∧
    (∀ Q : Two, (1+bare u c*free V W)*Q=bare u c → Q=transition u c V W) := by
  let A := 1+bare u c*free V W
  have hA : A = !![1+(u:ℂ)*V,(c:ℂ)*W;(c:ℂ)*V,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,bare,free,Matrix.add_apply]
  have hdet : A.det = denom u c V W := by
    rw [hA,Matrix.det_fin_two_of]
    unfold denom recordReduced
    ring
  have h : A*transition u c V W=bare u c := by
    rw [hA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transition,bare,Matrix.mul_apply,Fin.sum_univ_two] <;>
      field_simp [hd] <;> simp [denom,recordReduced] <;> ring_nf
    all_goals simp
  refine ⟨h,fun Q hQ => ?_⟩
  have hU : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.mpr (hdet ▸ hd))
  exact hU.mul_left_cancel (hQ.trans h.symm)

def fluxCross (u c : ℝ) (V W : ℂ) : ℂ :=
  -2*Complex.I*(Real.sqrt V.im : ℂ)*(Real.sqrt W.im : ℂ)*
    ((c:ℂ)/denom u c V W)

def scattering (u c : ℝ) (V W : ℂ) : Two :=
  let D := !![(Real.sqrt V.im : ℂ),0;0,(Real.sqrt W.im : ℂ)]
  1-(2*Complex.I) • (D*transition u c V W*D)

theorem actual_same_pencil_flux_reverse (u c : ℝ) (V W : ℂ)
    (hV : 0≤V.im) (hW : 0≤W.im) :
    let T := recordReduced u c W
    let S := scattering u c V W
    S 0 1 = fluxCross u c V W ∧ S 1 0 = fluxCross u c V W ∧
      Complex.normSq (S 1 0) = 4*(-T.im)*V.im/Complex.normSq (1+T*V) := by
  intro T S
  have h01 : S 0 1 = fluxCross u c V W := by
    simp [S,scattering,fluxCross,transition,Matrix.sub_apply]; ring
  have h10 : S 1 0 = fluxCross u c V W := by
    simp [S,scattering,fluxCross,transition,Matrix.sub_apply]; ring
  refine ⟨h01,h10,?_⟩
  rw [h10,fluxCross]
  have hT : -T.im=c^2*W.im := by
    simp [T,recordReduced,pow_two,Complex.mul_im]
  simp only [Complex.normSq_mul,Complex.normSq_I,Complex.normSq_div,
    Complex.normSq_ofReal,Complex.normSq_neg,Complex.normSq_ofNat,mul_one,
    hT]
  rw [Real.mul_self_sqrt hV,Real.mul_self_sqrt hW]
  rw [←pow_two c]
  rw [show denom u c V W = 1+T*V from rfl]
  ring

theorem actual_split_incident_reverse_probability
    (u c : ℝ) (V W : ℂ) (wa wb : ℝ)
    (ha : 0≤wa) (hab : 0<wa+wb) (hW : 0≤W.im)
    (hV : V.im=Real.pi*(wa+wb)) :
    let S := scattering u c V W
    let T := recordReduced u c W
    let ampFrom := (Real.sqrt (wa/(wa+wb)) : ℂ)*S 1 0
    let ampTo := (Real.sqrt (wa/(wa+wb)) : ℂ)*S 0 1
    ampFrom=ampTo ∧ Complex.normSq ampTo =
      4*(-T.im)*(Real.pi*wa)/Complex.normSq (1+T*V) := by
  intro S T a b
  obtain ⟨h01,h10,hN⟩ := actual_same_pencil_flux_reverse u c V W
    (by rw [hV]; positivity) hW
  have hs : S 1 0=S 0 1 := h10.trans h01.symm
  have hb : b = (Real.sqrt (wa/(wa+wb)) : ℂ)*S 1 0 := by simp only [b,hs]
  refine ⟨by simp only [a,b,hs],?_⟩
  rw [hb,Complex.normSq_mul,Complex.normSq_ofReal,Real.mul_self_sqrt (div_nonneg ha hab.le)]
  change Complex.normSq (S 1 0) =
    4*(-T.im)*V.im/Complex.normSq (1+T*V) at hN
  rw [hN,hV]
  field_simp [hab.ne']

#print axioms actual_two_orientation_transition
#print axioms actual_same_pencil_flux_reverse
#print axioms actual_split_incident_reverse_probability
end
end SAQG.Release.Section35Stationary
