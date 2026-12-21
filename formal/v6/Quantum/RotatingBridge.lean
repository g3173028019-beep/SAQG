import Quantum.RotatingGuide
import Quantum.RotatingBubble

/-! Verify that one actual ordered summand of the finite Hessian maps
to each continuum response, with the same signed masses and amplitude. This
is an identity of the corresponding kernel integrals, not a regulator limit. -/

open MeasureTheory
noncomputable section
namespace SAQG.Quantum.RotatingBridge
open SAQG.Full.Dynamics SAQG.Quantum.RotatingGuide SAQG.Quantum.RotatingBubble

def twoFrequencies (k : ℝ×ℝ) (p : ℝ) (l : Fin 2) : ℝ × ℝ :=
  if l = 0 then k else (k.1+p,k.2)

def twoMasses (d e : ℝ) (l : Fin 2) : ℝ := if l = 0 then e else d

def finitePairWeight (d e A p : ℝ) (k : ℝ×ℝ) : ℂ :=
  pairWeight (twoFrequencies k p) (twoMasses d e) (fun _ _ => A) (fun _ _ => (1:ℂ))
    ((0:Fin 2),(0:Fin 2)) ((1:Fin 2),(1:Fin 2))

def finitePairP2 (p : ℝ) (k : ℝ×ℝ) : ℝ :=
  pairP2 (twoFrequencies k p) ((0:Fin 2),(0:Fin 2)) ((1:Fin 2),(1:Fin 2))

def scalarSummand (d e A p : ℝ) (k : ℝ×ℝ) : ℝ :=
  (finitePairWeight d e A p k * (Complex.ofReal
    (twoMasses d e 0+twoMasses d e 1))^2).re

def majoranaSummand (d e A p : ℝ) (k : ℝ×ℝ) : ℝ :=
  (finitePairWeight d e A p k * Complex.ofReal
    (2*((twoMasses d e 0+twoMasses d e 1)^2+finitePairP2 p k))).re

theorem finitePairWeight_eq (d e A p : ℝ) (k : ℝ×ℝ) :
    finitePairWeight d e A p k =
      Complex.ofReal (A^2*barePair |e| |d| p k) := by
  simp [finitePairWeight,RotatingGuide.pairWeight,twoFrequencies,twoMasses,freeInv,barePair,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow] <;> ring

theorem finitePairP2_eq (p : ℝ) (k : ℝ×ℝ) : finitePairP2 p k = p^2 := by
  simp [finitePairP2,pairP2,twoFrequencies]

theorem scalarSummand_eq (d e A p : ℝ) (k : ℝ×ℝ) :
    scalarSummand d e A p k = ((d+e)*A)^2*barePair |e| |d| p k := by
  rw [scalarSummand,finitePairWeight_eq,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  simp [twoMasses] <;> ring

theorem majoranaSummand_eq (d e A p : ℝ) (k : ℝ×ℝ) :
    majoranaSummand d e A p k = (2*A^2*((d+e)^2+p^2))*barePair |e| |d| p k := by
  rw [majoranaSummand,finitePairWeight_eq,finitePairP2_eq,← Complex.ofReal_mul,Complex.ofReal_re]
  simp [twoMasses] <;> ring

theorem scalar_hessian_pair_continuum (hbar d e A p : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    -hbar/2*((∫ k, scalarSummand d e A p k)/(2*Real.pi)^2) =
      scalarPairResponse hbar d e A (p^2) := by
  simp_rw [scalarSummand_eq]
  rw [integral_const_mul]
  conv_lhs => rw [mul_div_assoc,plane_pair_bubble d e p hd he]
  unfold scalarPairResponse
  field_simp [Real.pi_ne_zero] <;> ring

theorem majorana_hessian_pair_continuum (hbar d e A p : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    hbar/4*((∫ k, majoranaSummand d e A p k)/(2*Real.pi)^2) =
      majoranaPairResponse hbar d e A (p^2) := by
  simp_rw [majoranaSummand_eq]
  rw [integral_const_mul]
  conv_lhs => rw [mul_div_assoc,plane_pair_bubble d e p hd he]
  unfold majoranaPairResponse
  field_simp [Real.pi_ne_zero] <;> ring

#print axioms scalar_hessian_pair_continuum
#print axioms majorana_hessian_pair_continuum
end SAQG.Quantum.RotatingBridge
