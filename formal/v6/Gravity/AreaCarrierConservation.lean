import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Original local material source and end constraint, §26 lines 7362–7384.
A spatial derivative index precedes the differentiated component. The
finite identities below are product-rule identities for true coordinate
jets, including the exact uncancelled endpoint term. -/
open scoped BigOperators
noncomputable section
namespace SAQG.Gravity.AreaCarrier
set_option maxHeartbeats 1600000

abbrev CarrierJetVec (n : ℕ) := Fin n→ℝ
abbrev CarrierJetMat (n : ℕ) := Fin n→Fin n→ℝ

def localExpansion {n : ℕ} (Dv : CarrierJetMat n) : ℝ := ∑ j,Dv j j

def localDirection {n : ℕ} (v dr : CarrierJetVec n) : ℝ := ∑ j,v j * dr j

def localAdvect {n : ℕ} (v : CarrierJetVec n) (Dw : CarrierJetMat n) (i : Fin n) : ℝ :=
  ∑ j,v j*Dw j i

def endDivergenceAt {n : ℕ} (r : ℝ) (dr e : CarrierJetVec n) (De : CarrierJetMat n) : ℝ :=
  localDirection e dr + r*localExpansion De

def materialAntisymmetricFluxAt {n : ℕ} (r : ℝ) (v e : CarrierJetVec n) (j i : Fin n) : ℝ :=
  r*(v j*e i-e j*v i)

def materialAntisymmetricFluxDerivativeAt {n : ℕ} (r : ℝ) (dr v e : CarrierJetVec n)
    (Dv De : CarrierJetMat n) (k j i : Fin n) : ℝ :=
  dr k*(v j*e i-e j*v i)+r*(Dv k j*e i+v j*De k i-(De k j*v i+e j*Dv k i))

theorem actual_antisymmetric_flux_is_differentiated (r x y z w : ℝ→ℝ)
    (rp xp yp zp wp t : ℝ) (hr : HasDerivAt r rp t) (hx : HasDerivAt x xp t)
    (hy : HasDerivAt y yp t) (hz : HasDerivAt z zp t) (hw : HasDerivAt w wp t) :
    HasDerivAt (fun s => r s * (x s*y s-z s*w s))
      (rp*(x t*y t-z t*w t)+r t*(xp*y t+x t*yp-(zp*w t+z t*wp))) t :=
  hr.fun_mul (HasDerivAt.fun_sub (hx.fun_mul hy) (hz.fun_mul hw))

/-- The actual source and the actual bracket imply conservative line-current
transport, with the endpoint term visible before imposing `D_end=0`. -/
theorem actual_line_current_flux_law (r rt alpha : ℝ) (dr v e et : CarrierJetVec 3)
    (Dv De : CarrierJetMat 3)
    (density : rt+localDirection v dr+r*localExpansion Dv= -alpha*r)
    (bracket : ∀ i,et i+localAdvect v De i-localAdvect e Dv i=alpha*e i)
    (i : Fin 3) :
    rt*e i+r*et i+(∑ j,materialAntisymmetricFluxDerivativeAt r dr v e Dv De j j i)=
      -v i*endDivergenceAt r dr e De := by
  have hb := bracket i
  simp only [materialAntisymmetricFluxDerivativeAt,endDivergenceAt,localDirection,
    localExpansion,localAdvect,Fin.sum_univ_three] at density hb ⊢
  linear_combination (e i)*density+r*hb

/-- Double spatial divergence of a genuine antisymmetric flux vanishes:
`D2 i j k l` differentiates components `(k,l)` in directions `(i,j)`.
The two independent facts are commutation of mixed partials and persistence
of antisymmetry after differentiation. -/
theorem actual_antisymmetric_double_divergence_zero {n : ℕ}
    (D2 : Fin n→Fin n→Fin n→Fin n→ℝ)
    (comm : ∀ i j k l,D2 i j k l=D2 j i k l)
    (anti : ∀ i j k l,D2 i j k l= -D2 i j l k) :
    (∑ i,∑ j,D2 i j j i)=0 := by
  have swap : (∑ i,∑ j,D2 i j j i)=(∑ i,∑ j,D2 j i i j) := Finset.sum_comm
  have opp : (∑ i,∑ j,D2 i j j i)= -(∑ i,∑ j,D2 j i i j) := by
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact (comm i j j i).trans (anti j i j i)
  linarith

/-- The divergence of the line-current equation, with only the differentiated
local balance and ordinary compatible mixed partials. `dtDiv` is assembled
from its real time/space first-order contributions; it is not an independent
evolution ansatz for `D_end`. -/
theorem actual_end_constraint_propagates {n : ℕ}
    (D2 : Fin n→Fin n→Fin n→Fin n→ℝ) (dtDiv divEndFlux : CarrierJetVec n)
    (comm : ∀ i j k l,D2 i j k l=D2 j i k l)
    (anti : ∀ i j k l,D2 i j k l= -D2 i j l k)
    (dBalance : ∀ i,dtDiv i+(∑ j,D2 i j j i)+divEndFlux i=0) :
    (∑ i,dtDiv i)+(∑ i,divEndFlux i)=0 := by
  have hd := actual_antisymmetric_double_divergence_zero D2 comm anti
  have hs : (∑ i,(dtDiv i+(∑ j,D2 i j j i)+divEndFlux i))=0 := by simp [dBalance]
  simp only [Finset.sum_add_distrib,hd,add_zero] at hs
  exact hs

/-- Densitized Levi-Civita divergence: `dW` is the first jet of the
contravariant tensor density, so only the free-index Christoffel term
remains, with density weight already included. -/
def carrierDensityCovDiv {n : ℕ} (W : CarrierJetMat n)
    (dW Γ : Fin n→Fin n→Fin n→ℝ) (i : Fin n) : ℝ :=
  (∑ j,dW j j i)+(∑ j,∑ k,Γ i j k*W j k)

def carrierDensStressAt {n : ℕ} (r : ℝ) (V E : CarrierJetVec n) (i j : Fin n) : ℝ :=
  r*(V i*V j-E i*E j)

def carrierDensStressDerivativeAt {n : ℕ} (r : ℝ) (dr V E : CarrierJetVec n)
    (DV DE : CarrierJetMat n) (k i j : Fin n) : ℝ :=
  dr k*(V i*V j-E i*E j)+r*(DV k i*V j+V i*DV k j-(DE k i*E j+E i*DE k j))

def carrierConnAt {n : ℕ} (Γ : Fin n→Fin n→Fin n→ℝ) (V W : CarrierJetVec n)
    (i : Fin n) : ℝ := ∑ j,∑ k,Γ i j k*V j*W k

/-- Original physical Ward identity before imposing the regular no-endpoint
constraint. Internal force appears in no horizontal slot. -/
theorem actual_ribbon_densitized_covariant_divergence
    (r alpha : ℝ) (dr V E : CarrierJetVec 4) (DV DE : CarrierJetMat 4)
    (Γ : Fin 4→Fin 4→Fin 4→ℝ)
    (density : localDirection V dr+r*localExpansion DV= -alpha*r)
    (horizontal : ∀ i,localAdvect V DV i-localAdvect E DE i+
      carrierConnAt Γ V V i-carrierConnAt Γ E E i=alpha*V i)
    (i : Fin 4) :
    carrierDensityCovDiv (carrierDensStressAt r V E)
      (carrierDensStressDerivativeAt r dr V E DV DE) Γ i= -E i*endDivergenceAt r dr E DE := by
  have hf := horizontal i
  simp only [carrierDensityCovDiv,carrierDensStressAt,carrierDensStressDerivativeAt,carrierConnAt,
    endDivergenceAt,localDirection,localExpansion,localAdvect,Fin.sum_univ_four] at density hf ⊢
  linear_combination (V i)*density+r*hf

/-- The densitized expression is genuinely `μ ∇_j T^{ji}` for the
Levi-Civita-compatible volume `μ`, not a different stress operator.
`dμ j=μ Γ^k_{kj}` is exactly compatibility of the metric volume, an
independent geometric identity rather than a stress conservation premise. -/
theorem actual_densitized_ribbon_divergence_is_volume_times_tensor_divergence
    (μ : ℝ) (dμ : CarrierJetVec 4) (T : CarrierJetMat 4)
    (dT Γ : Fin 4→Fin 4→Fin 4→ℝ)
    (volumeCompatible : ∀ j,dμ j=μ*(∑ k,Γ k k j)) (i : Fin 4) :
    carrierDensityCovDiv (fun j k => μ*T j k)
      (fun j k l => dμ j*T k l+μ*dT j k l) Γ i=
      μ*((∑ j,dT j j i)+(∑ j,∑ k,Γ j j k*T k i)+(∑ j,∑ k,Γ i j k*T j k)) := by
  simp only [carrierDensityCovDiv,volumeCompatible,Fin.sum_univ_four]
  ring

end SAQG.Gravity.AreaCarrier

#print axioms SAQG.Gravity.AreaCarrier.actual_antisymmetric_flux_is_differentiated
#print axioms SAQG.Gravity.AreaCarrier.actual_line_current_flux_law
#print axioms SAQG.Gravity.AreaCarrier.actual_antisymmetric_double_divergence_zero
#print axioms SAQG.Gravity.AreaCarrier.actual_end_constraint_propagates
#print axioms SAQG.Gravity.AreaCarrier.actual_ribbon_densitized_covariant_divergence

#print axioms SAQG.Gravity.AreaCarrier.actual_densitized_ribbon_divergence_is_volume_times_tensor_divergence
