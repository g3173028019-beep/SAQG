import Bracket8Algebra
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! §8.6. Covariant Hessians of real lapse fields and coordinate
divergence of contravariant tensor densities of weight +1. -/
namespace SAQG.Sections.Gravity.CompactADM
open Matrix MeasureTheory
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3000000
abbrev X := I → ℝ
abbrev Field := X → Mat
abbrev Christoffel := X → I → I → I → ℝ
def unitAxis (i : I) : X := fun j=>if i=j then 1 else 0
def d (i : I) (N : X→ℝ) (x : X) := fderiv ℝ N x (unitAxis i)
def entry (P : Field) (i j : I) (x : X) := P x i j
def torsionFree (Γ : Christoffel) : Prop := ∀ x k i j,Γ x k i j=Γ x k j i

def hess (Γ : Christoffel) (N : X→ℝ) (x : X) : Mat :=
  Matrix.of fun i j=>d i (d j N) x - ∑ k,Γ x k i j * d k N x

def lapseWord (N M : X→ℝ) (j : I) (x : X) := N x*d j M x-M x*d j N x

/-- D_i P^{ij}, including both upper-index terms and the weight correction. -/
def densityDiv (Γ : Christoffel) (P : Field) (j : I) (x : X) :=
  ∑ i,(d i (entry P i j) x + (∑ k,Γ x i i k * P x k j) +
    (∑ k,Γ x j i k * P x i k) - (∑ k,Γ x k i k * P x i j))

def connectionFlux (Γ : Christoffel) (P : Field) (j : I) (x : X) :=
  ∑ i,∑ k,Γ x j i k * P x i k

theorem density_trace_cancels (Γ : Christoffel) (P : Field)
    (tf : torsionFree Γ) (j : I) (x : X) :
    densityDiv Γ P j x=(∑ i,d i (entry P i j) x)+connectionFlux Γ P j x := by
  have trace_eq : (∑ i,∑ k,Γ x i i k * P x k j)=(∑ i,∑ k,Γ x k i k * P x i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun k _=>by rw [tf x k k i]
  unfold densityDiv connectionFlux
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,trace_eq]
  ring

theorem d_contDiff {N : X→ℝ} (hN : ContDiff ℝ 2 N) (i : I) : ContDiff ℝ 1 (d i N) :=
  (hN.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).clm_apply contDiff_const

theorem word_smooth {N M : X→ℝ} (hN : ContDiff ℝ 2 N) (hM : ContDiff ℝ 2 M) (j : I) :
    ContDiff ℝ 1 (lapseWord N M j) :=
  ((hN.of_le (by norm_num : (1:ℕ∞ω)≤2)).mul (d_contDiff hM j)).sub
    ((hM.of_le (by norm_num : (1:ℕ∞ω)≤2)).mul (d_contDiff hN j))

theorem word_compact {N M : X→ℝ} (kN : HasCompactSupport N) (kM : HasCompactSupport M)
    (j : I) : HasCompactSupport (lapseWord N M j) :=
  (kN.mul_right (f':=d j M)).sub (kM.mul_right (f':=d j N))

theorem word_derivative {N M : X→ℝ} (hN : ContDiff ℝ 2 N) (hM : ContDiff ℝ 2 M)
    (x : X) (i j : I) :
    d i (lapseWord N M j) x=N x*d i (d j M) x-M x*d i (d j N) x+
      (d i N x*d j M x-d i M x*d j N x) := by
  have DX := (((hN.differentiable (by norm_num) x).hasFDerivAt.mul
    ((d_contDiff hM j).differentiable (by norm_num) x).hasFDerivAt).sub
    ((hM.differentiable (by norm_num) x).hasFDerivAt.mul
    ((d_contDiff hN j).differentiable (by norm_num) x).hasFDerivAt)).fderiv
  change fderiv ℝ (N * d j M - M * d j N) x (unitAxis i)=_
  rw [DX]
  change (N x*d i (d j M) x+d j M x*d i N x)-(M x*d i (d j N) x+d j N x*d i M x)=_
  ring

theorem hess_pairing (Γ : Christoffel) (P : Field) (N : X→ℝ)
    (sym : ∀ x i j,P x i j=P x j i) (x : X) :
    trace (hess Γ N x * P x)=(∑ i,∑ j,P x i j*d i (d j N) x) -
      ∑ j,d j N x*connectionFlux Γ P j x := by
  have move : (∑ i,∑ j,∑ k,Γ x k i j*d k N x*P x i j)=∑ j,d j N x*connectionFlux Γ P j x := by
    simp only [connectionFlux,Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun k i=>∑ j,d k N x*(Γ x k i j * P x i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun j _=>by ring
  rw [←move,Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply,hess,Matrix.of_apply,sub_mul,Finset.sum_mul,
    Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by rw [sym x j i,mul_comm]
  · exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by rw [sym x j i]

theorem bracket_density_reduction (Γ : Christoffel) (P : Field) (sym : ∀ x i j,P x i j=P x j i)
    {N M : X→ℝ} (hN : ContDiff ℝ 2 N) (hM : ContDiff ℝ 2 M) (x : X) :
    N x*trace (hess Γ M x*P x)-M x*trace (hess Γ N x*P x) =
      (∑ i,∑ j,P x i j*d i (lapseWord N M j) x) -
      ∑ j, lapseWord N M j x * connectionFlux Γ P j x := by
  have swap : (∑ i,∑ j,P x i j*(d i N x*d j M x))=(∑ i,∑ j,P x i j*(d i M x*d j N x)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by rw [sym x j i,mul_comm (d j N x)]
  rw [hess_pairing Γ P M sym,hess_pairing Γ P N sym]
  have word : (∑ i,∑ j,P x i j*d i (lapseWord N M j) x)=
      N x*(∑ i,∑ j,P x i j*d i (d j M) x)-M x*(∑ i,∑ j,P x i j*d i (d j N) x) := by
    simp only [word_derivative hN hM, mul_add, mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,swap,
      sub_self,add_zero]
    simp only [Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
  have conn : (∑ j,lapseWord N M j x*connectionFlux Γ P j x)=
      N x*(∑ j,d j M x*connectionFlux Γ P j x)-M x*(∑ j,d j N x*connectionFlux Γ P j x) := by
    simp only [lapseWord,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
  rw [word,conn]
  ring

#print axioms density_trace_cancels
#print axioms word_derivative
#print axioms hess_pairing
#print axioms bracket_density_reduction
end
end SAQG.Sections.Gravity.CompactADM
