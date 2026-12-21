import Quantum.Guide
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! §5.2: reduce the actual selected normal component before the
kinetic square. Arbitrary local diagonal tangent coefficients are
retained; transverse derivatives are the stipulated absent inputs. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix
namespace SAQG.Quantum.Section05

variable {N : Type*} [Fintype N]

theorem physical_unit_normal_connection (n : ℝ→N→ℝ) (n' : N→ℝ) (t : ℝ)
    (hn : ∀ i,HasDerivAt (fun s=>n s i) (n' i) t)
    (hunit : ∀ᶠ s in 𝓝 t, ∑ i,(n s i)^2=1) :
    (∑ i,n t i*n' i)=0 := by
  have D : HasDerivAt (fun s=>∑ i,(n s i)^2) (∑ i,2*(n t i*n' i)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    convert (hn i).pow 2 using 1
    simp only [Nat.cast_ofNat,Nat.add_one_sub_one,pow_one]
    ring
  have Z := ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq hunit).deriv
  rw [D.deriv,← Finset.mul_sum] at Z
  exact (mul_eq_zero.mp Z).resolve_left (by norm_num)

theorem physical_normal_project_before_square (n : ℝ→N→ℝ) (n' : N→ℝ)
    (q : ℝ→ℝ) (q' t : ℝ) (hq : HasDerivAt q q' t)
    (hn : ∀ i,HasDerivAt (fun s=>n s i) (n' i) t)
    (hunit : ∀ᶠ s in 𝓝 t, ∑ i,(n s i)^2=1) :
    HasDerivAt (fun s=>∑ i,n t i*(q s*n s i)) q' t ∧
      (∑ i,(q'*n t i+q t*n' i)^2)=q'^2+q t^2*(∑ i,(n' i)^2) := by
  classical
  have hu := hunit.self_of_nhds
  have hdot := physical_unit_normal_connection n n' t hn hunit
  have H : HasDerivAt (fun s=>∑ i,n t i*(q s*n s i))
      (∑ i,n t i*(q'*n t i+q t*n' i)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (hq.mul (hn i)).const_mul _
  have E : (∑ i,n t i*(q'*n t i+q t*n' i))=q' := by
    calc
      _ = ∑ i,(q'*(n t i)^2+q t*(n t i*n' i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hu,hdot]; ring
  rw [E] at H
  refine ⟨H,?_⟩
  calc
    _ = ∑ i,(q'^2*(n t i)^2+(2*q'*q t)*(n t i*n' i)+q t^2*(n' i)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,hu,hdot,mul_one,mul_zero,add_zero]

/-- Orthogonal frame (0,3) tangent and (1,2) normal, keeping only A₂.
The columns of derivative data are field indices, not extra modes. -/
def selectedNormalPotential (q : ℝ) : Fin 4→ℝ := ![0,0,q,0]
def projectedNormalPartial (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,0,a,0;0,0,0,0;0,0,0,0;0,0,b,0]
def selectedNormalField (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  projectedNormalPartial a b-(projectedNormalPartial a b)ᵀ
def inverseNormalMetric (g0 g3 : ℝ) : Fin 4→ℝ := ![g0,1,1,g3]

theorem actual_projected_proca_constraint (g0 g3 a b : ℝ) :
    (∑ i : Fin 4,inverseNormalMetric g0 g3 i*projectedNormalPartial a b i i)=0 := by
  simp [Fin.sum_univ_succ,inverseNormalMetric,projectedNormalPartial]

theorem actual_projected_proca_scalar_terms (g0 g3 q a b z : ℝ) :
    (1/4)*(∑ i : Fin 4,∑ j : Fin 4,
      inverseNormalMetric g0 g3 i*inverseNormalMetric g0 g3 j*(selectedNormalField a b i j)^2)+
      z/2*(∑ i : Fin 4,inverseNormalMetric g0 g3 i*(selectedNormalPotential q i)^2)
    = (g0*a^2+g3*b^2)/2+z*q^2/2 := by
  simp [Fin.sum_univ_succ,inverseNormalMetric,selectedNormalField,projectedNormalPartial,
    selectedNormalPotential,Matrix.sub_apply]
  ring

#print axioms physical_unit_normal_connection
#print axioms physical_normal_project_before_square
#print axioms actual_projected_proca_constraint
#print axioms actual_projected_proca_scalar_terms
end SAQG.Quantum.Section05
