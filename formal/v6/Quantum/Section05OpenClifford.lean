import Quantum.MinimalCopies
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Basic

/-! §5.3: the common real symmetric linear mass law on a *nonempty
open* amplitude set forces the Clifford relations, without silently
assuming the mass-square law holds globally. -/
namespace SAQG.Quantum.Section05
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000

abbrev Amp := Fin 4 → ℝ

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def firstOrderMass (G : Fin 4→Module.End ℝ E) (r : Amp) : Module.End ℝ E :=
  ∑ i,r i • G i

def amplitudeSq (r : Amp) : ℝ := ∑ i,(r i)^2

private theorem firstOrderMass_add (G : Fin 4→Module.End ℝ E) (c d : Amp) :
    firstOrderMass G (c+d)=firstOrderMass G c+firstOrderMass G d := by
  simp only [firstOrderMass,Pi.add_apply,add_smul,Finset.sum_add_distrib]

private theorem firstOrderMass_sub (G : Fin 4→Module.End ℝ E) (c d : Amp) :
    firstOrderMass G (c-d)=firstOrderMass G c-firstOrderMass G d := by
  simp only [firstOrderMass,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

private theorem firstOrderMass_smul (G : Fin 4→Module.End ℝ E) (t : ℝ) (v : Amp) :
    firstOrderMass G (t • v)=t • firstOrderMass G v := by
  simp only [firstOrderMass,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

private theorem endomorphism_square_centered (A B : Module.End ℝ E) (t : ℝ) :
    (A+t • B)^2+(A-t • B)^2-(A^2+A^2)=(2*t^2) • B^2 := by
  simp only [pow_two,add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]
  module

private theorem amplitudeSq_centered (c v : Amp) (t : ℝ) :
    amplitudeSq (c+t • v)+amplitudeSq (c-t • v)-(amplitudeSq c+amplitudeSq c)=
      (2*t^2)*amplitudeSq v := by
  unfold amplitudeSq
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- A genuine nonempty open squared law already determines the whole
homogeneous quadratic: the centered finite difference kills the
linear and constant terms at a point of the given amplitude patch. -/
theorem actual_open_mass_square_extends (G : Fin 4→Module.End ℝ E)
    (O : Set Amp) (HO : IsOpen O) (HN : O.Nonempty)
    (H : ∀ r∈O, (firstOrderMass G r)^2=(amplitudeSq r) • (1:Module.End ℝ E)) :
    ∀ v : Amp,(firstOrderMass G v)^2=(amplitudeSq v) • (1:Module.End ℝ E) := by
  intro v
  obtain ⟨c,C⟩ := HN
  obtain ⟨ε,ε0,HC⟩ := Metric.isOpen_iff.1 HO c C
  let t := ε/(‖v‖+1)
  have t0 : 0<t := div_pos ε0 (by positivity)
  have L : t*‖v‖<ε := by
    have J : t*(‖v‖+1)=ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have U : c+t • v∈O := HC (by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos t0]
    exact L)
  have V : c-t • v∈O := HC (by
    rw [Metric.mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_pos t0]
    exact L)
  have T := endomorphism_square_centered (firstOrderMass G c) (firstOrderMass G v) t
  rw [← firstOrderMass_smul,← firstOrderMass_add,← firstOrderMass_sub] at T
  rw [H _ U,H _ V,H _ C,← add_smul,← add_smul,← sub_smul,amplitudeSq_centered,mul_smul] at T
  have Z : (2*t^2:ℝ)≠0 := by positivity
  have Q := congrArg (fun A : Module.End ℝ E=>(2*t^2:ℝ)⁻¹ • A) T
  simp only [smul_smul,← mul_assoc,inv_mul_cancel₀ Z,one_smul,one_mul] at Q
  exact Q.symm

theorem actual_open_mass_forces_anticommutator (G : Fin 4→Module.End ℝ E)
    (O : Set Amp) (HO : IsOpen O) (HN : O.Nonempty)
    (H : ∀ r∈O, (firstOrderMass G r)^2=(amplitudeSq r) • (1:Module.End ℝ E)) :
    (∀ i,G i*G i=1) ∧ (∀ i j,i≠j→G i*G j=(-(G j*G i))) :=
  clifford_from_global_square G (actual_open_mass_square_extends G O HO HN H)

theorem actual_open_linear_mass_needs_octets [Module.Finite ℝ E]
    (G : Fin 4→Module.End ℝ E)
    (O : Set Amp) (HO : IsOpen O) (HN : O.Nonempty)
    (H : ∀ r∈O, (firstOrderMass G r)^2=(amplitudeSq r) • (1:Module.End ℝ E)) :
    8 ∣ Module.finrank ℝ E := by
  obtain ⟨A,B⟩ := actual_open_mass_forces_anticommutator G O HO HN H
  exact eight_divides_clifford_copies (G 0) (G 1) (G 2) (G 3) (A 0) (A 1) (A 2) (A 3)
    (B 0 1 (by decide)) (B 0 2 (by decide)) (B 0 3 (by decide))
    (B 1 2 (by decide)) (B 1 3 (by decide)) (B 2 3 (by decide))

#print axioms actual_open_mass_square_extends
#print axioms actual_open_mass_forces_anticommutator
#print axioms actual_open_linear_mass_needs_octets

end
end SAQG.Quantum.Section05
