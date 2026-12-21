import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The algebraic number-state core of the finite set of independent
mounting oscillators in §18.10. States have finite linear support in
number configurations; the polynomial action on the vacuum is exact,
not a numerical occupation truncation. -/
noncomputable section
namespace SAQG.Full.Dynamics.DressedMountFock
open Finsupp
set_option maxHeartbeats 1000000
variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Occupation (α : Type*) := α→ℕ
abbrev State (α : Type*) := (Occupation α)→₀ℂ

def ket (n : Occupation α) : State α := Finsupp.single n 1

def vacuum : State α := ket (0 : Occupation α)

def oneQuantum (a : α) : Occupation α := fun b => if b=a then 1 else 0

def raising (a : α) : State α →ₗ[ℂ] State α :=
  Finsupp.lsum ℂ (fun n =>
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight
      ((Real.sqrt ((n a : ℝ)+1) : ℂ) • ket (n+oneQuantum a)))

def lowering (a : α) : State α →ₗ[ℂ] State α :=
  Finsupp.lsum ℂ (fun n =>
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight
      ((Real.sqrt (n a : ℝ) : ℂ) • ket (n-oneQuantum a)))

def coord (σ : ℂ) (a : α) : State α →ₗ[ℂ] State α :=
  σ • (raising a+lowering a)

theorem raising_ket (a : α) (n : Occupation α) :
    raising a (ket n)=(Real.sqrt ((n a : ℝ)+1) : ℂ) • ket (n+oneQuantum a) := by
  simp [raising,ket,Finsupp.lsum_single]

theorem lowering_ket (a : α) (n : Occupation α) :
    lowering a (ket n)=(Real.sqrt (n a : ℝ) : ℂ) • ket (n-oneQuantum a) := by
  simp [lowering,ket,Finsupp.lsum_single]

theorem coordinate_vacuum (σ : ℂ) (a : α) :
    coord σ a (vacuum : State α)=σ • ket (oneQuantum a) := by
  simp [coord,vacuum,raising_ket,lowering_ket]

theorem coordinate_pair_vacuum (σ : ℂ) (a b : α) :
    coord σ a (coord σ b (vacuum : State α))=
      σ^2 • (((if a=b then (Real.sqrt 2:ℂ) else 1) •
        ket (oneQuantum a+oneQuantum b))+(if a=b then vacuum else 0)) := by
  rw [coordinate_vacuum,LinearMap.map_smul]
  simp only [coord,LinearMap.smul_apply,LinearMap.add_apply,raising_ket,lowering_ket]
  by_cases h : a=b
  · subst b
    have he : oneQuantum a-oneQuantum a=(0:Occupation α) := by
      funext j
      exact Nat.sub_self (oneQuantum a j)
    have hh : oneQuantum a a=1 := by simp [oneQuantum]
    simp only [hh,ite_true,Nat.cast_one,show (1:ℝ)+1=2 by norm_num,he,Real.sqrt_one,Complex.ofReal_one,
      one_smul,smul_smul,pow_two,vacuum]
  · have hz : oneQuantum b a=0 := by simp [oneQuantum,h]
    rw [hz]
    simp only [Nat.cast_zero,zero_add,Real.sqrt_one,Real.sqrt_zero,Complex.ofReal_one,
      Complex.ofReal_zero,zero_smul,one_smul,add_zero,if_neg h,pow_two,smul_smul,
      add_comm (oneQuantum b) (oneQuantum a)]

def quanta (n : Occupation α) : ℕ := ∑ a, n a

theorem vacuum_quanta : quanta (0 : Occupation α)=0 := by simp [quanta]
theorem oneQuantum_quanta (a : α) : quanta (oneQuantum a)=1 := by simp [quanta,oneQuantum]
theorem doubleQuantum_quanta (a b : α) : quanta (oneQuantum a+oneQuantum b)=2 := by
  rw [quanta]
  simp only [Pi.add_apply,Finset.sum_add_distrib]
  change quanta (oneQuantum a)+quanta (oneQuantum b)=2
  rw [oneQuantum_quanta,oneQuantum_quanta]

def oscillatorEnergy (Ω E₀ : ℝ) (n : Occupation α) : ℝ :=
  Ω*((quanta n : ℝ)+(Fintype.card α : ℝ)/2)+E₀

def numberHamiltonian (Ω E₀ : ℝ) : State α →ₗ[ℂ] State α :=
  Finsupp.lsum ℂ (fun n =>
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight ((oscillatorEnergy Ω E₀ n:ℂ) • ket n))

theorem numberHamiltonian_ket (Ω E₀ : ℝ) (n : Occupation α) :
    numberHamiltonian Ω E₀ (ket n)=(oscillatorEnergy Ω E₀ n:ℂ) • ket n := by
  simp [numberHamiltonian,ket,Finsupp.lsum_single]

theorem oscillator_mounted_energy_gaps (Ω E₀ : ℝ) (a b : α) :
    oscillatorEnergy Ω E₀ (0:Occupation α) = Ω*(Fintype.card α:ℝ)/2+E₀ ∧
    oscillatorEnergy Ω E₀ (oneQuantum a)-oscillatorEnergy Ω E₀ (0:Occupation α)=Ω ∧
    oscillatorEnergy Ω E₀ (oneQuantum a+oneQuantum b)-
      oscillatorEnergy Ω E₀ (0:Occupation α)=2*Ω := by
  simp only [oscillatorEnergy,vacuum_quanta,oneQuantum_quanta,doubleQuantum_quanta,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  constructor
  · ring
  constructor <;> ring

theorem oscillator_vacuum_minimum (Ω E₀ : ℝ) (hΩ : 0≤Ω) (n : Occupation α) :
    oscillatorEnergy Ω E₀ (0:Occupation α)≤oscillatorEnergy Ω E₀ n := by
  unfold oscillatorEnergy
  rw [vacuum_quanta]
  push_cast
  have h : 0≤Ω*(quanta n:ℝ) := mul_nonneg hΩ (by positivity)
  linarith


def varianceScale (I Ω : ℝ) : ℝ := Real.sqrt (1/(2*I*Ω))

theorem actual_variance_scale_sq (I Ω : ℝ) (hI : 0<I) (hΩ : 0<Ω) :
    varianceScale I Ω^2=1/(2*I*Ω) := Real.sq_sqrt (by positivity)

#print axioms coordinate_vacuum
#print axioms coordinate_pair_vacuum
#print axioms oscillator_mounted_energy_gaps
#print axioms actual_variance_scale_sq
end SAQG.Full.Dynamics.DressedMountFock
