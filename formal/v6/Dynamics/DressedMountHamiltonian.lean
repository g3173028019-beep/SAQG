import Dynamics.DressedMountFock

/-! The actual quadratic mounting Hamiltonian (p^2/(2I)+κq^2/2)
on the algebraic oscillator domain, with κ=IΩ². Its number gaps and
zero point are consequences of the position and momentum operators,
not a separately fitted sideband spectrum. -/
noncomputable section
namespace SAQG.Full.Dynamics.DressedMountFock
open Finsupp
set_option maxHeartbeats 1150000
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem raising_lowering_ket (a : α) (n : Occupation α) :
    raising a (lowering a (ket n))=(n a:ℂ) • ket n := by
  rw [lowering_ket,LinearMap.map_smul,raising_ket,smul_smul]
  by_cases h : n a=0
  · simp [h]
  · have hn : 0<n a := Nat.pos_of_ne_zero h
    have h₁ : (n-oneQuantum a) a=n a-1 := by simp [oneQuantum]
    have h₂ : (((n a-1:ℕ):ℝ)+1)=(n a:ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hn
    have hN : n-oneQuantum a+oneQuantum a=n := by
      funext i
      by_cases hi : i=a
      · subst i; simp [oneQuantum,Pi.add_apply,Pi.sub_apply,Nat.sub_add_cancel hn]
      · simp [oneQuantum,hi,Pi.add_apply,Pi.sub_apply]
    rw [hN,h₁,h₂,←Complex.ofReal_mul,←pow_two,Real.sq_sqrt (Nat.cast_nonneg _)]
    rfl

theorem lowering_raising_ket (a : α) (n : Occupation α) :
    lowering a (raising a (ket n))=((n a:ℂ)+1) • ket n := by
  rw [raising_ket,LinearMap.map_smul,lowering_ket,smul_smul]
  have hN : n+oneQuantum a-oneQuantum a=n := by
    funext i
    exact Nat.add_sub_cancel _ _
  rw [hN]
  simp only [oneQuantum,Pi.add_apply,ite_true,Nat.cast_add,Nat.cast_one,←pow_two]
  have hs : (Real.sqrt ((n a:ℝ)+1):ℂ)^2=(n a:ℂ)+1 := by
    exact_mod_cast Real.sq_sqrt (show 0≤(n a:ℝ)+1 by positivity)
  rw [hs]

def momentum (ρ : ℝ) (a : α) : Module.End ℂ (State α) :=
  (Complex.I*(ρ:ℂ)) • (raising a-lowering a)

def momentumScale (I Ω : ℝ) : ℝ := Real.sqrt (I*Ω/2)

def actualQuadraticMountAxis (I Ω : ℝ) (a : α) : Module.End ℂ (State α) :=
  let p := momentum (momentumScale I Ω) a
  let q := coord (varianceScale I Ω) a
  ((1/(2*I):ℝ):ℂ) • (p*p)+((I*Ω^2/2:ℝ):ℂ) • (q*q)

theorem actual_mounted_axis_number_identity (I Ω : ℝ) (hI : 0<I) (hΩ : 0<Ω) (a : α) :
    actualQuadraticMountAxis I Ω a =
      ((Ω/2:ℝ):ℂ) • (raising a*lowering a+lowering a*raising a) := by
  let σ := varianceScale I Ω
  let ρ := momentumScale I Ω
  let A := raising a
  let C := lowering a
  have hσ : σ^2=1/(2*I*Ω) := actual_variance_scale_sq I Ω hI hΩ
  have hρ : ρ^2=I*Ω/2 := Real.sq_sqrt (by positivity)
  have hq : ((I*Ω^2/2:ℝ):ℂ)*(σ:ℂ)*(σ:ℂ)=((Ω/4:ℝ):ℂ) := by
    have h : I*Ω^2/2*σ*σ=Ω/4 := by
      calc
        _ = I*Ω^2/2*σ^2 := by ring
        _ = _ := by rw [hσ]; field_simp [hI.ne',hΩ.ne']; ring
    exact_mod_cast h
  have hp : ((1/(2*I):ℝ):ℂ)*(Complex.I*(ρ:ℂ))*(Complex.I*(ρ:ℂ))=-((Ω/4:ℝ):ℂ) := by
    have h : (1/(2*I))*ρ^2=Ω/4 := by rw [hρ]; field_simp [hI.ne']; ring
    have hc : ((1/(2*I):ℝ):ℂ)*(ρ:ℂ)^2=((Ω/4:ℝ):ℂ) := by exact_mod_cast h
    calc
      _ = Complex.I^2*(((1/(2*I):ℝ):ℂ)*(ρ:ℂ)^2) := by ring
      _ = _ := by rw [hc,Complex.I_sq,neg_one_mul]
  change ((1/(2*I):ℝ):ℂ) • (((Complex.I*(ρ:ℂ)) • (A-C))*((Complex.I*(ρ:ℂ)) • (A-C)))+
    ((I*Ω^2/2:ℝ):ℂ) • ((((σ:ℂ)) • (A+C))*(((σ:ℂ)) • (A+C)))=_
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [←mul_assoc ((1/(2*I):ℝ):ℂ),hp,←mul_assoc ((I*Ω^2/2:ℝ):ℂ),hq]
  have hh : (((Ω/4:ℝ):ℂ)+((Ω/4:ℝ):ℂ))=((Ω/2:ℝ):ℂ) := by push_cast; ring
  change (-((Ω/4:ℝ):ℂ)) • ((A-C)*(A-C))+
    ((Ω/4:ℝ):ℂ) • ((A+C)*(A+C))=((Ω/2:ℝ):ℂ) • (A*C+C*A)
  rw [←hh,add_smul]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,
    LinearMap.map_add,LinearMap.map_sub,smul_add,smul_sub,neg_smul]
  abel

theorem actual_mounted_axis_energy_on_ket (I Ω : ℝ) (hI : 0<I) (hΩ : 0<Ω)
    (a : α) (n : Occupation α) :
    actualQuadraticMountAxis I Ω a (ket n)=
      ((Ω*((n a:ℝ)+1/2):ℝ):ℂ) • ket n := by
  rw [actual_mounted_axis_number_identity I Ω hI hΩ]
  simp only [LinearMap.smul_apply,LinearMap.add_apply,Module.End.mul_apply,
    raising_lowering_ket,lowering_raising_ket,←add_smul,smul_smul]
  congr 1
  push_cast
  ring

def actualQuadraticMount (I Ω E₀ : ℝ) : Module.End ℂ (State α) :=
  (E₀:ℂ) • LinearMap.id+∑ a, actualQuadraticMountAxis I Ω a

theorem actual_quantum_mount_number_energies (I Ω E₀ : ℝ) (hI : 0<I) (hΩ : 0<Ω)
    (n : Occupation α) :
    actualQuadraticMount I Ω E₀ (ket n)=(oscillatorEnergy Ω E₀ n:ℂ) • ket n := by
  simp only [actualQuadraticMount,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.sum_apply,actual_mounted_axis_energy_on_ket I Ω hI hΩ,
    ←Finset.sum_smul,←add_smul]
  congr 1
  push_cast
  unfold oscillatorEnergy quanta
  simp only [Nat.cast_sum,Finset.mul_sum,mul_add,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  push_cast
  ring

#print axioms actual_quantum_mount_number_energies
end SAQG.Full.Dynamics.DressedMountFock
