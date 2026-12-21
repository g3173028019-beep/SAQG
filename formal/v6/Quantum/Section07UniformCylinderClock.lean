import Quantum.Section07ChargePacket

/-! §7.3, true uniform-cylinder mounting. The same Hg appears in K
and in the quiet work. A measured Hg ground is annihilated by the
actual spectral rail operator, not just a scalar fitted work. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace Matrix
open Matrix WithLp
namespace SAQG.Quantum.Section07
open MatrixClock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem original_actual_rail_annihilates_lever_eigenray
    (C : ClockSpec ι) (P : ℝ) (ψ : Guide ι)
    (hK : act C.K ψ=(P:ℂ) • ψ) :
    act (C.railInGuide P) ψ=0 := by
  let U := (C.K_hermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let d (i : ι) := C.K_hermitian.eigenvalues i
  let D := diagonal (fun i=>(d i:ℂ))
  let B := diagonal (fun i=>(railCost C.inertia C.rateCap (P-d i):ℂ))
  let f := act Uᴴ ψ
  have hU : U*Uᴴ=1 := Unitary.coe_mul_star_self C.K_hermitian.eigenvectorUnitary
  have hU' : Uᴴ*U=1 := Unitary.coe_star_mul_self C.K_hermitian.eigenvectorUnitary
  have hm : C.K=U*D*Uᴴ := C.K_hermitian.spectral_theorem
  have he : act D f=(P:ℂ) • f := by
    have hh := congrArg (act Uᴴ) hK
    rw [hm,act_mul,←Matrix.mul_assoc,←Matrix.mul_assoc,hU',Matrix.one_mul,←act_mul] at hh
    change act D f=Uᴴ.toEuclideanLin ((P:ℂ) • ψ) at hh
    rw [map_smul] at hh
    exact hh
  have hb : act B f=0 := by
    ext i
    change (B*ᵥ ofLp f) i=0
    rw [Matrix.mulVec_diagonal]
    have hi := congrArg (fun w : Guide ι=>w i) he
    change (D*ᵥ ofLp f) i = (P:ℂ)*f i at hi
    rw [Matrix.mulVec_diagonal] at hi
    have hpi : ((d i:ℂ)-(P:ℂ))*f i=0 := by
      rw [sub_mul,hi,sub_self]
    rcases mul_eq_zero.mp hpi with hsame | hzero
    · have hd : d i=P := Complex.ofReal_injective (sub_eq_zero.mp hsame)
      change (railCost C.inertia C.rateCap (P-d i):ℂ)*f i=0
      rw [hd,sub_self,railCost_zero,Complex.ofReal_zero,zero_mul]
    · change (railCost C.inertia C.rateCap (P-d i):ℂ)*f i=0
      rw [hzero,mul_zero]
  change act (U*B*Uᴴ) ψ=0
  rw [←act_mul,←act_mul]
  change U.toEuclideanLin (act B f)=0
  rw [hb,map_zero]

theorem original_actual_uniform_cylinder_zero_rail
    (C : ClockSpec ι) (ρ M Eℓ : ℝ) (ψ : Guide ι)
    (hCylinder : C.K=(ρ:ℂ) • C.Hg) (hGround : act C.Hg ψ=((M*Eℓ:ℝ):ℂ) • ψ) :
    Commute C.Hg C.K ∧
      act (C.railInGuide (ρ*M*Eℓ)) ψ=0 ∧
      act (C.energy 0 (ρ*M*Eℓ)) ψ=((M*Eℓ+C.restEnergy:ℝ):ℂ) • ψ := by
  have hK : act C.K ψ=((ρ*M*Eℓ:ℝ):ℂ) • ψ := by
    rw [hCylinder]
    change (Matrix.toEuclideanLin ((ρ:ℂ) • C.Hg)) ψ=_
    rw [map_smul,LinearMap.smul_apply]
    change (ρ:ℂ) • act C.Hg ψ=_
    rw [hGround,smul_smul]
    congr 1
    push_cast
    ring
  have hr := original_actual_rail_annihilates_lever_eigenray C (ρ*M*Eℓ) ψ hK
  refine ⟨?_,hr,?_⟩
  · rw [hCylinder]
    exact (Commute.refl C.Hg).smul_right _
  · unfold ClockSpec.energy
    simp only [mul_zero,sub_zero]
    unfold act
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_smul,LinearMap.smul_apply]
    change act C.Hg ψ+act (C.railInGuide (ρ*M*Eℓ)) ψ+(C.restEnergy:ℂ) • act (1 : Matrix ι ι ℂ) ψ=_
    rw [act_one,hGround,hr,add_zero,←add_smul,←Complex.ofReal_add]

#print axioms original_actual_rail_annihilates_lever_eigenray
#print axioms original_actual_uniform_cylinder_zero_rail
end SAQG.Quantum.Section07
