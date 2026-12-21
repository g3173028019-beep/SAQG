import Dynamics.DoubleArmPhysicalGround
import Dynamics.DoubleArmFiniteSqueezeGram

/-! First excited state of the literal finite loaded guide. A positive
rank-one shift of its already verified ground selects the minimum on
the physical orthogonal complement; no spectral-gap assumption. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1700000

private theorem rayleigh_bound_from_unit_subset (H : RealLoad N) (E : ℝ)
    (h : ∀ u : State N,normSq u=1 → E≤energy H u) (w : State N) :
    E*normSq w≤energy H w := by
  by_cases hw : w=0
  · subst w
    simp [normSq,energy]
  have hW : 0<normSq w := lt_of_le_of_ne (normSq_nonneg w) (fun e=>hw (normSq_eq_zero.mp e.symm))
  let t := (Real.sqrt (normSq w))⁻¹
  have ht : t^2=(normSq w)⁻¹ := by unfold t; rw [inv_pow,Real.sq_sqrt hW.le]
  have hu : normSq (t • w)=1 := by rw [normSq_scale,ht,inv_mul_cancel₀ hW.ne']
  have H' := h (t • w) hu
  rw [energy_scale,ht,← div_eq_inv_mul] at H'
  exact (le_div_iff₀ hW).1 H'

theorem actual_physical_two_lowest (P : Support ℝ) (N : ℕ)
    (ν L X a b ħ Ω : ℝ) (hN : 0<N) (hħ : 0<ħ) (hΩ : 0<Ω) :
    let H := loadHamiltonian P N ν L X a b ħ Ω
    ∃ E₀ E₁ : ℝ, ∃ g f : State N,
      E₀<E₁ ∧ normSq g=1 ∧ normSq f=1 ∧ g⬝ᵥf=0 ∧
      H *ᵥ g=E₀ • g ∧ H *ᵥ f=E₁ • f ∧
      (∀ u : State N,E₀*normSq u≤energy H u) ∧
      ∀ u : State N,g⬝ᵥu=0 → E₁*normSq u≤energy H u := by
  intro H
  obtain ⟨E₀,g,hg,hgPos,hgEig,hgMin,hgUnique⟩ := physical_ground_state P N ν L X a b ħ Ω hħ hΩ
  let i : Fin (N+1) := 0
  let r : Fin (N+1) := ⟨1,by omega⟩
  have hir : i≠r := by intro h; have h' := congrArg Fin.val h; change (0:ℕ)=1 at h'; omega
  let z : State N := Pi.single i (g r)-Pi.single r (g i)
  have hnz : z≠0 := by
    intro h
    have H' := congrFun h i
    have hVal : z i=g r := by simp [z,Pi.single_apply,hir]
    rw [hVal] at H'
    exact (hgPos r).ne' H'
  have hPosz : 0<normSq z := lt_of_le_of_ne (normSq_nonneg z) (fun h=>hnz (normSq_eq_zero.mp h.symm))
  let t := (Real.sqrt (normSq z))⁻¹
  let w := t • z
  have hw : normSq w=1 := by
    unfold w t
    rw [normSq_scale,inv_pow,Real.sq_sqrt hPosz.le,inv_mul_cancel₀ hPosz.ne']
  have hwOrth : g⬝ᵥw=0 := by
    unfold w z
    rw [dotProduct_smul,dotProduct_sub,dotProduct_single,dotProduct_single,mul_comm (g i) (g r),sub_self,smul_zero]
  let δ := |energy H w-E₀|+1
  have hδ : energy H w<E₀+δ := by
    have h := le_abs_self (energy H w-E₀)
    unfold δ
    linarith
  let R : RealLoad N := Matrix.vecMulVec g g
  let J := H+δ • R
  have hRs (u : State N) : R *ᵥ u=(g⬝ᵥu) • g := by
    unfold R
    rw [Matrix.vecMulVec_mulVec,op_smul_eq_smul]
  have hHs : Hᵀ=H := loadHamiltonian_symmetric P N ν L X a b ħ Ω
  have hRt : Rᵀ=R := by
    ext i k
    change g k*g i=g i*g k
    ring
  have hJs : Jᵀ=J := by unfold J; rw [Matrix.transpose_add,Matrix.transpose_smul,hHs,hRt]
  have hJg : J *ᵥ g=(E₀+δ) • g := by
    unfold J
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,hRs]
    change H *ᵥ g+δ • (normSq g • g)=_
    rw [hg,hgEig,one_smul,← add_smul]
  have hJH (u : State N) (h : g⬝ᵥu=0) : J *ᵥ u=H *ᵥ u := by
    unfold J
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,hRs,h,zero_smul,smul_zero,add_zero]
  obtain ⟨f,hf,hJMinUnit⟩ := least_unit_energy J
  let E₁ := energy J f
  have hJMin (u : State N) : E₁*normSq u≤energy J u :=
    rayleigh_bound_from_unit_subset J E₁ hJMinUnit u
  have hJEig : J *ᵥ f=E₁ • f := by
    apply rayleigh_bottom_is_stationary J hJs E₁ hJMin f
    rw [hf,mul_one]
  have hUpper : E₁<E₀+δ := by
    have H' : E₁ ≤ energy J w := hJMinUnit w hw
    have hJw : energy J w=energy H w := by unfold energy; rw [hJH w hwOrth]
    rw [hJw] at H'
    exact H'.trans_lt hδ
  have hfOrth : g⬝ᵥf=0 := by
    have H' := Matrix.dotProduct_transpose_mulVec J g f
    rw [hJs,hJEig,hJg,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm f g] at H'
    have H'' : (E₁-(E₀+δ))*(g⬝ᵥf)=0 := by linarith only [H']
    exact (mul_eq_zero.mp H'').resolve_left (sub_ne_zero.mpr hUpper.ne)
  have hfEig : H *ᵥ f=E₁ • f := (hJH f hfOrth).symm.trans hJEig
  have hEf : energy H f=E₁ := by
    unfold energy
    rw [hfEig,dotProduct_smul,smul_eq_mul]
    change E₁*normSq f=E₁
    rw [hf,mul_one]
  have hStrict : E₀<E₁ := by
    have hLE := hgMin f
    rw [hf,mul_one,hEf] at hLE
    by_contra! hGE
    have e : E₁=E₀ := le_antisymm hGE hLE
    have hEq : H *ᵥ f=E₀ • f := by rw [← e]; exact hfEig
    obtain ⟨u,hu⟩ := hgUnique f hEq
    rw [hu,dotProduct_smul,smul_eq_mul] at hfOrth
    change u*normSq g=0 at hfOrth
    rw [hg,mul_one] at hfOrth
    have hz : normSq (0:State N)=0 := normSq_eq_zero.mpr rfl
    rw [hu,hfOrth,zero_smul,hz] at hf
    norm_num at hf
  refine ⟨E₀,E₁,g,f,hStrict,hg,hf,hfOrth,hgEig,hfEig,hgMin,?_⟩
  intro u hu
  have H' := hJMin u
  unfold energy at H' ⊢
  rw [hJH u hu] at H'
  exact H'

#print axioms actual_physical_two_lowest
end SAQG.Full.Dynamics.DoubleArm
