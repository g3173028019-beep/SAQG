import Gravity.MaterialNashTorusUnitInverse

/-! Actual pointwise reciprocal near any nonvanishing smooth reference
on the full torus. A p₀ neighborhood suffices and the all-grade change
is controlled by one high norm of the perturbation plus one low norm.
The constants depend on the chosen reference and fixed gap, not the
perturbing field's high grades. -/
noncomputable section
open UnitAddTorus
open scoped Topology ContDiff ComplexConjugate
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1300000

def actualTorusReciprocal {ι : Type*} [Fintype ι] (f : C(Torus ι,ℂ))
    (N : ∀ x,f x≠0) : C(Torus ι,ℂ) where
  toFun x := (f x)⁻¹
  continuous_toFun := f.continuous.inv₀ N

theorem actual_torus_reciprocal_smooth {ι : Type*} [Fintype ι] (f : C(Torus ι,ℂ))
    (N : ∀ x,f x≠0) (H : ContDiff ℝ ∞ (torusLift f)) :
    ContDiff ℝ ∞ (torusLift (actualTorusReciprocal f N)) := by
  change ContDiff ℝ ∞ (fun x => (torusLift f x)⁻¹)
  exact H.inv (fun x=>N (torusWrap x))

theorem actual_torus_reciprocal_real {ι : Type*} [Fintype ι] (f : C(Torus ι,ℂ))
    (N : ∀ x,f x≠0) (R : ∀ x,conj (f x)=f x) (x : Torus ι) :
    conj (actualTorusReciprocal f N x)=actualTorusReciprocal f N x := by
  change conj ((f x)⁻¹) = (f x)⁻¹
  rw [map_inv₀,R]

/-- This upper bound keeps visible exactly one independently measured
high norm of the perturbation or of the fixed reference reciprocal. -/
def nashReciprocalBound {ι : Type*} [Fintype ι] (ρ : ℝ) (k : ℕ)
    (r δ : C(Torus ι,ℂ)) : ℝ :=
  (2:ℝ)^k*(
    torusGrade k r * (nashInverseConstant 0 ρ * (2*torusGrade 0 r*torusGrade 0 δ)) +
    torusGrade 0 r * (nashInverseConstant k ρ *
      ((2:ℝ)^k*(torusGrade k r*torusGrade 0 δ+torusGrade 0 r*torusGrade k δ))))

theorem actual_torus_local_tame_reciprocal {d : ℕ}
    (f0 f : C(Torus (Fin (d+1)),ℂ)) (N0 : ∀ x,f0 x≠0)
    (S0 : ContDiff ℝ ∞ (torusLift f0)) (S : ContDiff ℝ ∞ (torusLift f))
    {ρ : ℝ} (ρ0 : 0≤ρ) (ρ1 : ρ<1)
    (B : 2*torusGrade 0 (actualTorusReciprocal f0 N0)*torusGrade 0 (f-f0)≤ρ) :
    ∃ N : ∀ x,f x≠0, ContDiff ℝ ∞ (torusLift (actualTorusReciprocal f N)) ∧ ∀ k : ℕ,
      torusGrade k (actualTorusReciprocal f N-actualTorusReciprocal f0 N0) ≤
        nashReciprocalBound ρ k (actualTorusReciprocal f0 N0) (f-f0) := by
  let r := actualTorusReciprocal f0 N0
  let δ := f-f0
  let u := r*δ
  let v := actualNeumannTail u
  have RS : ContDiff ℝ ∞ (torusLift r) := actual_torus_reciprocal_smooth f0 N0 S0
  have DS : ContDiff ℝ ∞ (torusLift δ) := S.sub S0
  have US : ContDiff ℝ ∞ (torusLift u) := RS.mul DS
  have UR := actual_classical_torus_has_all_spectral_grades u US
  have RR := actual_classical_torus_has_all_spectral_grades r RS
  have DR := actual_classical_torus_has_all_spectral_grades δ DS
  have P (k : ℕ) := (actual_torus_tame_product k r δ RR DR).2
  have U0 : torusGrade 0 u≤2*torusGrade 0 r*torusGrade 0 δ := by
    have J := P 0
    simp only [pow_zero,one_mul] at J
    change torusGrade 0 u≤_
    linarith
  have UB := U0.trans B
  have H := actual_neumann_tail_tame u UR ρ0 ρ1 UB
  have E (x : Torus (Fin (d+1))) : f x=f0 x*(1+u x) := by
    change f x=f0 x*(1+(f0 x)⁻¹*(f x-f0 x))
    field_simp [N0 x]
    ring
  have N (x : Torus (Fin (d+1))) : f x≠0 := by
    rw [E]
    exact mul_ne_zero (N0 x) (actual_neumann_inverse_readback u UR ρ1 UB x).1
  have Z : actualTorusReciprocal f N-r=r*v := by
    ext x
    have J := (actual_neumann_inverse_readback u UR ρ1 UB x).2
    change 1+v x=(1+u x)⁻¹ at J
    change (f x)⁻¹ - (f0 x)⁻¹ = (f0 x)⁻¹*v x
    rw [E,mul_inv_rev,← J]
    ring
  refine ⟨N,actual_torus_reciprocal_smooth f N S,fun k=>?_⟩
  change torusGrade k (actualTorusReciprocal f N-r)≤nashReciprocalBound ρ k r δ
  rw [Z]
  refine (actual_torus_tame_product k r v RR H.1).2.trans ?_
  have C (j : ℕ) : 0≤nashInverseConstant j ρ :=
    tsum_nonneg fun n=>mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg ρ0 _)
  have Rn (j : ℕ) : 0≤torusGrade j r := tsum_nonneg (torusGradeTerm_nonneg _ _)
  have V0 : torusGrade 0 v ≤ nashInverseConstant 0 ρ * (2*torusGrade 0 r*torusGrade 0 δ) :=
    (H.2 0).trans (mul_le_mul_of_nonneg_left U0 (C 0))
  have V (j : ℕ) : torusGrade j v ≤ nashInverseConstant j ρ *
      ((2:ℝ)^j*(torusGrade j r*torusGrade 0 δ+torusGrade 0 r*torusGrade j δ)) :=
    (H.2 j).trans (mul_le_mul_of_nonneg_left (P j) (C j))
  unfold nashReciprocalBound
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left V0 (Rn k)) (mul_le_mul_of_nonneg_left (V k) (Rn 0)))
    (by positivity)

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_reciprocal_smooth
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_reciprocal_real
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_local_tame_reciprocal
