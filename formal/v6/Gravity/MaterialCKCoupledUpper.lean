import Gravity.MaterialCKCoupledFormal
import Gravity.MaterialCKFormalScalar

/-! Literal common scalar upper on the finite coupled formal system.
The natural count k=(# tangential coordinates)*(# components) pays
for every derivative in the actual double sum. The sum of state
inputs is scaled by the tangential coordinate count so the same k
also occurs within the geometric positive source kernel. -/
open scoped BigOperators ENat
open MvPowerSeries
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

variable {σ κ : Type*} [DecidableEq σ] [Fintype σ] [Fintype κ]

def ckTangentialSum (t : σ) : MvPowerSeries σ ℝ :=
  ∑ i ∈ (Finset.univ : Finset σ).erase t, X i

def ckInputSum (t : σ) (κ : Type*) [Fintype κ] : MvPowerSeries (σ⊕κ) ℝ :=
  (∑ i ∈ (Finset.univ : Finset σ).erase t, X (Sum.inl i)) +
    C (((Finset.univ : Finset σ).erase t).card:ℝ) * (∑ α : κ, X (Sum.inr α))

def ckCommonUpper (t : σ) (c : ℝ) : CoupledQuasilinearSeries σ κ where
  source _ := C c * ckGeoFormal (ckInputSum t κ)
  coefficient _ _ _ := C c * ckGeoFormal (ckInputSum t κ)

def ckRowCount (t : σ) (κ : Type*) [Fintype κ] : ℝ :=
  (((Finset.univ : Finset σ).erase t).card:ℝ) * (Fintype.card κ:ℝ)

private theorem ck_tangent_sum_constant (t : σ) : constantCoeff (ckTangentialSum t)=0 := by
  simp [ckTangentialSum]

private theorem ck_tangent_sum_time_derivative (t : σ) : pderiv t (ckTangentialSum t)=0 := by
  unfold ckTangentialSum
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => pderiv_X_of_ne (Finset.ne_of_mem_erase hi)

private theorem ck_tangent_sum_space_derivative (t i : σ) (it : i≠t) :
    pderiv i (ckTangentialSum t)=1 := by
  unfold ckTangentialSum
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · exact pderiv_X_self
  · intro j _ hj
    exact pderiv_X_of_ne hj
  · intro H
    exact (H (Finset.mem_erase.2 ⟨it,Finset.mem_univ _⟩)).elim

private theorem ck_input_sum_constant (t : σ) :
    constantCoeff (ckInputSum t κ)=0 := by simp [ckInputSum]

private theorem ck_apply_input_sum_constant_vector (t : σ)
    (u : MvPowerSeries σ ℝ) (u0 : constantCoeff u=0) :
    subst (ckArguments (fun _ : κ => u)) (ckInputSum t κ) =
      ckTangentialSum t + C (ckRowCount t κ)*u := by
  let a := ckArguments (fun _ : κ => u)
  have A : ∀ i, constantCoeff (a i)=0 := by
    intro i
    cases i <;> simp [a,ckArguments,u0]
  let h := hasSubst_of_constantCoeff_zero A
  change subst a (ckInputSum t κ) = _
  rw [← substAlgHom_apply h]
  unfold ckInputSum ckTangentialSum ckRowCount
  simp only [map_add,map_mul,map_sum,substAlgHom_X]
  rw [substAlgHom_apply,subst_C]
  change (∑ i ∈ Finset.univ.erase t, X i) +
    C (((Finset.univ : Finset σ).erase t).card:ℝ) * (∑ _ : κ, u) = _
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← map_natCast C,← mul_assoc,← map_mul]

omit [Fintype σ] in
private theorem ck_formal_tangent_equal (t i j : σ) (it : i≠t) (jt : j≠t)
    (z : MvPowerSeries σ ℝ) (z0 : constantCoeff z=0)
    (zi : pderiv i z=1) (zj : pderiv j z=1) (c k : ℝ) :
    pderiv i (ckScalarFormal t z c k)=pderiv j (ckScalarFormal t z c k) := by
  let u := ckScalarFormal t z c k
  have u0 : constantCoeff u=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact ck_scalar_formal_initial_slice_zero t z c k 0 rfl
  let B := 1-z-2*C k*u
  have B0 : constantCoeff B=1 := by simp [B,z0,u0]
  have Bne : B≠0 := by intro T; simp [T] at B0
  have U : (1-z)*u-C k*u^2=C c*X t := ck_scalar_formal_quadratic_identity t z z0 c k
  have P (l : σ) (lt : l≠t) (zl : pderiv l z=1) : B*pderiv l u=u := by
    have K := congrArg (pderiv l) U
    simp only [map_sub,Derivation.leibniz,pderiv_one,pderiv_C,pderiv_X_of_ne (Ne.symm lt),
      zl,smul_eq_mul,pow_two] at K
    unfold B
    linear_combination K
  exact mul_left_cancel₀ Bne ((P i it zi).trans (P j jt zj).symm)

theorem actual_ck_common_scalar_upper_fixes_coupled_picard
    (t i : σ) (it : i≠t) (c : ℝ) :
    let u := ckScalarFormal t (ckTangentialSum t) c (ckRowCount t κ)
    let v : FormalVector σ κ := fun _ => u
    formalQPicard t (ckCommonUpper t c) v=v := by
  intro u v
  let k := ckRowCount t κ
  let a := ckArguments v
  let g := ckGeoFormal (ckTangentialSum t+C k*u)
  have Z : ZeroNormalSlice t v := fun _ d h =>
    ck_scalar_formal_initial_slice_zero t (ckTangentialSum t) c k d h
  have u0 : constantCoeff u=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact ck_scalar_formal_initial_slice_zero t _ c k 0 rfl
  have a0 : ∀ index, constantCoeff (a index)=0 := by
    intro index
    cases index <;> simp [a,ckArguments,v,u0]
  let H := hasSubst_of_constantCoeff_zero a0
  have E : subst a (C c*ckGeoFormal (ckInputSum t κ)) = C c*g := by
    rw [subst_mul H, subst_C,
      ck_geo_subst_exact a a0 _ (ck_input_sum_constant t),
      ck_apply_input_sum_constant_vector t u u0]
  have normal := ck_scalar_formal_exact_differential_equation t i it (ckTangentialSum t)
    (ck_tangent_sum_constant t) (ck_tangent_sum_time_derivative t)
    (ck_tangent_sum_space_derivative t i it) c k
  have right (α : κ) : formalQRight t (ckCommonUpper t c) v α=pderiv t u := by
    change subst a (C c*ckGeoFormal (ckInputSum t κ))+
      ∑ j ∈ (Finset.univ : Finset σ).erase t,
        ∑ _ : κ, subst a (C c*ckGeoFormal (ckInputSum t κ)) * pderiv j u = _
    rw [E]
    have eq (j : σ) (hj : j∈(Finset.univ : Finset σ).erase t) : pderiv j u=pderiv i u :=
      ck_formal_tangent_equal t j i (Finset.ne_of_mem_erase hj) it _
        (ck_tangent_sum_constant t) (ck_tangent_sum_space_derivative t j (Finset.ne_of_mem_erase hj))
        (ck_tangent_sum_space_derivative t i it) c k
    have S : (∑ j ∈ (Finset.univ : Finset σ).erase t,
        ∑ _ : κ, C c*g * pderiv j u) =
        ∑ _ ∈ (Finset.univ : Finset σ).erase t, ∑ _ : κ, C c*g * pderiv i u :=
      Finset.sum_congr rfl (fun _ hj => by rw [eq _ hj])
    rw [S]
    change pderiv t u = C c*g*(1+C k*pderiv i u) at normal
    rw [normal]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold k ckRowCount
    rw [map_mul,map_natCast,map_natCast]
    ring
  funext α
  change timePrimitive t (formalQRight t (ckCommonUpper t c) v α)=u
  rw [right]
  exact normal_primitive_of_derivative_zero_face t u (Z α)

theorem actual_ck_formal_coupled_limit_bounded_by_constructed_scalar
    (t i : σ) (it : i≠t) (c : ℝ) (hc : 0≤c) (F : CoupledQuasilinearSeries σ κ)
    (S : ∀ α, CoeffMajorized (F.source α) ((ckCommonUpper t c).source α))
    (B : ∀ α j β, CoeffMajorized (F.coefficient α j β) ((ckCommonUpper t c).coefficient α j β)) :
    ∀ α, CoeffMajorized (actualFormalCoupledLimit t F α)
      (ckScalarFormal t (ckTangentialSum t) c (ckRowCount t κ)) := by
  let z := ckTangentialSum t
  let k := ckRowCount t κ
  let u := ckScalarFormal t z c k
  let v : FormalVector σ κ := fun _ => u
  have V : ZeroNormalSlice t v := fun _ d h => ck_scalar_formal_initial_slice_zero t z c k d h
  have zp : ∀ d, 0≤coeff d z := by
    intro d
    unfold z ckTangentialSum
    rw [map_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [coeff_X]
    split_ifs <;> positivity
  have U := ck_scalar_formal_coefficients_nonnegative t z (ck_tangent_sum_constant t)
    zp c k hc (by unfold k ckRowCount; positivity)
  exact actual_coupled_formal_solution_is_majorized t F (ckCommonUpper t c) v V (fun _ => U) S B
    (actual_ck_common_scalar_upper_fixes_coupled_picard t i it c)

end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.actual_ck_common_scalar_upper_fixes_coupled_picard
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_ck_formal_coupled_limit_bounded_by_constructed_scalar
