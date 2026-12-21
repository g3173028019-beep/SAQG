import CK.InputNormalize
/-! Match the actual source/transport coefficient bound to the existing
scalar comparison. The printed autonomous upper counts all tangential
and state variables, but cannot dominate an explicit time monomial. -/
namespace SAQG.Sections.Gravity.MaterialCK
open Finset Finsupp MvPowerSeries
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

private theorem geo_equation {ι : Type*} [DecidableEq ι]
    (z : MvPowerSeries ι ℝ) (Z : constantCoeff z=0) :
    (1-z)*ckGeoFormal z=1 := by
  have J : ckGeoBase*(1-PowerSeries.X)=(1:PowerSeries ℝ) := by
    simpa [ckGeoBase] using (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one (S:=ℝ) (d:=0))
  have H := hasSubst_of_constantCoeff_zero (a:=fun _ : Unit=>z) fun _=>Z
  change ckGeoBase*(1-X ())=(1:PowerSeries ℝ) at J
  have F := congrArg (substAlgHom H) J
  simp only [map_mul,map_sub,map_one,substAlgHom_X] at F
  simpa [ckGeoFormal,substAlgHom_apply,mul_comm] using F

private theorem geo_nonnegative {ι : Type*} [DecidableEq ι]
    (z : MvPowerSeries ι ℝ) (Z : constantCoeff z=0) (G : ∀ d,0≤coeff d z) :
    ∀ d,0≤coeff d (ckGeoFormal z) := by
  have G' : CoeffMajorized z z := fun d=>(abs_of_nonneg (G d)).le
  have H : CoeffMajorized ckGeoBase ckGeoBase := by
    intro d
    have en : d=single () (d ()) := by ext;simp
    rw [en]
    change |PowerSeries.coeff (d ()) ckGeoBase|≤PowerSeries.coeff (d ()) ckGeoBase
    simp [ckGeoBase]
  exact (H.subst (fun _ : Unit=>G') (fun _=>Z) (fun _=>Z)).upper_nonnegative

private theorem input_constant_zero (t : σ) : constantCoeff (ckInputSum t κ)=0 := by simp [ckInputSum]
private theorem input_nonnegative (t : σ) (d : (σ⊕κ)→₀ℕ) : 0≤coeff d (ckInputSum t κ) := by
  unfold ckInputSum
  simp only [map_add,coeff_C_mul,map_sum]
  have X₀ (i : σ⊕κ) : 0≤coeff d (X i : MvPowerSeries (σ⊕κ) ℝ) := by rw [coeff_X];split <;> norm_num
  exact add_nonneg (sum_nonneg fun _ _=>X₀ _) (mul_nonneg (by positivity) (sum_nonneg fun _ _=>X₀ _))

private theorem input_has_every_active_linear {t i₀ : σ} (it : i₀≠t) (a : σ⊕κ) (A : a≠Sum.inl t) :
    1≤coeff (single a 1) (ckInputSum t κ) := by
  have Q : (1:ℝ)≤((univ : Finset σ).erase t).card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨i₀,Finset.mem_erase.mpr ⟨it,Finset.mem_univ _⟩⟩)
  unfold ckInputSum
  simp only [map_add,coeff_C_mul,map_sum,coeff_index_single_X]
  cases a with
  | inl i =>
    have E : i≠t := fun h=>A (congrArg Sum.inl h)
    have L : i∈(univ :Finset σ).erase t:=mem_erase.mpr ⟨E,mem_univ _⟩
    have V : (∑ j ∈ (univ : Finset σ).erase t, if Sum.inl i=(Sum.inl j:σ⊕κ) then (1:ℝ) else 0)=1 := by
      rw [Finset.sum_eq_single i];simp
      · intro j _ J;simp [Ne.symm J]
      · intro J;exact (J L).elim
    simp [V,E]
  | inr i =>
    have V : (∑ j : κ, if Sum.inr i=(Sum.inr j:σ⊕κ) then (1:ℝ) else 0)=1 := by
      rw [Finset.sum_eq_single i];simp
      · intro j _ J;simp [Ne.symm J]
      · simp
    simpa [V] using Q

theorem ck_common_upper_geo_coefficient_floor {t i₀ : σ} (it : i₀≠t)
    (d : (σ⊕κ)→₀ℕ) (D : d (Sum.inl t)=0) : 1≤coeff d (ckGeoFormal (ckInputSum t κ)) := by
  let z:=ckInputSum t κ
  let g:=ckGeoFormal z
  have G := geo_equation z (input_constant_zero t)
  have E : g=1+z*g := by linear_combination G
  have B := geo_nonnegative z (input_constant_zero t) (input_nonnegative t)
  have main (n : ℕ) : ∀ d : (σ⊕κ)→₀ℕ, coordinateDegree d=n → d (Sum.inl t)=0 → 1≤coeff d g := by
    induction n with
    | zero =>
      intro d N _
      have Y : d=0 := (Finsupp.degree_eq_zero_iff d).mp (by
        simpa [coordinateDegree,Finsupp.weight_apply,Finsupp.degree_apply,Finsupp.sum] using N)
      subst d
      have H := congrArg constantCoeff E
      simp only [map_add,map_one,map_mul,input_constant_zero,z,zero_mul,add_zero] at H
      rw [coeff_zero_eq_constantCoeff_apply,H]
    | succ n IH =>
      intro d N D
      have U : d≠0 := by intro q;subst d;simp [coordinateDegree] at N
      have Pos : ∃ a : σ⊕κ,0<d a := by
        by_contra! h;apply U;ext a;exact Nat.eq_zero_of_le_zero (h a)
      obtain ⟨a,A⟩:=Pos
      have Nt : a≠Sum.inl t := by intro Q;subst a;omega
      let e : (σ⊕κ)→₀ℕ := single a 1
      have ed : e≤d := by
        intro s;by_cases H : s=a
        · subst s;simpa [e] using (Nat.succ_le_of_lt A)
        · have H' : a≠s:=Ne.symm H
          change Finsupp.single a 1 s≤d s
          rw [Finsupp.single_eq_of_ne H];exact Nat.zero_le _
      have J : e+(d-e)=d := add_tsub_cancel_of_le ed
      have J' := congrArg coordinateDegree J
      simp only [coordinateDegree,map_add] at J'
      have en : coordinateDegree e=1 := by simp [e,coordinateDegree,Finsupp.weight_single]
      have K : coordinateDegree (d-e)=n := by
        change coordinateDegree e+coordinateDegree (d-e)=coordinateDegree d at J'
        rw [en,N] at J';omega
      have δ : (d-e) (Sum.inl t)=0 := by rw [Finsupp.tsub_apply,D];simp
      have H : 1≤coeff (d-e) g:=IH _ K δ
      have zz : CoeffMajorized (X a) z := by
        intro k;rw [coeff_X]
        by_cases Y : k=single a 1
        · rw [ite_eq_left Y,abs_one,Y];exact input_has_every_active_linear it a Nt
        · rw [ite_eq_right Y,abs_zero];exact input_nonnegative t k
      have gg : CoeffMajorized g g := fun k=>(abs_of_nonneg (B k)).le
      have MM := zz.mul gg d
      have E' : X a=(monomial e 1 : MvPowerSeries (σ⊕κ) ℝ) := rfl
      rw [E',coeff_monomial_mul,ite_eq_left ed,one_mul,abs_of_nonneg (B (d-e))] at MM
      have Q : coeff d g=coeff d (1+z*g) := congrArg (coeff d) E
      rw [map_add,coeff_one,ite_eq_right U,zero_add] at Q
      exact H.trans (MM.trans_eq Q.symm)
  exact main (coordinateDegree d) d rfl D

theorem common_upper_consumes_normalized_autonomous_input {t i₀ : σ} (it : i₀≠t)
    (F : CoupledQuasilinearSeries σ κ) (C : ℝ) (C₀ : 0≤C)
    (H : ∀ α d, |coeff d (F.source α)|≤C)
    (K : ∀ α j β d, |coeff d (F.coefficient α j β)|≤C)
    (Hs : ∀ α d, d (Sum.inl t)≠0→coeff d (F.source α)=0)
    (Ks : ∀ α j β d,d (Sum.inl t)≠0→coeff d (F.coefficient α j β)=0) :
    (∀ α,CoeffMajorized (F.source α) ((ckCommonUpper t C).source α)) ∧
      ∀ α j β,CoeffMajorized (F.coefficient α j β) ((ckCommonUpper t C).coefficient α j β) := by
  have E (p : MvPowerSeries (σ⊕κ) ℝ) (A : ∀ d,|coeff d p|≤C)
      (B : ∀ d,d (Sum.inl t)≠0→coeff d p=0) : CoeffMajorized p (MvPowerSeries.C C*ckGeoFormal (ckInputSum t κ)) := by
    intro d;rw [coeff_C_mul]
    by_cases D : d (Sum.inl t)=0
    · exact (A d).trans (le_mul_of_one_le_right C₀ (ck_common_upper_geo_coefficient_floor it d D))
    · rw [B d D,abs_zero]
      exact mul_nonneg C₀ (geo_nonnegative _ (input_constant_zero t) (input_nonnegative t) d)
  exact ⟨fun α=>E _ (H α) (Hs α),fun α j β=>E _ (K α j β) (Ks α j β)⟩
#print axioms ck_common_upper_geo_coefficient_floor
#print axioms common_upper_consumes_normalized_autonomous_input
end
end SAQG.Sections.Gravity.MaterialCK
