import Gravity.MaterialNashTorusActualShift

/-! Actual scalar ψ-composition on the auxiliary torus with one high
norm for every spatial order. The bounds are for literal lift derivatives,
with one fixed extra Fourier order on the displacement. This is not yet
Fréchet smoothness of the composition map between spaces. -/
noncomputable section
open Finset Function UnitAddTorus
open scoped BigOperators Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "T" => Torus ι
local notation "X" => Plane ι

private theorem absorb_high_grade (L A C : ℝ) (L0 : 0<L) (k j : ℕ)
    (H : C≤L^k*A) : L^j*A+(L^j/L^k)*C≤2*A*L^j := by
  have P : 0≤L^j/L^k := by positivity
  calc
    _ ≤ L^j*A+(L^j/L^k)*(L^k*A) := add_le_add_right (mul_le_mul_of_nonneg_left H P) _
    _ = _ := by field_simp [ne_of_gt L0]; ring

theorem actual_torus_composition_smooth (f : C(T,ℂ)) (F : TorusRapid f)
    (u : ι→C(T,ℂ)) (U : ∀ i,TorusRapid (u i)) :
    ContDiff ℝ ∞ (torusLift (actualTorusComposition f u)) := by
  rw [actual_torus_composition_lift]
  exact (actual_torus_rapid_classically_smooth f F).1.comp (actual_shift_lift_smooth u U)

def tameCompositionConstant (k : ℕ) (B : ℝ) : ℝ :=
  (Fintype.card (OrderedFinpartition k):ℝ)*2*(2*B)^k*(2*Real.pi)^(k+k)

theorem actual_torus_tame_composition (f : C(T,ℂ)) (F : TorusRapid f)
    (u : ι→C(T,ℂ)) (U : ∀ i,TorusRapid (u i)) (k : ℕ) (K : 0<k) (x : X) :
    ‖iteratedFDeriv ℝ k (torusLift (actualTorusComposition f u)) x‖ ≤
      tameCompositionConstant k (torusVectorBudget u 1) *
       (torusScalarBudget f k + torusScalarBudget f 0 * torusVectorBudget u (1+k)) := by
  let A := torusScalarBudget f 0
  let Ah := torusScalarBudget f k
  let B := torusVectorBudget u 1
  let Bh := torusVectorBudget u (1+k)
  let Q : ℝ := 2*Real.pi
  have A1 : 1≤A := torusScalarBudget_ge_one f 0
  have Ah1 : 1≤Ah := torusScalarBudget_ge_one f k
  have B1 : 1≤B := torusVectorBudget_ge_one u 1
  have Bh1 : 1≤Bh := torusVectorBudget_ge_one u (1+k)
  have A0 : 0<A := zero_lt_one.trans_le A1
  have B0 : 0<B := zero_lt_one.trans_le B1
  have Q1 : 1≤Q := by dsimp [Q]; linarith [Real.pi_gt_three]
  obtain ⟨L,L1,LE,AH,BH⟩ := actual_common_tame_frequency_scale A Ah B Bh A0 B0 k K
  have L0 : 0<L := zero_lt_one.trans_le L1
  have V (j : ℕ) (J : j≤k) : torusScalarBudget f j≤2*A*L^j :=
    (actual_torus_scalar_budget_split f F j k J L L1).trans (absorb_high_grade L A Ah L0 k j AH)
  have W (j : ℕ) (J : 1≤j) (J' : j≤k) : torusVectorBudget u j≤2*B*L^(j-1) := by
    have C : 1+(j-1)=j := by omega
    calc
      _ = torusVectorBudget u (1+(j-1)) := by rw [C]
      _ ≤ L^(j-1)*B+(L^(j-1)/L^k)*Bh :=
        actual_torus_vector_budget_split u U (j-1) k (by omega) L L1
      _ ≤ _ := absorb_high_grade L B Bh L0 k (j-1) BH
  have Outer (j : ℕ) (J : j≤k) :
      ‖iteratedFDeriv ℝ j (torusLift f) (shiftedLift u x)‖≤(2*A)*Q^j*L^j := by
    have R := (actual_torus_rapid_classically_smooth f F).2 j (shiftedLift u x)
    have N : torusGrade j f≤torusScalarBudget f j :=
      le_add_of_nonneg_left zero_le_one
    calc
      _ ≤ Q^j*torusGrade j f := R
      _ ≤ Q^j*(2*A*L^j) :=
        mul_le_mul_of_nonneg_left (N.trans (V j J)) (pow_nonneg (zero_le_one.trans Q1) _)
      _ = _ := by ring
  have Inner (j : ℕ) (J : 1≤j) (J' : j≤k) :
      ‖iteratedFDeriv ℝ j (shiftedLift u) x‖≤(2*B)*Q^j*L^(j-1) := by
    calc
      _ ≤ Q^j*torusVectorBudget u j := actual_shift_lift_derivative_bound u U j J x
      _ ≤ Q^j*(2*B*L^(j-1)) :=
        mul_le_mul_of_nonneg_left (W j J J') (pow_nonneg (zero_le_one.trans Q1) _)
      _ = _ := by ring
  have H := actual_balanced_faa_di_bruno (shiftedLift u) (torusLift f)
    (actual_shift_lift_smooth u U) (actual_torus_rapid_classically_smooth f F).1
    k x (2*A) (2*B) Q L (by positivity) (by linarith) Q1 L1 Outer Inner
  have LL : A*L^k≤Ah+A*Bh := by
    have AhA : A≤Ah := add_le_add_right (torus_grade_mono 0 k (Nat.zero_le k) f F) 1
    have H1 : 1≤Ah/A := (le_div_iff₀ A0).2 (by rwa [one_mul])
    have H2 : Bh/B≤Bh := (div_le_iff₀ B0).2
      (le_mul_of_one_le_right (zero_le_one.trans Bh1) B1)
    rw [LE,max_eq_right (H1.trans (le_max_left _ _))]
    calc
      _ ≤ A*(Ah/A+Bh) := mul_le_mul_of_nonneg_left
        (max_le (le_add_of_nonneg_right (zero_le_one.trans Bh1))
          (H2.trans (le_add_of_nonneg_left (zero_le_one.trans H1)))) A0.le
      _ = _ := by field_simp [A0.ne']
  rw [actual_torus_composition_lift]
  apply H.trans
  change _ ≤ (Fintype.card (OrderedFinpartition k):ℝ)*2*(2*B)^k*Q^(k+k)*(Ah+A*Bh)
  calc
    _ = ((Fintype.card (OrderedFinpartition k):ℝ)*2*(2*B)^k*Q^(k+k))*(A*L^k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left LL (by positivity)

theorem actual_torus_composition_zero_bound (f : C(T,ℂ)) (F : TorusRapid f)
    (u : ι→C(T,ℂ)) (x : X) :
    ‖iteratedFDeriv ℝ 0 (torusLift (actualTorusComposition f u)) x‖ ≤ torusGrade 0 f := by
  rw [norm_iteratedFDeriv_zero,actual_torus_composition_lift,Function.comp_apply]
  simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using
    (actual_torus_rapid_classically_smooth f F).2 0 (shiftedLift u x)

theorem original_four_torus_tame_spatial_composition
    (f : C(Torus (Fin 4),ℂ)) (F : ContDiff ℝ ∞ (torusLift f))
    (u : Fin 4→C(Torus (Fin 4),ℂ)) (U : ∀ i,ContDiff ℝ ∞ (torusLift (u i)))
    (k : ℕ) (K : 0<k) (x : Plane (Fin 4)) :
    ‖iteratedFDeriv ℝ k (torusLift (actualTorusComposition f u)) x‖ ≤
      tameCompositionConstant k (torusVectorBudget u 1) *
       (torusScalarBudget f k + torusScalarBudget f 0 * torusVectorBudget u (1+k)) :=
  actual_torus_tame_composition f (actual_classical_torus_has_all_spectral_grades (d:=3) f F)
    u (fun i=>actual_classical_torus_has_all_spectral_grades (d:=3) (u i) (U i)) k K x

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_composition_smooth
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_tame_composition
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_composition_zero_bound
#print axioms SAQG.Sections.Gravity.MaterialNash.original_four_torus_tame_spatial_composition
