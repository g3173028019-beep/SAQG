import Gravity.MaterialNashJetCoefficients

/-! One low Fourier ball keeps every registered actual derivative jet
inside a compact regular tube. No pointwise re-selection of radii,
uniform derivative estimate, or artificial global nonvanishing. -/
noncomputable section
open Set UnitAddTorus
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1150000

variable {d : ℕ}
local notation "ι" => Fin (d+1)
variable {I J : Type*} [Fintype I] [Fintype J]

theorem original_affine_physical_jet_point_margin
    (background : TorusChannels ι J) (word : J→List ι) (pick : J→I)
    (order b : ℕ) (O : ∀ j,(word j).length≤order) (OB : order≤b)
    (x : RapidChannels ι I) (z : Plane ι) :
    ‖realJetReadout (affinePhysicalJet background word pick x) z-realJetReadout background z‖≤
      (2*Real.pi)^order*srGrade b 0 x := by
  have P : 0≤(2*Real.pi)^order := by positivity [Real.pi_pos]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg P (sr_grade_nonneg _ _ _))).2
  intro j
  let X := rapidCoordinate x (pick j)
  let D := actualTorusMixed (word j) X
  have Q : torusGrade (word j).length X.val≤srGrade b 0 x := by
    exact (torus_grade_mono (word j).length (b+0) (by have := O j; omega) _ (x.2 (pick j))).trans
      (original_channel_grade_controls_each b 0 x.1 (pick j))
  have T : ‖torusLift D.val z‖≤(2*Real.pi)^order*srGrade b 0 x := by
    apply (ContinuousMap.norm_coe_le_norm D.val (torusWrap z)).trans
    apply (actual_torus_sup_le_grade_zero D.val
      (actual_classical_torus_has_all_spectral_grades D.val D.property)).trans
    refine (actual_torus_mixed_grade_shift X (word j) 0).trans ?_
    simp only [Nat.zero_add]
    exact mul_le_mul (pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) (O j)) Q
      (tsum_nonneg (torusGradeTerm_nonneg _ _)) P
  have E : (realJetReadout (affinePhysicalJet background word pick x) z-
      realJetReadout background z) j=(torusLift D.val z).re := by
    change ((torusLift (background j+D.val) z).re-(torusLift (background j) z).re)=_
    change ((torusLift (background j) z+torusLift D.val z).re-
      (torusLift (background j) z).re)=_
    rw [Complex.add_re,add_sub_cancel_left]
  rw [E,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans T

theorem original_open_low_grade_keeps_actual_jet_regular
    (background : TorusChannels ι J) (word : J→List ι) (pick : J→I)
    (order b : ℕ) (O : ∀ j,(word j).length≤order) (OB : order≤b)
    (U : Set (J→ℝ)) (UO : IsOpen U)
    (HU : ∀ z : Torus ι,(fun j=>(background j z).re)∈U) :
    ∃ r>0,∃ K : Set (J→ℝ),IsCompact K ∧ K⊆U ∧
      ∀ x : RapidChannels ι I,srGrade b 0 x<r →
        ∀ z,realJetReadout (affinePhysicalJet background word pick x) z∈K := by
  let B : Torus ι→(J→ℝ) := fun z j=>(background j z).re
  let K₀ := Set.range B
  have C : IsCompact K₀ := isCompact_range (continuous_pi fun j=>
    Complex.continuous_re.comp (background j).continuous)
  have KU : K₀⊆U := by rintro _ ⟨x,rfl⟩; exact HU x
  obtain ⟨η,η₀,E⟩ := C.exists_cthickening_subset_open UO KU
  let P := (2*Real.pi)^order
  have P₀ : 0<P := by dsimp [P]; positivity [Real.pi_pos]
  let r := η/P
  refine ⟨r,div_pos η₀ P₀,Metric.cthickening η K₀,C.cthickening,E,?_⟩
  intro x X z
  let y := realJetReadout background z
  have Y : y∈K₀ := ⟨torusWrap z,rfl⟩
  apply Metric.mem_cthickening_of_dist_le _ y η K₀ Y
  rw [dist_eq_norm]
  have H := original_affine_physical_jet_point_margin background word pick order b O OB x z
  exact H.trans (by
    have Z := mul_lt_mul_of_pos_left X P₀
    have Q : P*r=η := by dsimp only [r]; field_simp
    exact le_of_lt (Q ▸ Z))

#print axioms original_affine_physical_jet_point_margin
#print axioms original_open_low_grade_keeps_actual_jet_regular
end SAQG.Sections.Gravity.MaterialNash
