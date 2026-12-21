import Dynamics.ShearCommutingFirstMoment
import Dynamics.ShearCommutingMoments
import Dynamics.ShearMassWave

/-! Instantiate the positive relative-energy and wave operator on the
same measured all-level commuting law and solve the held variation
directly in that Hilbert form domain. This is independent of the
matched-pair exposure's separate first moment proof. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 520000

private instance shear_realized_finite (P : PositiveShearMeasure) : IsFiniteMeasure P.mu := P.finite

private theorem shear_l2_integral_eq (P : PositiveShearMeasure) (Y : ShearL2 P) :
    (∫ s, (Y s)^2 ∂P.mu)=‖Y‖^2 := by
  have E := real_inner_self_eq_norm_sq Y
  rw [MeasureTheory.L2.inner_def] at E
  simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using E

private theorem shear_held_hilbert_read (P : PositiveShearMeasure) (z h : ℝ) (j : ShearL2 P) :
    Integrable (fun s=>heldLocal z h s (energyRelative P j s)) P.mu ∧
      P.action z h (energyRelative P j)=z*‖shearDisplacementL P (h,j)‖^2+‖j‖^2 := by
  let Y := shearDisplacementL P (h,j)
  have E : (fun s=>heldLocal z h s (energyRelative P j s))=ᵐ[P.mu]
      (fun s=>z*(Y s)^2+s*(energyRelative P j s)^2) := by
    filter_upwards [shear_displacement_read P (h,j),energy_relative_ae P j] with s D E
    change Y s=h+(Real.sqrt s)⁻¹*j s at D
    unfold heldLocal
    rw [D,E]
  have YI := (Lp.memLp Y).integrable_sq.const_mul z
  obtain ⟨JI,J⟩ := shear_energy_graph_relative_form P j
  refine ⟨(YI.add JI).congr E.symm,?_⟩
  unfold PositiveShearMeasure.action
  rw [integral_congr_ae E,integral_add YI JI,integral_const_mul,shear_l2_integral_eq,J]

private theorem shear_optimal_j_mem (P : PositiveShearMeasure) (z h : ℝ) (Z : 0≤z) :
    MemLp (fun s=>Real.sqrt s*transverseAt z h s) 2 P.mu := by
  refine (memLp_two_iff_integrable_sq
    (show Measurable (fun s=>Real.sqrt s*transverseAt z h s) by unfold transverseAt; fun_prop).aestronglyMeasurable).2 ?_
  refine (optimal_integrable P z h Z).mono'
    (show Measurable (fun s=>(Real.sqrt s*transverseAt z h s)^2) by unfold transverseAt; fun_prop).aestronglyMeasurable ?_
  filter_upwards [P.gap] with s S
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow,Real.sq_sqrt (P.gap_pos.trans_le S).le]
  unfold heldLocal
  exact le_add_of_nonneg_left (mul_nonneg Z (sq_nonneg _))

private theorem actual_shear_held_form_min (P : PositiveShearMeasure) (z h : ℝ) (Z : 0≤z) :
    ∃ j₀ : ShearL2 P, ⇑(energyRelative P j₀)=ᵐ[P.mu] transverseAt z h ∧
      z*‖shearDisplacementL P (h,j₀)‖^2+‖j₀‖^2=z*P.response z*h^2 ∧
      ∀ j : ShearL2 P,
        z*P.response z*h^2≤z*‖shearDisplacementL P (h,j)‖^2+‖j‖^2 ∧
        (z*‖shearDisplacementL P (h,j)‖^2+‖j‖^2=z*P.response z*h^2 → j=j₀) := by
  let f := fun s => Real.sqrt s*transverseAt z h s
  have H : MemLp f 2 P.mu := shear_optimal_j_mem P z h Z
  let j₀ := H.toLp f
  have A : ⇑(energyRelative P j₀)=ᵐ[P.mu] transverseAt z h := by
    filter_upwards [energy_relative_ae P j₀,H.coeFn_toLp,P.gap] with s E F S
    change j₀ s=f s at F
    rw [E,F]
    unfold f
    rw [←mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.2 (P.gap_pos.trans_le S)).ne',one_mul]
  have B : P.action z h (energyRelative P j₀)=z*P.response z*h^2 := by
    rw [←optimal_action P z h Z]
    apply integral_congr_ae
    exact A.mono fun s e=>congrArg (heldLocal z h s) e
  refine ⟨j₀,A,(shear_held_hilbert_read P z h j₀).2.symm.trans B,fun j=>?_⟩
  obtain ⟨I,J⟩ := shear_held_hilbert_read P z h j
  refine ⟨(optimal_preparation P z h Z _ I).trans_eq J,fun E=>?_⟩
  have C := optimal_unique P z h Z _ I (J.trans E)
  apply Lp.ext
  filter_upwards [C,A,energy_relative_ae P j,energy_relative_ae P j₀,P.gap] with s C A H K S
  apply mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.2 (P.gap_pos.trans_le S)).ne')
  exact H.symm.trans (C.trans (A.symm.trans K))

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem actual_commuting_realized_closed_positive_dynamics (m : ι→ℝ) (M x a b δ : ℝ)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (MP : ∀ i,δ≤m i) :
    let P := commutingPhysicalShear m M x a b δ M0.le X D MP
    0<P.mass ∧ P.mass=commutingGuideF m M x a b ∧
      Function.Injective (shearDisplacementL P) ∧ DenseRange (shearDisplacementL P) ∧
      IsClosed (Set.range (shearEnergyGraph P)) ∧ IsSelfAdjoint (shearMassOperator P) ∧
      Module.finrank ℝ (shearCommonLine P)=1 := by
  let P := commutingPhysicalShear m M x a b δ M0.le X D MP
  have I := actual_full_commuting_first_moment_not_integrable m M x a b δ M0 X A B D MP
  have U : P.mu≠0 := by
    intro Z
    apply I
    change Integrable (fun s : ℝ=>s) P.mu
    rw [Z]
    exact integrable_zero_measure
  have F : 0<P.mass := ENNReal.toReal_pos (Measure.measure_univ_pos.2 U).ne' (measure_ne_top _ _)
  exact ⟨F,commuting_physical_budget m M x a b δ M0.le X D MP,
    shear_unique_decomposition_if_first_moment_infinite P I,shear_displacement_domain_dense P,
    shear_common_energy_form_closed P F,shear_mass_operator_self_adjoint P F,
    shear_common_line_has_one_dimension P F⟩

omit [Nonempty ι] in
theorem actual_commuting_realized_held_minimizer (m : ι→ℝ) (M x a b δ z h : ℝ)
    (M0 : 0≤M) (X : 0≤x) (D : 0<δ) (MP : ∀ i,δ≤m i) (Z : 0≤z) :
    let P := commutingPhysicalShear m M x a b δ M0 X D MP
    ∃ j₀ : ShearL2 P, ⇑(energyRelative P j₀)=ᵐ[P.mu] transverseAt z h ∧
      z*‖shearDisplacementL P (h,j₀)‖^2+‖j₀‖^2=
        z*(∫ u,commutingGuideF m M (x+parameterFraction u*z) a b ∂parameterMeasure)*h^2 ∧
      ∀ j : ShearL2 P, z*P.response z*h^2≤z*‖shearDisplacementL P (h,j)‖^2+‖j‖^2 ∧
        (z*‖shearDisplacementL P (h,j)‖^2+‖j‖^2=z*P.response z*h^2 → j=j₀) := by
  intro P
  obtain ⟨j,A,B,C⟩ := actual_shear_held_form_min P z h Z
  refine ⟨j,A,?_,C⟩
  rw [B]
  rw [show P.response z=_ from commuting_physical_transfer m M x a b δ z M0 X D MP Z]

#print axioms actual_commuting_realized_closed_positive_dynamics
#print axioms actual_commuting_realized_held_minimizer
end
end SAQG.Full.Dynamics
