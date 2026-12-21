import Gravity.Section27PillowCentredRHS

/-! Actual physical cap germs from the same original real torus
inverse, not from unrelated local particular solutions. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Filter Complex Function Laplacian
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 900000
local instance pillowGermsMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen

private def twicePillowCentre (w : Bool×Bool) : Wave :=
  ![if w.1 then 1 else 0,if w.2 then 1 else 0]

private theorem twicePillowCentre_eq (w : Bool×Bool) :
    lattice (twicePillowCentre w)= (2:ℝ) • pillowPlaneCentre w := by
  funext i
  rcases w with ⟨a,b⟩
  cases a <;> cases b <;> fin_cases i <;>
    norm_num [lattice,twicePillowCentre,pillowPlaneCentre,pillowCornerCentreCoord]

theorem actual_branch_frame_even_for_lattice_inverse (U : Plane→ℝ)
    (P : LatticePeriodic U) (E : ∀ x, U (-x)=U x) (w : Bool×Bool) (z : ℂ) :
    U (pillowBranchFrame w (-z))=U (pillowBranchFrame w z) := by
  have I : pillowBranchFrame w (-z) =
      -pillowBranchFrame w z+lattice (twicePillowCentre w) := by
    rw [twicePillowCentre_eq]
    unfold pillowBranchFrame pillowFrame
    rw [map_neg,smul_neg]
    module
  rw [I,P (twicePillowCentre w) (-(pillowBranchFrame w z)),E]

theorem actual_branch_frame_laplacian (U : Plane→ℝ) (H : ContDiff ℝ 2 U)
    (w : Bool×Bool) (z : ℂ) :
    Δ (U ∘ pillowBranchFrame w) z =
      isoWeldScale⁻¹ * rectangularLap pillowPeriods U (pillowBranchFrame w z) := by
  have D := pillow_flat_affine_laplacian U H (pillowPlaneCentre w) pillowBranchScale z
  have S : pillowBranchScale^2=(32:ℝ)^2*isoWeldScale := by
    unfold pillowBranchScale
    rw [mul_pow,Real.sq_sqrt isoWeldScale_pos.le]
  rw [S] at D
  change Δ (U ∘ pillowBranchFrame w) z = _ at D
  rw [D]
  let B := iteratedFDeriv ℝ 2 U (pillowBranchFrame w z)
  change ((32:ℝ)^2*isoWeldScale)⁻¹ * B (fun _=>Pi.single (0:Fin 2) 1) +
    ((32:ℝ)^2*isoWeldScale)⁻¹ * B (fun _=>Pi.single (1:Fin 2) 1) =
    isoWeldScale⁻¹ * (((32:ℝ)^2)⁻¹ * B (fun _=>Pi.single (0:Fin 2) 1) +
      ((32:ℝ)^2)⁻¹ * B (fun _=>Pi.single (1:Fin 2) 1))
  field_simp [isoWeldScale_pos.ne']

/-- A single actual periodic real inverse gives the smooth physical
germ at every resolved cap centre.  The normalization, square law and
constant RHS here are the exact registered ones. -/
theorem actual_annular_pillow_all_resolved_cap_germs (F : ℝ) (v : Bool×Bool) (t : ℝ) :
    ∃ U : Plane→ℝ, LatticePeriodic U ∧ ContDiff ℝ ∞ U ∧ (∀ x, U (-x)=U x) ∧
      (∀ x, rectangularLap pillowPeriods U x=originalAnnularFourierSource F v t x) ∧
      ∀ w : Bool×Bool, ∃ h : ℂ→ℝ, ContDiffAt ℝ ∞ h 0 ∧
        (Δ h =ᶠ[𝓝 (0:ℂ)] actualAnnularCapFlatRHS F v w t) ∧
        (U ∘ pillowBranchFrame w =ᶠ[𝓝 (0:ℂ)] h ∘ pillowSquare) := by
  obtain ⟨U,P,H,E,L⟩ := actual_annular_pillow_even_fourier_solution F v t
  refine ⟨U,P,H,E,L,fun w=>?_⟩
  have H₂ : ContDiff ℝ 2 U := H.of_le (by simp)
  have C : ContDiff ℝ 2 (pillowBranchFrame w) := by
    unfold pillowBranchFrame pillowFrame
    exact contDiff_const.add (pillowComplexToPlane.contDiff.const_smul _)
  apply actual_annular_cap_branch_local_solution_from_flat (U ∘ pillowBranchFrame w) F v w t
    (H₂.comp C).contDiffAt
  · exact Eventually.of_forall (actual_branch_frame_even_for_lattice_inverse U P E w)
  · have K := actual_annular_isothermal_forcing_constant_at_branch F v w t
    have S : Tendsto (fun z : ℂ=>z^2) (𝓝 0) (𝓝 0) := by
      have C : Continuous (fun z : ℂ=>z^2) := continuous_id.pow 2
      simpa using (C.continuousAt (x:=0)).tendsto
    filter_upwards [actual_annular_rhs_on_each_pillow_branch F v w t,S.eventually K] with z A B
    rw [actual_branch_frame_laplacian U H₂ w,L,A,pillowLiftDensity,B]
    rw [←mul_assoc,inv_mul_cancel₀ isoWeldScale_pos.ne',one_mul]

#print axioms actual_branch_frame_even_for_lattice_inverse
#print axioms actual_branch_frame_laplacian
#print axioms actual_annular_pillow_all_resolved_cap_germs
end
end SAQG.Full.Gravity.ProductScreen

