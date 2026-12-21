import Gravity.Section27PillowCapPDE
import Gravity.Section27PillowExteriorReadback
import Gravity.Section27WeldMetric

/-! Exact same-field transfer through the actual circular weld.
The connected annulus is a physical chart of the same scalar,
not an interface condition imposed on two independent solutions. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Filter Function Complex InnerProductSpace Laplacian
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1300000
local instance pillowWeldPDEMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen

def actualPillowWeldScalar (H : FourCoreScreen→ℝ) (w : Bool×Bool) (ζ : ℂ) : ℝ := by
  classical
  exact if B : branchPair ζ∈OldWeldAnnulus then
    H (((actual_weld_annulus_chart w).symm ⟨branchPair ζ,B⟩).val)
  else H (actualCoreCentre w)

private theorem radPair (z : ℂ) : cornerRad (branchPair z)=‖z‖ := by
  unfold cornerRad cornerNormSq branchPair
  change Real.sqrt (z.re^2+z.im^2)=‖z‖
  rw [show z.re^2+z.im^2=normSq z by simp [normSq_apply,pow_two],normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg z)]

private theorem parityMulTwice (w : Bool×Bool) (x : ℝ) :
    pillowCornerParity w*(pillowCornerParity w*x)=x := by
  rw [←mul_assoc,←pow_two,pillow_corner_parity_sq,one_mul]

private theorem paritySquareMul (w : Bool×Bool) (x : ℝ) :
    (pillowCornerParity w*x)^2=x^2 := by
  rw [mul_pow,pillow_corner_parity_sq,one_mul]

private theorem localNearby (w : Bool×Bool) (z : ℂ) (H : normSq z<weldAnnulusUpper) :
    |z.re|<16 ∧ |pillowCornerParity w*z.im|<16 := by
  have A : z.re^2+(pillowCornerParity w*z.im)^2<(8:ℝ)^2 := by
    rw [paritySquareMul,show z.re^2+z.im^2=normSq z by simp [normSq_apply,pow_two]]
    exact H.trans actual_weld_annulus_upper_fits_sheet
  constructor
  · apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    nlinarith [sq_nonneg (pillowCornerParity w*z.im)]
  · apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    nlinarith [sq_nonneg z.re]

theorem actual_pillow_weld_in_outer_collar (w : Bool×Bool) :
    ActualWeldOpen w ⊆ pillowOuterCollar := by
  intro p Hp j
  by_cases E : j=w
  · subst j
    exact Hp.1
  · have N : j.1≠w.1 ∨ j.2≠w.2 := by
      by_contra! A
      exact E (Prod.ext A.1 A.2)
    have D := actual_distinct_rectangle_core_patches_disjoint (a:=8) (b:=8)
      (R:=weldAnnulusUpper) (by norm_num) (by norm_num)
      actual_weld_annulus_upper_fits_sheet actual_weld_annulus_upper_fits_sheet
      j.1 j.2 w.1 w.2 N
    have P : weldAnnulusUpper<actual_corner_dist_sq 8 8 j.1 j.2 p := by
      apply lt_of_not_ge
      intro R
      exact Set.disjoint_left.mp D R Hp.2.le
    exact (actual_cutoff_strictly_in_weld_annulus.1.trans
      actual_cutoff_strictly_in_weld_annulus.2).trans P

private theorem weldRead (U : Plane→ℝ) (H : FourCoreScreen→ℝ)
    (Q : ∀ x, H (actualPillowPhysicalCover (wrap x))=U x)
    (w : Bool×Bool) (z : ℂ) (B : normSq z∈Ioo weldAnnulusLower weldAnnulusUpper) :
    U (pillowOrientedPlane w z)=actualPillowWeldScalar H w (z^2) := by
  have ⟨X,Y⟩ := localNearby w z B.2
  have V : z.re^2+(pillowCornerParity w*z.im)^2∈Ioo weldAnnulusLower weldAnnulusUpper := by
    rw [paritySquareMul,show z.re^2+z.im^2=normSq z by simp [normSq_apply,pow_two]]
    exact B
  obtain ⟨q,R,E⟩ := actual_pillow_signed_square_on_whole_weld w z.re
    (pillowCornerParity w*z.im) X Y V
  rw [parityMulTwice,show (z.re,z.im)=branchPair z from rfl,
    actual_complex_square_is_old_corner_square] at R
  have I : branchPair (z^2)∈OldWeldAnnulus := R ▸ q.property
  have J : q=(⟨branchPair (z^2),I⟩ : OldWeldAnnulus) := Subtype.ext R
  rw [←Q (pillowOrientedPlane w z)]
  unfold pillowOrientedPlane actualPillowWeldScalar
  rw [dite_eq_left I,←J,E]

private theorem weldSourceRead (F : ℝ) (v w : Bool×Bool) (t : ℝ) (z : ℂ)
    (B : normSq z∈Ioo weldAnnulusLower weldAnnulusUpper) :
    originalAnnularFourierSource F v t (pillowOrientedPlane w z)=
      quietMean actualFourCoreQuietArea (concreteAnnularPulse F v t)/F := by
  have ⟨X,Y⟩ := localNearby w z B.2
  have K : pillowFlatTorusCover (wrap (pillowOrientedPlane w z))∈ActualWeldOpen w := by
    change actual_corner_dist_sq 8 8 w.1 w.2
      (pillowFlatTorusCover (wrap (pillowLocalPlane w z.re (pillowCornerParity w*z.im))))∈Ioo _ _
    rw [actual_pillow_near_old_quarters w _ _ X Y,paritySquareMul,
      show z.re^2+z.im^2=normSq z by simp [normSq_apply,pow_two]]
    exact B
  exact actual_annular_fourier_collar_exact F v t _ (actual_pillow_weld_in_outer_collar w K)

theorem actual_annular_scalar_on_true_circular_weld
    (U : Plane→ℝ) (H : FourCoreScreen→ℝ) (F : ℝ) (v w : Bool×Bool) (t : ℝ) (ζ : ℂ)
    (C : ContDiff ℝ ∞ U) (L : ∀ x, rectangularLap pillowPeriods U x=originalAnnularFourierSource F v t x)
    (Q : ∀ x, H (actualPillowPhysicalCover (wrap x))=U x)
    (B : branchPair ζ∈OldWeldAnnulus) :
    ContDiffAt ℝ ∞ (actualPillowWeldScalar H w) ζ ∧
      Δ (actualPillowWeldScalar H w) ζ=
        oldWeldChartWeight (branchPair ζ) *
          (quietMean actualFourCoreQuietArea (concreteAnnularPulse F v t)/F) := by
  obtain ⟨z,Z⟩ := IsAlgClosed.exists_pow_nat_eq ζ zero_lt_two
  have N : normSq z∈Ioo weldAnnulusLower weldAnnulusUpper := by
    change cornerRad (branchPair ζ)∈Ioo _ _ at B
    rw [radPair,←Z,norm_pow,←normSq_eq_norm_sq] at B
    exact B
  have P : 0<normSq z := (sq_nonneg _ : 0≤weldAnnulusLower).trans_lt N.1
  have NZ : z≠0 := normSq_pos.mp P
  have CT : ContDiff ℝ ∞ (pillowOrientedPlane w) := by
    rw [show pillowOrientedPlane w = pillowFrame (pillowPlaneCentre w) 32 ∘ pillowReflect w
      from funext (pillow_oriented_plane_affine w)]
    exact (contDiff_const.add (pillowComplexToPlane.contDiff.const_smul _)).comp
      (pillowReflect w).contDiff
  let u := U ∘ pillowOrientedPlane w
  let h := actualPillowWeldScalar H w
  have S : Continuous Complex.normSq := by
    rw [show (Complex.normSq : ℂ→ℝ)=(fun z=>‖z‖^2) from funext normSq_eq_norm_sq]
    exact continuous_norm.pow 2
  have E : u =ᶠ[𝓝 z] h ∘ pillowSquare := by
    filter_upwards [S.continuousAt (isOpen_Ioo.mem_nhds N)] with x X
    exact weldRead U H Q w x X
  have R := actual_square_local_inverse_regular_readback u h z NZ (C.comp CT).contDiffAt E
  have A := (actual_pillow_oriented_plane_laplacian U (C.of_le (by simp)) w z).trans
    ((L _).trans (weldSourceRead F v w t z N))
  refine ⟨Z ▸ R.1,?_⟩
  change Δ u z = _ at A
  rw [R.2,Z] at A
  have C₀ : cornerRad (branchPair ζ)=normSq z := by
    rw [radPair,←Z,norm_pow,←normSq_eq_norm_sq]
  unfold oldWeldChartWeight
  rw [C₀]
  calc
    Δ (actualPillowWeldScalar H w) ζ=
        (quietMean actualFourCoreQuietArea (concreteAnnularPulse F v t)/F)/(4*normSq z) := by
      apply (eq_div_iff (mul_ne_zero (by norm_num) P.ne')).2
      exact (mul_comm _ _).trans A
    _ = _ := by ring

#print axioms actual_pillow_weld_in_outer_collar
#print axioms actual_annular_scalar_on_true_circular_weld
end
end SAQG.Full.Gravity.ProductScreen

