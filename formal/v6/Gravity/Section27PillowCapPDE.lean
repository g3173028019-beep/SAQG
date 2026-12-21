import Gravity.Section27PillowBranchForcing

/-! Off-apex cap PDE for the actual quotient scalar, using the exact
original quiet metric in the same isothermal coordinate. The
coordinate here is the physical isothermal coordinate divided by the
verified positive collar scale. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Filter Complex Function InnerProductSpace Laplacian
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1400000
local instance pillowCapPDEMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen

def pillowReflect (w : Bool×Bool) : ℂ→L[ℝ]ℂ :=
  if pillowCornerParity w=1 then ContinuousLinearMap.id ℝ ℂ
  else Complex.conjCLE.toContinuousLinearMap

theorem pillow_reflect_re_im (w : Bool×Bool) (z : ℂ) :
    (pillowReflect w z).re=z.re ∧ (pillowReflect w z).im=pillowCornerParity w*z.im := by
  rcases w with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [pillowReflect,pillowCornerParity,sheetSign,Complex.conjCLE_apply]

theorem pillow_reflect_square (w : Bool×Bool) (z : ℂ) :
    pillowReflect w (z^2)=(pillowReflect w z)^2 := by
  unfold pillowReflect
  split_ifs with H
  · rfl
  · change star (z^2)=(star z)^2
    exact star_pow z 2

theorem pillow_oriented_plane_affine (w : Bool×Bool) (z : ℂ) :
    pillowOrientedPlane w z=pillowFrame (pillowPlaneCentre w) 32 (pillowReflect w z) := by
  have ⟨R,I⟩ := pillow_reflect_re_im w z
  funext i
  fin_cases i
  · change pillowCornerCentreCoord w.1+z.re/32=
      pillowCornerCentreCoord w.1+(32:ℝ)⁻¹*(pillowReflect w z).re
    rw [R]
    ring
  · change pillowCornerCentreCoord w.2+pillowCornerParity w*z.im/32=
      pillowCornerCentreCoord w.2+(32:ℝ)⁻¹*(pillowReflect w z).im
    rw [I]
    ring

private theorem reflectLaplacian (f : ℂ→ℝ) (H : ContDiff ℝ 2 f) (z : ℂ) :
    Δ (f ∘ (Complex.conjCLE : ℂ→L[ℝ]ℂ)) z = Δ f (Complex.conjCLE z) := by
  let E : ℂ→L[ℝ]ℂ := Complex.conjCLE
  have D := E.iteratedFDeriv_comp_right H z (i:=2) (by norm_num)
  change Δ (f ∘ E) z=Δ f (E z)
  rw [laplacian_eq_iteratedFDeriv_complexPlane,laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [D]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let B := iteratedFDeriv ℝ 2 f (E z)
  change B (fun i=>E (![1,1] i)) + B (fun i=>E (![I,I] i)) = B ![1,1] + B ![I,I]
  have S : (fun i : Fin 2=>E (![1,1] i))= ![1,1] := by
    funext i
    fin_cases i <;> simp [E]
  have T : (fun i : Fin 2=>E (![I,I] i))=fun i : Fin 2=>(-1:ℝ) • (![I,I] i) := by
    funext i
    fin_cases i <;> simp [E]
  rw [S,T,B.map_smul_univ]
  simp

theorem actual_pillow_oriented_plane_laplacian (U : Plane→ℝ) (H : ContDiff ℝ 2 U)
    (w : Bool×Bool) (z : ℂ) :
    Δ (U ∘ pillowOrientedPlane w) z=
      rectangularLap pillowPeriods U (pillowOrientedPlane w z) := by
  let f := U ∘ pillowFrame (pillowPlaneCentre w) 32
  have B : ContDiff ℝ 2 f := H.comp
    (contDiff_const.add (pillowComplexToPlane.contDiff.const_smul _))
  have E : U ∘ pillowOrientedPlane w=f ∘ pillowReflect w := by
    funext x
    exact congrArg U (pillow_oriented_plane_affine w x)
  have J : Δ (f ∘ pillowReflect w) z=Δ f (pillowReflect w z) := by
    unfold pillowReflect
    split_ifs
    · rfl
    · exact reflectLaplacian f B z
  rw [E,J,pillow_oriented_plane_affine w z]
  exact pillow_flat_affine_laplacian U H (pillowPlaneCentre w) 32 (pillowReflect w z)

def actualPillowIsoPoint (_w : Bool×Bool) (z : ℂ) : ℝ×ℝ :=
  actualCapIsothermalEquiv.symm (cornerScale isoWeldScale (branchPair z))

def actualPillowIsoScalar (H : FourCoreScreen→ℝ) (w : Bool×Bool) (z : ℂ) : ℝ :=
  H (capCartesianToScreen w (actualPillowIsoPoint w z))

def actualPillowIsoSource (F : ℝ) (v w : Bool×Bool) (t : ℝ) (z : ℂ) : ℝ :=
  -((concreteAnnularPulse F v t (capCartesianToScreen w (actualPillowIsoPoint w z))-
    quietMean actualFourCoreQuietArea (concreteAnnularPulse F v t))/F) *
    (isoWeldScale^2*(capConformalWeight (cornerRad (actualPillowIsoPoint w z)))^2)

theorem actual_pillow_iso_point_square_any (w : Bool×Bool) (z : ℂ) :
    actualPillowIsoPoint w (z^2)=actualNativePillowCapPoint (branchPair z) := by
  apply actual_cap_isothermal_chart_bijective.injective
  exact (actualCapIsothermalEquiv.apply_symm_apply _).trans
    (actual_pillow_cap_branch_readback_complex_square z).symm

theorem actual_pillow_iso_scalar_proper_readback (U : Plane→ℝ) (H : FourCoreScreen→ℝ)
    (Q : ∀ x, H (actualPillowPhysicalCover (wrap x))=U x) (w : Bool×Bool) (z : ℂ)
    (Z : normSq z≤resolvedCutoffSquare) :
    U (pillowOrientedPlane w z)=actualPillowIsoScalar H w (z^2) := by
  rw [←Q _,actual_pillow_native_branch_map w z Z]
  unfold actualPillowIsoScalar actualRegisteredPillowCapPoint
  rw [actual_pillow_iso_point_square_any]

private theorem sourceRead (F : ℝ) (v w : Bool×Bool) (t : ℝ) (z : ℂ)
    (Z : normSq z≤resolvedCutoffSquare) :
    originalAnnularFourierSource F v t (pillowOrientedPlane w z)=
      4*normSq z*actualPillowIsoSource F v w t (z^2) := by
  rw [actual_annular_forcing_exact_on_registered_branch F v w t z Z]
  unfold actualPillowIsoSource actualRegisteredPillowCapPoint actualPillowCapWeightSq
  rw [actual_pillow_iso_point_square_any,actual_native_pillow_cap_radius,
    show cornerNormSq (branchPair z)=normSq z by simp [cornerNormSq,branchPair,normSq_apply,pow_two]]
  ring

theorem actual_annular_scalar_cap_regular_original_pde
    (F : ℝ) (v w : Bool×Bool) (t : ℝ) (U : Plane→ℝ) (H : FourCoreScreen→ℝ)
    (C : ContDiff ℝ ∞ U)
    (L : ∀ x, rectangularLap pillowPeriods U x=originalAnnularFourierSource F v t x)
    (Q : ∀ x, H (actualPillowPhysicalCover (wrap x))=U x)
    (y : ℂ) (Y : ‖y‖<resolvedCutoffSquare) (N : y≠0) :
    ContDiffAt ℝ ∞ (actualPillowIsoScalar H w) y ∧
      Δ (actualPillowIsoScalar H w) y=actualPillowIsoSource F v w t y := by
  obtain ⟨z,Z⟩ := IsAlgClosed.exists_pow_nat_eq y zero_lt_two
  have NZ : z≠0 := fun h=>N (by rw [←Z,h]; norm_num)
  have T : normSq z<resolvedCutoffSquare := by
    rw [normSq_eq_norm_sq,←norm_pow,Z]
    exact Y
  have CT : ContDiff ℝ ∞ (pillowOrientedPlane w) := by
    rw [show pillowOrientedPlane w = pillowFrame (pillowPlaneCentre w) 32 ∘ pillowReflect w
      from funext (pillow_oriented_plane_affine w)]
    exact (contDiff_const.add (pillowComplexToPlane.contDiff.const_smul _)).comp
      (pillowReflect w).contDiff
  let u := U ∘ pillowOrientedPlane w
  let h := actualPillowIsoScalar H w
  have S : Continuous Complex.normSq := by
    rw [show (Complex.normSq : ℂ→ℝ)=(fun z=>‖z‖^2) from funext normSq_eq_norm_sq]
    exact continuous_norm.pow 2
  have E : u =ᶠ[𝓝 z] h ∘ pillowSquare := by
    filter_upwards [S.continuousAt (Iio_mem_nhds T)] with x X
    exact actual_pillow_iso_scalar_proper_readback U H Q w x (show normSq x<resolvedCutoffSquare from X).le
  have R := actual_square_local_inverse_regular_readback u h z NZ (C.comp CT).contDiffAt E
  have A := (actual_pillow_oriented_plane_laplacian U (C.of_le (by simp)) w z).trans
    ((L _).trans (sourceRead F v w t z T.le))
  have B := R.2.symm.trans A
  rw [Z] at R B
  exact ⟨R.1,mul_left_cancel₀ (mul_ne_zero (by norm_num) (normSq_pos.2 NZ).ne') B⟩

#print axioms pillow_reflect_re_im
#print axioms actual_pillow_oriented_plane_laplacian
#print axioms actual_pillow_iso_scalar_proper_readback
#print axioms actual_annular_scalar_cap_regular_original_pde
end
end SAQG.Full.Gravity.ProductScreen

