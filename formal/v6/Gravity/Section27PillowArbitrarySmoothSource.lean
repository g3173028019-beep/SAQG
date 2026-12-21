import Gravity.Section27PillowNormalizedAffine
import Gravity.Section27PillowWeldPDE
import Gravity.Section27ActualPointClassification

/-! A general measured source jointly smooth in the actual original
native charts has a jointly smooth, periodic, deck-even pullback.
The proof runs through actual atlas coverage rather than imposing
smoothness of a free surrogate on the torus. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open SAQG.Full.Gravity.ProductScreen.EdgeChart
open Set Filter Complex Function
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1400000

def ActualTimeNativeSmooth (I : Set ℝ) (P : ℝ×FourCoreScreen→ℝ) : Prop :=
  ∀ j : ActualScalarChart, ∀ t∈I, ∀ q∈actualScalarChartDomain j,
    ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ×ℝ) => P (p.1,actualScalarChartToScreen j p.2)) (t,q)

private def asComplex (q : ℝ×ℝ) : ℂ := ⟨q.1,q.2⟩

private theorem branchPair_asComplex (q : ℝ×ℝ) : branchPair (asComplex q)=q := by
  cases q
  rfl

private theorem branchPair_smooth : ContDiff ℝ ∞ branchPair :=
  Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff

private theorem rootSqNorm (z : ℂ) : ‖z^2‖=normSq z := by rw [norm_pow,normSq_eq_norm_sq]
private theorem physicalRad (z : ℂ) : cornerRad (branchPair z)=‖z‖ := by
  unfold cornerRad cornerNormSq branchPair
  change Real.sqrt (z.re^2+z.im^2)=‖z‖
  rw [show z.re^2+z.im^2=normSq z by simp [normSq_apply,pow_two],normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg z)]

private theorem normCont : Continuous Complex.normSq := by
  rw [show (Complex.normSq : ℂ→ℝ)= (fun z=>‖z‖^2) from funext normSq_eq_norm_sq]
  exact continuous_norm.pow 2

private theorem isoPoint_smooth (w : Bool×Bool) :
    ContDiff ℝ ∞ (actualPillowIsoPoint w) := by
  unfold actualPillowIsoPoint
  have S : ContDiff ℝ ∞ (cornerScale isoWeldScale) := by unfold cornerScale; fun_prop
  exact actual_cap_iso_inverse_smooth.comp (S.comp branchPair_smooth)

private theorem chartConstantCapLift (w : Bool×Bool) (q : ℝ×ℝ) (Q : cornerRad q<4) :
    ∃ ζ : ℂ, ‖ζ‖<resolvedCutoffSquare ∧ actualPillowIsoPoint w ζ=q := by
  let ζ := asComplex (cornerScale isoWeldScale⁻¹ (isothermalCapChart q))
  have B : branchPair ζ=cornerScale isoWeldScale⁻¹ (isothermalCapChart q) :=
    branchPair_asComplex _
  refine ⟨ζ,?_,?_⟩
  · rw [←physicalRad,B,corner_scale_rad _ (inv_nonneg.2 isoWeldScale_pos.le),
      actual_cap_isothermal_chart_radius]
    apply (inv_mul_lt_iff₀ isoWeldScale_pos).2
    rw [show resolvedCutoffSquare=(concreteWeldRadius 4)^2 from rfl,
      ←actual_cap_isothermal_radius_weld_collar 4 (by norm_num)]
    exact actual_cap_isothermal_radius_increasing Q
  · apply actual_cap_isothermal_chart_bijective.injective
    change isothermalCapChart (actualCapIsothermalEquiv.symm
      (cornerScale isoWeldScale (branchPair ζ)))=_
    rw [show isothermalCapChart (actualCapIsothermalEquiv.symm
      (cornerScale isoWeldScale (branchPair ζ)))=
      cornerScale isoWeldScale (branchPair ζ)
        from actualCapIsothermalEquiv.apply_symm_apply _,B]
    apply Prod.ext <;> simp [cornerScale,mul_inv_cancel_left₀ isoWeldScale_pos.ne']

private theorem capRepresentative (P : ℝ×FourCoreScreen→ℝ) (I : Set ℝ)
    (S : ActualTimeNativeSmooth I P) (t : ℝ) (T : t∈I)
    (w : Bool×Bool) (q : ℝ×ℝ) (Q : q∈actualScalarChartDomain (.cap w)) :
    ∃ y : Plane, actualPillowPhysicalCover (wrap y)=actualScalarChartToScreen (.cap w) q ∧
      ContDiffAt ℝ ∞ (physicalPeriodicReadout P) (t,y) := by
  obtain ⟨ζ,Z,H⟩ := chartConstantCapLift w q Q
  obtain ⟨z,E⟩ := IsAlgClosed.exists_pow_nat_eq ζ zero_lt_two
  have R : normSq z<resolvedCutoffSquare := by rw [←rootSqNorm,E]; exact Z
  let f : ℂ→FourCoreScreen := fun y=>capCartesianToScreen w (actualPillowIsoPoint w (y^2))
  have D : ∀ᶠ y in 𝓝 z, actualPillowPhysicalCover (wrap (pillowOrientedPlane w y))=f y := by
    filter_upwards [normCont.continuousAt (Iio_mem_nhds R)] with y Y
    rw [actual_pillow_native_branch_map w y (show normSq y<resolvedCutoffSquare from Y).le]
    unfold f actualRegisteredPillowCapPoint
    rw [actual_pillow_iso_point_square_any]
  refine ⟨pillowOrientedPlane w z,?_,?_⟩
  · have A : actualPillowPhysicalCover (wrap (pillowOrientedPlane w z))=f z :=
      (show (fun u=>actualPillowPhysicalCover (wrap (pillowOrientedPlane w u))) =ᶠ[𝓝 z] f
        from D).eq_of_nhds
    rw [A]
    unfold f
    rw [E,H]
    rfl
  · rw [actual_pillow_normalized_branch_affine]
    apply actual_periodic_physical_readout_smooth_from_affine_chart P f
    · filter_upwards [D] with y Y
      rwa [←actual_pillow_normalized_branch_affine]
    · let b : ℝ × ℂ→ℝ×(ℝ×ℝ) := fun p=>(p.1,actualPillowIsoPoint w (p.2^2))
      have A : ContDiff ℝ ∞ b := contDiff_fst.prodMk
        ((isoPoint_smooth w).comp (contDiff_snd.pow 2))
      have B : b (t,z)=(t,q) := by
        change (t,actualPillowIsoPoint w (z^2))=(t,q)

        rw [E,H]
      have C := S (.cap w) t T q Q
      have C₀ : ContDiffAt ℝ ∞
          (fun p : ℝ × (ℝ×ℝ) => P (p.1,actualScalarChartToScreen (.cap w) p.2)) (b (t,z)) := by
        rwa [B]
      exact C₀.comp (t,z) A.contDiffAt

private theorem weldRepresentative (P : ℝ×FourCoreScreen→ℝ) (I : Set ℝ)
    (S : ActualTimeNativeSmooth I P) (t : ℝ) (T : t∈I)
    (w : Bool×Bool) (q : ℝ×ℝ) (Q : q∈actualScalarChartDomain (.weld w)) :
    ∃ y : Plane, actualPillowPhysicalCover (wrap y)=actualScalarChartToScreen (.weld w) q ∧
      ContDiffAt ℝ ∞ (physicalPeriodicReadout P) (t,y) := by
  let ζ := asComplex q
  obtain ⟨z,E⟩ := IsAlgClosed.exists_pow_nat_eq ζ zero_lt_two
  have R : normSq z∈Ioo weldAnnulusLower weldAnnulusUpper := by
    change cornerRad q∈Ioo weldAnnulusLower weldAnnulusUpper at Q
    rw [←branchPair_asComplex q,physicalRad,←show z^2=asComplex q from E,rootSqNorm] at Q
    exact Q
  let f : ℂ→FourCoreScreen := fun y=>actualScalarChartToScreen (.weld w) (branchPair (y^2))
  have D : ∀ᶠ y in 𝓝 z, actualPillowPhysicalCover (wrap (pillowOrientedPlane w y))=f y := by
    filter_upwards [normCont.continuousAt (isOpen_Ioo.mem_nhds R)] with y Y
    have A : y.re^2+(pillowCornerParity w*y.im)^2=normSq y := by
      rw [mul_pow,pillow_corner_parity_sq,one_mul]
      simp [normSq_apply,pow_two]
    have B (a b : ℝ) (H : a^2+b^2=normSq y) : |a|<16 := by
      apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
      rw [sq_abs]
      have Z := (show normSq y∈Ioo weldAnnulusLower weldAnnulusUpper from Y).2.trans
        actual_weld_annulus_upper_fits_sheet
      nlinarith only [H,Z,sq_nonneg b]
    obtain ⟨s,L,V⟩ := actual_pillow_signed_square_on_whole_weld w y.re
      (pillowCornerParity w*y.im) (B _ _ A) (B _ _ ((add_comm _ _).trans A)) (A.symm ▸ Y)
    have J : pillowCornerParity w*(pillowCornerParity w*y.im)=y.im := by
      rw [←mul_assoc,←pow_two,pillow_corner_parity_sq,one_mul]
    rw [J,show (y.re,y.im)=branchPair y from rfl,actual_complex_square_is_old_corner_square] at L
    change actualPillowPhysicalCover (wrap (pillowOrientedPlane w y))=
      actualScalarChartToScreen (.weld w) (branchPair (y^2))
    rw [←L,actual_scalar_weld_native_inverse]
    exact V.symm
  refine ⟨pillowOrientedPlane w z,?_,?_⟩
  · have A : actualPillowPhysicalCover (wrap (pillowOrientedPlane w z))=f z :=
      (show (fun u=>actualPillowPhysicalCover (wrap (pillowOrientedPlane w u))) =ᶠ[𝓝 z] f
        from D).eq_of_nhds
    rw [A]
    unfold f
    rw [E,branchPair_asComplex]
  · rw [actual_pillow_normalized_branch_affine]
    apply actual_periodic_physical_readout_smooth_from_affine_chart P f
    · filter_upwards [D] with y V
      rwa [←actual_pillow_normalized_branch_affine]
    · let b : ℝ × ℂ→ℝ×(ℝ×ℝ) := fun p=>(p.1,branchPair (p.2^2))
      have A : ContDiff ℝ ∞ b := contDiff_fst.prodMk (branchPair_smooth.comp (contDiff_snd.pow 2))
      have B : b (t,z)=(t,q) := Prod.ext rfl ((congrArg branchPair E).trans (branchPair_asComplex q))
      have C := S (.weld w) t T q Q
      have C₀ : ContDiffAt ℝ ∞
          (fun p : ℝ × (ℝ×ℝ) => P (p.1,actualScalarChartToScreen (.weld w) p.2)) (b (t,z)) := by
        rwa [B]
      exact C₀.comp (t,z) A.contDiffAt

private theorem exteriorRepresentative (P : ℝ×FourCoreScreen→ℝ) (I : Set ℝ)
    (S : ActualTimeNativeSmooth I P) (t : ℝ) (T : t∈I)
    (j : ActualScalarChart) (q : ℝ×ℝ) (Q : q∈actualScalarChartDomain j)
    (X : ℂ→Plane) (swap s : Bool) (c : Plane)
    (A : ∀ z, X z=pillowNormalizedAffine swap s c z)
    (B : ∀ z, branchPair z∈actualScalarChartDomain j →
      actualPillowPhysicalCover (wrap (X z))=actualScalarChartToScreen j (branchPair z)) :
    ∃ y : Plane, actualPillowPhysicalCover (wrap y)=actualScalarChartToScreen j q ∧
      ContDiffAt ℝ ∞ (physicalPeriodicReadout P) (t,y) := by
  let z := asComplex q
  have R : branchPair z=q := branchPair_asComplex q
  have J : branchPair z∈actualScalarChartDomain j := R ▸ Q
  refine ⟨X z,(B z J).trans (congrArg (actualScalarChartToScreen j) R),?_⟩
  rw [A]
  apply actual_periodic_physical_readout_smooth_from_affine_chart P
    (actualScalarChartToScreen j ∘ branchPair)
  · filter_upwards [branchPair_smooth.continuous.continuousAt
      ((actual_scalar_chart_domain_open j).mem_nhds J)] with a W
    exact ((congrArg (fun y=>actualPillowPhysicalCover (wrap y)) (A a)).symm).trans (B a W)
  · let b : ℝ × ℂ→ℝ×(ℝ×ℝ) := fun p=>(p.1,branchPair p.2)
    have A : ContDiff ℝ ∞ b := contDiff_fst.prodMk (branchPair_smooth.comp contDiff_snd)
    have B : b (t,z)=(t,q) := Prod.ext rfl R
    have C := S j t T q Q
    have C₀ : ContDiffAt ℝ ∞
        (fun p : ℝ × (ℝ×ℝ) => P (p.1,actualScalarChartToScreen j p.2)) (b (t,z)) := by
      rwa [B]
    exact C₀.comp (t,z) A.contDiffAt

theorem actual_native_time_smooth_source_lifts_globally
    (P : ℝ×FourCoreScreen→ℝ) (I : Set ℝ)
    (S : ActualTimeNativeSmooth I P) :
    ContDiffOn ℝ ∞ (physicalPeriodicReadout P) (I ×ˢ (univ : Set Plane)) := by
  intro a A
  rcases a with ⟨t,x⟩
  let p := actualPillowPhysicalCover (wrap x)
  obtain ⟨j,q,Q,R⟩ := original_actual_scalar_chart_parameters_cover p
  have T : t∈I := A.1
  have E : ∃ y : Plane, actualPillowPhysicalCover (wrap y)=p ∧
      ContDiffAt ℝ ∞ (physicalPeriodicReadout P) (t,y) := by
    suffices ∃ y : Plane, actualPillowPhysicalCover (wrap y)=actualScalarChartToScreen j q ∧
        ContDiffAt ℝ ∞ (physicalPeriodicReadout P) (t,y) by rwa [R] at this
    cases j with
    | cap w => exact capRepresentative P I S t T w q Q
    | weld w => exact weldRepresentative P I S t T w q Q
    | flat s =>
      apply exteriorRepresentative P I S t T (.flat s) q Q (pillowFacePlane s ∘ branchPair)
        false s ![1/4,sheetSign s/4] (actual_pillow_normalized_face_affine s)
      intro z G
      rcases G with ⟨⟨X,Y⟩,H⟩
      exact actual_pillow_physical_face_affine_readback s (branchPair z)
        ⟨X.1.le,X.2.le⟩ ⟨Y.1.le,Y.2.le⟩ H
    | edge axis side =>
      apply exteriorRepresentative P I S t T (.edge axis side) q Q
        (pillowEdgePlane axis side ∘ branchPair) axis (!side)
        (if axis then ![pillowCornerCentreCoord side,1/4]
          else ![1/4,pillowCornerCentreCoord side])
        (actual_pillow_normalized_edge_affine axis side)
      intro z H
      exact actual_pillow_physical_edge_affine_readback axis side (branchPair z) H
  obtain ⟨y,E,C⟩ := E
  exact (actual_periodic_physical_readout_smooth_other_representative P t x y E.symm C).contDiffWithinAt

#print axioms actual_native_time_smooth_source_lifts_globally
end
end SAQG.Full.Gravity.ProductScreen

