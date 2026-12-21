import Gravity.Section27PillowGeneralExteriorPDE

/-! An actual crossing circular weld for arbitrary smooth measured
source. Independently returning flat and cap solutions are not used:
joint-time readback of the same scalar through the regular square gives
the conformal old-coordinate equation across the whole native annulus. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1300000
open SAQG.Gravity.Section27Fourier
open Set Filter Function Complex InnerProductSpace Laplacian
open scoped Topology ContDiff
namespace SAQG.Full.Gravity.ProductScreen

local instance nativeWeldPDEMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen

def generalPillowWeldOutput (H : ℝ×FourCoreScreen→ℝ) (w : Bool×Bool) (a : ℝ × ℂ) : ℝ :=
  H (a.1,actualScalarChartToScreen (.weld w) (branchPair a.2))

def generalPillowWeldSource (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (w : Bool×Bool) (a : ℝ × ℂ) : ℝ :=
  oldWeldChartWeight (branchPair a.2) *
    generalPillowContrast F P (a.1,actualScalarChartToScreen (.weld w) (branchPair a.2))

private theorem rad_branch (z : ℂ) : cornerRad (branchPair z)=‖z‖ := by
  unfold cornerRad cornerNormSq branchPair
  change Real.sqrt (z.re^2+z.im^2)=‖z‖
  rw [show z.re^2+z.im^2=normSq z by simp [normSq_apply,pow_two],normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg z)]

private theorem normSq_continuous : Continuous Complex.normSq := by
  rw [show (Complex.normSq : ℂ→ℝ)=fun z=>‖z‖^2 from funext normSq_eq_norm_sq]
  exact continuous_norm.pow 2

private theorem twice_parity (w : Bool×Bool) (d : ℝ) :
    pillowCornerParity w*(pillowCornerParity w*d)=d := by
  rw [←mul_assoc,←pow_two,pillow_corner_parity_sq,one_mul]

theorem actual_pillow_weld_native_readbacks (w : Bool×Bool) (z : ℂ)
    (N : normSq z∈Ioo weldAnnulusLower weldAnnulusUpper) :
    pillowFlatTorusCover (wrap (pillowOrientedPlane w z))∈pillowOuterCollar ∧
      pillowFlatTorusCover (wrap (pillowOrientedPlane w z))=
        actualScalarChartToScreen (.weld w) (branchPair (z^2)) ∧
      actualPillowPhysicalCover (wrap (pillowOrientedPlane w z))=
        actualScalarChartToScreen (.weld w) (branchPair (z^2)) := by
  let y := pillowCornerParity w*z.im
  have E : z.re^2+y^2=normSq z := by
    unfold y
    rw [mul_pow,pillow_corner_parity_sq,one_mul]
    simp [normSq_apply,pow_two]
  have b (x y : ℝ) (h : x^2+y^2=normSq z) : |x|<16 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    have B := N.2.trans actual_weld_annulus_upper_fits_sheet
    nlinarith only [h,B,sq_nonneg y]
  have hx : |z.re|<16 := b _ _ E
  have hy : |y|<16 := b _ _ ((add_comm _ _).trans E)
  have D : pillowFlatTorusCover (wrap (pillowOrientedPlane w z))∈ActualWeldOpen w := by
    change actual_corner_dist_sq 8 8 w.1 w.2
      (pillowFlatTorusCover (wrap (pillowLocalPlane w z.re y)))∈Ioo _ _
    rw [actual_pillow_near_old_quarters w _ _ hx hy,E]
    exact N
  have C := actual_pillow_weld_in_outer_collar w D
  obtain ⟨q,K,R⟩ := actual_pillow_signed_square_on_whole_weld w z.re y hx hy (E.symm ▸ N)
  rw [show pillowCornerParity w*y=z.im from twice_parity w z.im,
    show (z.re,z.im)=branchPair z from rfl,actual_complex_square_is_old_corner_square] at K
  have J : actualPillowPhysicalCover (wrap (pillowOrientedPlane w z))=
      actualScalarChartToScreen (.weld w) (branchPair (z^2)) := by
    rw [←K,actual_scalar_weld_native_inverse]
    exact R.symm
  exact ⟨C,(actual_pillow_collar_unchanged_physical _ C).symm.trans J,J⟩

theorem original_actual_general_weld_joint_pde
    (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (U : SpaceTime→ℝ) (H : ℝ×FourCoreScreen→ℝ)
    (I : Set ℝ) (IO : IsOpen I)
    (C : ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Plane)))
    (C₀ : ∀ t∈I,ContDiff ℝ ∞ (fun x=>U (t,x)))
    (Q : ∀ t∈I,∀ x,H (t,actualPillowPhysicalCover (wrap x))=U (t,x))
    (L : ∀ t∈I,∀ x,rectangularLap pillowPeriods (fun y=>U (t,y)) x=actualGeneralPillowRHS F P (t,x))
    (t : ℝ) (T : t∈I) (w : Bool×Bool) (ζ : ℂ) (B : branchPair ζ∈OldWeldAnnulus) :
    ContDiffAt ℝ ∞ (generalPillowWeldOutput H w) (t,ζ) ∧
      Δ (fun y=>generalPillowWeldOutput H w (t,y)) ζ=generalPillowWeldSource F P w (t,ζ) := by
  obtain ⟨z,Z⟩ := IsAlgClosed.exists_pow_nat_eq ζ zero_lt_two
  have N : normSq z∈Ioo weldAnnulusLower weldAnnulusUpper := by
    change cornerRad (branchPair ζ)∈Ioo _ _ at B
    rw [rad_branch,←Z,norm_pow,←normSq_eq_norm_sq] at B
    exact B
  have Pz : 0<normSq z := (sq_nonneg _ : 0≤weldAnnulusLower).trans_lt N.1
  have NZ : z≠0 := normSq_pos.mp Pz
  let u : ℝ × ℂ→ℝ := fun a=>U (a.1,pillowOrientedPlane w a.2)
  let h := generalPillowWeldOutput H w
  let j : ℝ × ℂ→SpaceTime := fun a=>(a.1,pillowOrientedPlane w a.2)
  have CT : ContDiff ℝ ∞ (pillowOrientedPlane w) := by
    rw [show pillowOrientedPlane w =
      pillowNormalizedAffine false (w.1 == w.2) (pillowPlaneCentre w)
      from funext (actual_pillow_normalized_branch_affine w)]
    exact actual_pillow_normalized_affine_contDiff _ _ _
  have jS : ContDiff ℝ ∞ j := contDiff_fst.prodMk (CT.comp contDiff_snd)
  have To : IsOpen (I ×ˢ (univ : Set Plane)) := IO.prod isOpen_univ
  have JC : ContDiffAt ℝ ∞ U (j (t,z)) :=
    C.contDiffAt (To.mem_nhds (show j (t,z)∈I ×ˢ (univ : Set Plane) from ⟨T,mem_univ _⟩))
  have UC : ContDiffAt ℝ ∞ u (t,z) := JC.comp (t,z) jS.contDiffAt
  have Nb : ∀ᶠ y in 𝓝 z,normSq y∈Ioo weldAnnulusLower weldAnnulusUpper :=
    normSq_continuous.continuousAt (isOpen_Ioo.mem_nhds N)
  have V (t' : ℝ) (T' : t'∈I) (y : ℂ)
      (Y : normSq y∈Ioo weldAnnulusLower weldAnnulusUpper) : u (t',y)=h (t',y^2) :=
    (Q t' T' (pillowOrientedPlane w y)).symm.trans
      (congrArg (fun x=>H (t',x)) (actual_pillow_weld_native_readbacks w y Y).2.2)
  have Bjoint : u=ᶠ[𝓝 (t,z)] (fun a=>h (a.1,a.2^2)) := by
    filter_upwards [continuous_fst.continuousAt (IO.mem_nhds T),
      continuous_snd.continuousAt Nb] with a Ta Ya
    exact V a.1 Ta a.2 Ya
  have HS := actual_joint_regular_square_descent u h t z NZ UC Bjoint
  rw [Z] at HS
  refine ⟨HS,?_⟩
  have Us : ContDiffAt ℝ ∞ (fun y=>u (t,y)) z :=
    UC.comp z (contDiff_const.prodMk contDiff_id).contDiffAt
  have Es : (fun y=>u (t,y)) =ᶠ[𝓝 z] ((fun y=>h (t,y)) ∘ pillowSquare) :=
    Nb.mono (fun y Y=>V t T y Y)
  have diff := (actual_square_local_inverse_regular_readback _ _ z NZ Us Es).2
  have ⟨Nc,Nread,_⟩ := actual_pillow_weld_native_readbacks w z N
  have O := (actual_pillow_oriented_plane_laplacian (fun x=>U (t,x))
    ((C₀ t T).of_le (by simp)) w z).trans ((L t T _).trans
      (actual_general_rhs_flat_collar_exact F P t _ Nc))
  change Δ (fun y=>u (t,y)) z = _ at O
  rw [Nread,diff,Z] at O
  have R : cornerRad (branchPair ζ)=normSq z := by
    rw [rad_branch,←Z,norm_pow,←normSq_eq_norm_sq]
  change Δ (fun y=>h (t,y)) ζ = oldWeldChartWeight (branchPair ζ) *
    generalPillowContrast F P (t,actualScalarChartToScreen (.weld w) (branchPair ζ))
  rw [oldWeldChartWeight,R]
  rw [show (1/(4*normSq z))*generalPillowContrast F P
      (t,actualScalarChartToScreen (.weld w) (branchPair ζ)) =
        generalPillowContrast F P (t,actualScalarChartToScreen (.weld w) (branchPair ζ))/
          (4*normSq z) by ring]
  apply (eq_div_iff (mul_ne_zero (by norm_num) Pz.ne')).2
  exact (mul_comm _ _).trans O

#print axioms actual_pillow_weld_native_readbacks
#print axioms original_actual_general_weld_joint_pde
end SAQG.Full.Gravity.ProductScreen
