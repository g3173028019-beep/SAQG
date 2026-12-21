import Gravity.Section27PillowArbitraryActualInverse
import Gravity.Section27PillowNormalizedAffine

/-! A general-source solution on the exact Cartesian sheet and the
actual unfolded ordinary seam. Both charts read the very same
joint-time physical quotient scalar built by the normalized inverse. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1250000
open SAQG.Gravity.Section27Fourier
open Set Filter Function Complex InnerProductSpace Laplacian
open scoped Topology ContDiff
namespace SAQG.Full.Gravity.ProductScreen
open EdgeChart

local instance nativeExteriorPDEMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen

private def signedPermutation (swap s : Bool) : ℂ→L[ℝ] Plane :=
  if swap then ContinuousLinearMap.pi ![sheetSign s • Complex.imCLM,Complex.reCLM]
  else ContinuousLinearMap.pi ![Complex.reCLM,sheetSign s • Complex.imCLM]

private theorem signedOne (swap s : Bool) :
    signedPermutation swap s 1=Pi.single (if swap then 1 else 0) 1 := by
  funext i
  cases swap <;> cases s <;> fin_cases i <;> simp [signedPermutation,sheetSign]

private theorem signedI (swap s : Bool) :
    signedPermutation swap s I=sheetSign s • Pi.single (if swap then 0 else 1) 1 := by
  funext i
  cases swap <;> cases s <;> fin_cases i <;> simp [signedPermutation,sheetSign]

private theorem normalized_affine_linear (swap s : Bool) (c : Plane) :
    pillowNormalizedAffine swap s c=fun z=>c+(32:ℝ)⁻¹ • signedPermutation swap s z := by
  funext z i
  cases swap <;> cases s <;> fin_cases i <;>
    norm_num [pillowNormalizedAffine,signedPermutation,sheetSign,div_eq_mul_inv] <;> ring

theorem actual_pillow_normalized_affine_contDiff (swap s : Bool) (c : Plane) :
    ContDiff ℝ ∞ (pillowNormalizedAffine swap s c) := by
  rw [normalized_affine_linear]
  exact contDiff_const.add ((signedPermutation swap s).contDiff.const_smul _)

theorem actual_pillow_normalized_signed_affine_laplacian (U : Plane→ℝ) (C : ContDiff ℝ 2 U)
    (swap s : Bool) (c : Plane) (z : ℂ) :
    Δ (U ∘ pillowNormalizedAffine swap s c) z =
      rectangularLap pillowPeriods U (pillowNormalizedAffine swap s c z) := by
  let E := (32:ℝ)⁻¹ • signedPermutation swap s
  let V : Plane→ℝ := fun x=>U (c+x)
  have VC : ContDiff ℝ 2 V := C.comp (contDiff_const.add contDiff_id)
  have D := E.iteratedFDeriv_comp_right VC z (i:=2) (by norm_num)
  rw [iteratedFDeriv_comp_add_left] at D
  let T := pillowNormalizedAffine swap s c
  have S : ∀ y,T y=c+E y := fun y=>congrFun (normalized_affine_linear swap s c) y
  rw [show U ∘ pillowNormalizedAffine swap s c=V ∘ E from funext (fun y=>congrArg U (S y))]
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [D]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,←S z]
  let B := iteratedFDeriv ℝ 2 U (T z)
  change B (fun i=>E (![1,1] i))+B (fun i=>E (![I,I] i))=
    ((32:ℝ)^2)⁻¹ * B (fun _=>Pi.single (0:Fin 2) 1)+
      ((32:ℝ)^2)⁻¹ * B (fun _=>Pi.single (1:Fin 2) 1)
  have V₀ : (fun i : Fin 2=>E (![1,1] i))=
      fun _ : Fin 2=>(32:ℝ)⁻¹ • Pi.single (if swap then 1 else 0) (1:ℝ) := by
    funext i
    fin_cases i <;>
      change (32:ℝ)⁻¹ • signedPermutation swap s 1=(32:ℝ)⁻¹ •
        Pi.single (if swap then 1 else 0) (1:ℝ) <;> rw [signedOne]
  have V₁ : (fun i : Fin 2=>E (![I,I] i))=
      fun _ : Fin 2=>((32:ℝ)⁻¹*sheetSign s) • Pi.single (if swap then 0 else 1) (1:ℝ) := by
    funext i
    fin_cases i <;>
      change (32:ℝ)⁻¹ • signedPermutation swap s I=
        ((32:ℝ)⁻¹*sheetSign s) • Pi.single (if swap then 0 else 1) (1:ℝ) <;>
      rw [signedI,smul_smul]
  rw [V₀,V₁,B.map_smul_univ,B.map_smul_univ]
  cases swap <;> cases s <;> norm_num [sheetSign,smul_eq_mul] <;> ring

/-- True contrast source in a unit-conformal-factor physical chart. -/
def generalPillowContrast (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (a : ℝ×FourCoreScreen) : ℝ :=
  -(P a-quietMean actualFourCoreQuietArea (fun p=>P (a.1,p)))/F

private theorem general_affine_physical_joint_pde
    (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (U : SpaceTime→ℝ) (H : ℝ×FourCoreScreen→ℝ)
    (I : Set ℝ) (IO : IsOpen I)
    (C : ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Plane)))
    (C₀ : ∀ t∈I,ContDiff ℝ ∞ (fun x=>U (t,x)))
    (Q : ∀ t∈I,∀ x,H (t,actualPillowPhysicalCover (wrap x))=U (t,x))
    (L : ∀ t∈I,∀ x,rectangularLap pillowPeriods (fun y=>U (t,y)) x=actualGeneralPillowRHS F P (t,x))
    (t : ℝ) (T : t∈I) (z : ℂ) (f : ℂ→FourCoreScreen)
    (swap s : Bool) (c : Plane)
    (A : ∀ᶠ y in 𝓝 z,actualPillowPhysicalCover (wrap (pillowNormalizedAffine swap s c y))=f y)
    (B : pillowFlatTorusCover (wrap (pillowNormalizedAffine swap s c z))∈pillowOuterCollar) :
    ContDiffAt ℝ ∞ (fun a : ℝ × ℂ =>H (a.1,f a.2)) (t,z) ∧
      Δ (fun y=>H (t,f y)) z=generalPillowContrast F P (t,f z) := by
  let f₀ := pillowNormalizedAffine swap s c
  let j : ℝ × ℂ→SpaceTime := fun a=>(a.1,f₀ a.2)
  have J : ContDiff ℝ ∞ j :=
    contDiff_fst.prodMk ((actual_pillow_normalized_affine_contDiff swap s c).comp contDiff_snd)
  have UC : ContDiffAt ℝ ∞ U (j (t,z)) :=
    C.contDiffAt ((IO.prod isOpen_univ).mem_nhds (show j (t,z)∈I ×ˢ (univ : Set Plane) from
      ⟨T,mem_univ _⟩))
  have E : U ∘ j =ᶠ[𝓝 (t,z)] (fun a : ℝ × ℂ =>H (a.1,f a.2)) := by
    filter_upwards [continuous_fst.continuousAt (IO.mem_nhds T),
      continuous_snd.continuousAt A] with a Ta Va
    exact (Q a.1 Ta (f₀ a.2)).symm.trans (congrArg (fun x=>H (a.1,x)) Va)
  refine ⟨(UC.comp (t,z) J.contDiffAt).congr_of_eventuallyEq E.symm,?_⟩
  have E₀ : (fun x=>U (t,x)) ∘ f₀ =ᶠ[𝓝 z] (fun y=>H (t,f y)) :=
    A.mono (fun y V=>(Q t T (f₀ y)).symm.trans (congrArg (fun x=>H (t,x)) V))
  have A₀ : (fun y=>actualPillowPhysicalCover (wrap (f₀ y))) =ᶠ[𝓝 z] f := A
  have hF : pillowFlatTorusCover (wrap (f₀ z))=f z :=
    (actual_pillow_collar_unchanged_physical _ B).symm.trans A₀.eq_of_nhds
  rw [←(laplacian_congr_nhds E₀).eq_of_nhds,
    actual_pillow_normalized_signed_affine_laplacian _ ((C₀ t T).of_le (by simp)),L t T,
    actual_general_rhs_flat_collar_exact F P t (f₀ z) B,hF]
  rfl

theorem original_actual_general_flat_joint_pde
    (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (U : SpaceTime→ℝ) (H : ℝ×FourCoreScreen→ℝ)
    (I : Set ℝ) (IO : IsOpen I)
    (C : ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Plane)))
    (C₀ : ∀ t∈I,ContDiff ℝ ∞ (fun x=>U (t,x)))
    (Q : ∀ t∈I,∀ x,H (t,actualPillowPhysicalCover (wrap x))=U (t,x))
    (L : ∀ t∈I,∀ x,rectangularLap pillowPeriods (fun y=>U (t,y)) x=actualGeneralPillowRHS F P (t,x))
    (t : ℝ) (T : t∈I) (s : Bool) (z : ℂ)
    (A : z.re∈Ioo (-8:ℝ) 8) (B : z.im∈Ioo (-8:ℝ) 8)
    (E : concreteFlatSheet s (branchPair z)∈quietExterior) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ =>H (p.1,concreteFlatSheet s (branchPair p.2))) (t,z) ∧
      Δ (fun y=>H (t,concreteFlatSheet s (branchPair y))) z=
        generalPillowContrast F P (t,concreteFlatSheet s (branchPair z)) := by
  let c : Plane := ![1/4,sheetSign s/4]
  have Bp : Continuous branchPair := Complex.continuous_re.prodMk Complex.continuous_im
  have S : Continuous (concreteFlatSheet s ∘ branchPair) :=
    (actual_concrete_flat_sheet_continuous s).comp Bp
  apply general_affine_physical_joint_pde F P U H I IO C C₀ Q L t T z
    (concreteFlatSheet s ∘ branchPair) false s c
  · filter_upwards [Complex.continuous_re.continuousAt (Ioo_mem_nhds A.1 A.2),
      Complex.continuous_im.continuousAt (Ioo_mem_nhds B.1 B.2),
      S.continuousAt (quietExterior_open.mem_nhds E)] with y X Y Z
    rw [←actual_pillow_normalized_face_affine s y]
    exact actual_pillow_physical_face_affine_readback s (branchPair y)
      ⟨X.1.le,X.2.le⟩ ⟨Y.1.le,Y.2.le⟩ Z
  · rw [←actual_pillow_normalized_face_affine s z,actual_pillow_flat_face_affine_readback s
      (branchPair z) ⟨A.1.le,A.2.le⟩ ⟨B.1.le,B.2.le⟩]
    exact actual_pillow_exterior_in_outer_collar E

theorem original_actual_general_edge_joint_pde
    (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (U : SpaceTime→ℝ) (H : ℝ×FourCoreScreen→ℝ)
    (I : Set ℝ) (IO : IsOpen I)
    (C : ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Plane)))
    (C₀ : ∀ t∈I,ContDiff ℝ ∞ (fun x=>U (t,x)))
    (Q : ∀ t∈I,∀ x,H (t,actualPillowPhysicalCover (wrap x))=U (t,x))
    (L : ∀ t∈I,∀ x,rectangularLap pillowPeriods (fun y=>U (t,y)) x=actualGeneralPillowRHS F P (t,x))
    (t : ℝ) (T : t∈I) (axis side : Bool) (z : ℂ) (E : branchPair z∈safeEdgeDomain axis side) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ =>H (p.1,edgeIntoQuiet axis side (branchPair p.2))) (t,z) ∧
      Δ (fun y=>H (t,edgeIntoQuiet axis side (branchPair y))) z=
        generalPillowContrast F P (t,edgeIntoQuiet axis side (branchPair z)) := by
  let c : Plane := if axis then ![pillowCornerCentreCoord side,1/4]
    else ![1/4,pillowCornerCentreCoord side]
  have Bp : Continuous branchPair := Complex.continuous_re.prodMk Complex.continuous_im
  apply general_affine_physical_joint_pde F P U H I IO C C₀ Q L t T z
    (edgeIntoQuiet axis side ∘ branchPair) axis (!side) c
  · filter_upwards [Bp.continuousAt ((safeEdgeDomain_open axis side).mem_nhds E)] with y Y
    rw [←actual_pillow_normalized_edge_affine axis side y]
    exact actual_pillow_physical_edge_affine_readback axis side _ Y
  · rw [←actual_pillow_normalized_edge_affine axis side z,
      actual_pillow_flat_edge_affine_readback axis side _ E.1]
    exact actual_pillow_exterior_in_outer_collar E.2

#print axioms actual_pillow_normalized_signed_affine_laplacian
#print axioms original_actual_general_flat_joint_pde
#print axioms original_actual_general_edge_joint_pde
end SAQG.Full.Gravity.ProductScreen
