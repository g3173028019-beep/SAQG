import Gravity.Section27PillowGeneralCapApexGlue

/-! Connect the faithful scaled-isothermal and circular-weld
representations of one physical H to the original native smoothness
type. All comparisons are within the native open chart domains. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Full.Gravity.ProductScreen.EdgeChart
open Set Filter Function Complex
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1250000

private def pairAsComplex (q : ℝ×ℝ) : ℂ := ⟨q.1,q.2⟩

private theorem pairIsoRoundTrip (q : ℝ×ℝ) : branchPair (pairAsComplex q)=q := by
  cases q
  rfl

private theorem pairAsComplexSmooth : ContDiff ℝ ∞ pairAsComplex :=
  Complex.equivRealProdCLM.symm.contDiff

private theorem complexNormPair (z : ℂ) : ‖z‖=cornerRad (branchPair z) := by
  symm
  change Real.sqrt (z.re^2+z.im^2)=‖z‖
  rw [show z.re^2+z.im^2=normSq z by simp [normSq_apply,pow_two],normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg z)]

def actualPillowNativeToScaledIso (q : ℝ×ℝ) : ℂ :=
  pairAsComplex (cornerScale isoWeldScale⁻¹ (isothermalCapChart q))

theorem actual_pillow_native_to_scaled_iso_smooth :
    ContDiff ℝ ∞ actualPillowNativeToScaledIso := by
  have C : ContDiff ℝ ∞ (cornerScale isoWeldScale⁻¹) := by unfold cornerScale; fun_prop
  exact pairAsComplexSmooth.comp (C.comp actual_cap_isothermal_chart_smooth)

theorem actual_pillow_native_scaled_iso_left_inverse (w : Bool×Bool) (q : ℝ×ℝ) :
    actualPillowIsoPoint w (actualPillowNativeToScaledIso q)=q := by
  apply actual_cap_isothermal_chart_bijective.injective
  change isothermalCapChart (actualCapIsothermalEquiv.symm
    (cornerScale isoWeldScale (branchPair (actualPillowNativeToScaledIso q))))=_
  rw [show isothermalCapChart (actualCapIsothermalEquiv.symm
      (cornerScale isoWeldScale (branchPair (actualPillowNativeToScaledIso q))))=
      cornerScale isoWeldScale (branchPair (actualPillowNativeToScaledIso q))
        from actualCapIsothermalEquiv.apply_symm_apply _]
  unfold actualPillowNativeToScaledIso
  rw [pairIsoRoundTrip]
  apply Prod.ext <;> simp [cornerScale,mul_inv_cancel_left₀ isoWeldScale_pos.ne']

theorem actual_pillow_native_scaled_iso_inside (q : ℝ×ℝ) (B : cornerRad q<4) :
    ‖actualPillowNativeToScaledIso q‖<resolvedCutoffSquare := by
  rw [complexNormPair,actualPillowNativeToScaledIso,pairIsoRoundTrip,
    corner_scale_rad _ (inv_nonneg.2 isoWeldScale_pos.le),actual_cap_isothermal_chart_radius]
  apply (inv_mul_lt_iff₀ isoWeldScale_pos).2
  rw [show resolvedCutoffSquare=(concreteWeldRadius 4)^2 from rfl,
    ←actual_cap_isothermal_radius_weld_collar 4 (by norm_num)]
  exact actual_cap_isothermal_radius_increasing B

theorem actual_general_output_native_cap_smooth
    (H : ℝ×FourCoreScreen→ℝ) (w : Bool×Bool) (t : ℝ) (q : ℝ×ℝ) (B : cornerRad q<4)
    (C : ∀ z, ‖z‖<resolvedCutoffSquare →
      ContDiffAt ℝ ∞ (generalPillowCapOutput H w) (t,z)) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × (ℝ×ℝ)=>H (p.1,capCartesianToScreen w p.2)) (t,q) := by
  let a : ℝ × (ℝ×ℝ)→ℝ × ℂ := fun p=>(p.1,actualPillowNativeToScaledIso p.2)
  have D : ContDiff ℝ ∞ a := contDiff_fst.prodMk
    (actual_pillow_native_to_scaled_iso_smooth.comp contDiff_snd)
  have E : ContDiffAt ℝ ∞ (generalPillowCapOutput H w) (a (t,q)) :=
    C _ (actual_pillow_native_scaled_iso_inside q B)
  have W : generalPillowCapOutput H w ∘ a =
      (fun p=>H (p.1,capCartesianToScreen w p.2)) := by
    funext p
    unfold generalPillowCapOutput actualPillowIsoScalar a
    simp only [comp_apply,actual_pillow_native_scaled_iso_left_inverse]
  simpa only [W] using E.comp (t,q) D.contDiffAt

theorem actual_general_all_chart_joint_smooth_is_original_native
    (H : ℝ×FourCoreScreen→ℝ) (I : Set ℝ)
    (C : ∀ t∈I,∀ w : Bool×Bool, ∀ z : ℂ, ‖z‖<resolvedCutoffSquare →
      ContDiffAt ℝ ∞ (generalPillowCapOutput H w) (t,z))
    (S : ∀ t∈I,∀ s : Bool, ∀ z : ℂ, z.re∈Ioo (-8:ℝ) 8 → z.im∈Ioo (-8:ℝ) 8 →
      concreteFlatSheet s (branchPair z)∈quietExterior →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℂ=>H (p.1,concreteFlatSheet s (branchPair p.2))) (t,z))
    (E : ∀ t∈I,∀ axis side : Bool, ∀ z : ℂ, branchPair z∈safeEdgeDomain axis side →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℂ=>H (p.1,edgeIntoQuiet axis side (branchPair p.2))) (t,z))
    (W : ∀ t∈I,∀ w : Bool×Bool, ∀ z : ℂ, branchPair z∈OldWeldAnnulus →
      ContDiffAt ℝ ∞
        (fun p : ℝ × ℂ=>actualPillowWeldScalar (fun x=>H (p.1,x)) w p.2) (t,z)) :
    ActualTimeNativeSmooth I H := by
  intro j t T q J
  let b : ℝ × (ℝ×ℝ)→ℝ × ℂ := fun p=>(p.1,pairAsComplex p.2)
  have D : ContDiff ℝ ∞ b := contDiff_fst.prodMk (pairAsComplexSmooth.comp contDiff_snd)
  cases j with
  | cap w =>
    exact actual_general_output_native_cap_smooth H w t q J (C t T w)
  | flat s =>
    have ⟨⟨X,Y⟩,Jw⟩ := J
    have A : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ=>H (p.1,concreteFlatSheet s (branchPair p.2))) (b (t,q)) :=
      S t T s (pairAsComplex q) X Y ((pairIsoRoundTrip q).symm ▸ Jw)
    have B := A.comp (t,q) D.contDiffAt
    have R : (fun p : ℝ × ℂ=>H (p.1,concreteFlatSheet s (branchPair p.2))) ∘ b =
        (fun p : ℝ × (ℝ×ℝ)=>H (p.1,actualScalarChartToScreen (.flat s) p.2)) := by
      funext p
      change H (p.1,concreteFlatSheet s (branchPair (pairAsComplex p.2)))=
        H (p.1,concreteFlatSheet s p.2)
      rw [pairIsoRoundTrip]
    rwa [R] at B
  | edge axis side =>
    have A : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ=>H (p.1,edgeIntoQuiet axis side (branchPair p.2)))
        (b (t,q)) := E t T axis side (pairAsComplex q) ((pairIsoRoundTrip q).symm ▸ J)
    have B := A.comp (t,q) D.contDiffAt
    have R : (fun p : ℝ × ℂ=>H (p.1,edgeIntoQuiet axis side (branchPair p.2))) ∘ b =
        (fun p : ℝ × (ℝ×ℝ)=>H (p.1,actualScalarChartToScreen (.edge axis side) p.2)) := by
      funext p
      change H (p.1,edgeIntoQuiet axis side (branchPair (pairAsComplex p.2)))=
        H (p.1,edgeIntoQuiet axis side p.2)
      rw [pairIsoRoundTrip]
    rwa [R] at B
  | weld w =>
    have A : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ=>actualPillowWeldScalar (fun x=>H (p.1,x)) w p.2)
        (b (t,q)) := W t T w (pairAsComplex q) ((pairIsoRoundTrip q).symm ▸ J)
    apply (A.comp (t,q) D.contDiffAt).congr_of_eventuallyEq
    have J₀ : q∈OldWeldAnnulus := J
    filter_upwards [continuous_snd.continuousAt (actual_old_weld_annulus_is_open.mem_nhds J₀)] with p P
    change H (p.1,actualScalarChartToScreen (.weld w) p.2)=
      actualPillowWeldScalar (fun x=>H (p.1,x)) w (pairAsComplex p.2)
    unfold actualPillowWeldScalar
    have P₀ : p.2∈OldWeldAnnulus := P
    rw [show branchPair (pairAsComplex p.2)=p.2 from pairIsoRoundTrip _,dite_eq_left P₀]
    exact congrArg (fun x=>H (p.1,x)) (actual_scalar_weld_native_inverse w ⟨p.2,P₀⟩)

#print axioms actual_pillow_native_scaled_iso_left_inverse
#print axioms actual_pillow_native_scaled_iso_inside
#print axioms actual_general_output_native_cap_smooth
#print axioms actual_general_all_chart_joint_smooth_is_original_native
end
end SAQG.Full.Gravity.ProductScreen

