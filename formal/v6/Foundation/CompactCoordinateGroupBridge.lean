import Foundation.CompactCoordinateEuler
import Foundation.WessZuminoAffineFace

/-! Compare, in any supplied genuine smooth compact group chart,
both terms of the derived coordinate field equation to the actual
matrix currents and the actual phased Cartan three-form. The
hypothesis on (B) is exactly the source's local potential convention;
no global boundary trivialization is introduced. -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def coordCompactVariationMap (X η : NullEmbedChart → E)
    (q : ℝ × NullEmbedChart) : E := X q.2+q.1 • η q.2

theorem coordCompactVariationMap_contDiff (X η : NullEmbedChart → E)
    (hX : ContDiff ℝ 2 X) (hη : ContDiff ℝ 2 η) :
    ContDiff ℝ 2 (coordCompactVariationMap X η) :=
  (hX.comp contDiff_snd).add (contDiff_fst.smul (hη.comp contDiff_snd))

theorem coordCompactVariationMap_jet (X η : NullEmbedChart → E)
    (p a : NullEmbedChart) (t : ℝ)
    (hX : DifferentiableAt ℝ X p) (hη : DifferentiableAt ℝ η p) :
    fderiv ℝ (coordCompactVariationMap X η) ((0:ℝ),p) (t,a) =
      nullEmbedJet X p a+t • η p := by
  let P := ContinuousLinearMap.snd ℝ ℝ NullEmbedChart
  let Q := ContinuousLinearMap.fst ℝ ℝ NullEmbedChart
  have hx := hX.hasFDerivAt.comp ((0:ℝ),p) P.hasFDerivAt
  have hh := hη.hasFDerivAt.comp ((0:ℝ),p) P.hasFDerivAt
  have h := hx.add (Q.hasFDerivAt.smul hh)
  change fderiv ℝ ((X ∘ P)+(Q : (ℝ × NullEmbedChart) → ℝ) • (η ∘ P)) ((0:ℝ),p) (t,a) = _
  rw [h.fderiv]
  change nullEmbedJet X p a+((0:ℝ) • (fderiv ℝ η p a)+t • η p) = _
  simp

theorem coordCompactKinetic_matches_group_current (M : NullTargetMetric E) (χ : SmoothSU3 E)
    (hMetric : ∀ x u v, M.metric x u v = cutTracePair (current χ x u) (current χ x v))
    (C : C1FaceCoefficients NullEmbedChart) (X : NullEmbedChart → E)
    (hX : ContDiff ℝ 2 X) (p : NullEmbedChart) :
    coordCompactKinetic M C X p =
      compactKineticDensity (C.form p) (current (pullbackSmoothSU3 χ X hX) p nullU)
        (current (pullbackSmoothSU3 χ X hX) p nullV) := by
  simp only [coordCompactKinetic,hMetric,pullbackSmoothSU3_current,compactKineticDensity,nullEmbedJet]
  ring

theorem coordCompactTorsion_matches_actual_Cartan (χ : SmoothSU3 E) (B : WZTwoFormOn E)
    (w : ℝ) (hB : ∀ x u v z, extDeriv B x ![u,v,z] = w*(cubeDensity χ u v z x).re)
    (X η : NullEmbedChart → E) (hX : ContDiff ℝ 2 X) (hη : ContDiff ℝ 2 η) (p : NullEmbedChart) :
    let U := pullbackSmoothSU3 χ (coordCompactVariationMap X η) (coordCompactVariationMap_contDiff X η hX hη)
    coordCompactTorsionForce B X p (η p) =
      w*(3*cartanDensity U (1,(0:NullEmbedChart)) (0,nullU) (0,nullV) (0,p)).re := by
  dsimp only
  rw [coordCompactTorsionForce,hB]
  unfold cubeDensity cartanDensity
  rw [traceWedgeCube_eq]
  simp only [pullbackSmoothSU3_current,coordCompactVariationMap_jet X η p _ _
    (hX.differentiable (by decide) p) (hη.differentiable (by decide) p),
    coordCompactVariationMap,zero_smul,one_smul,add_zero]
  change _ = w*(3*cartan (current χ (X p) (nullEmbedJet X p 0+η p))
      (current χ (X p) (nullEmbedJet X p nullU)) (current χ (X p) (nullEmbedJet X p nullV))).re
  simp [nullEmbedJet]

theorem coordAuxiliaryDensitized_scale (T κ : ℝ) (γ : C1FaceCoefficients NullEmbedChart)
    (hγ : ∀ q, (γ.form q).det < 0) (p : NullEmbedChart) :
    (auxiliaryCompactCoefficients T κ γ hγ).form p =
      auxScale (-T*κ) ((auxiliaryCompactCoefficients (-1) 1 γ hγ).form p) := by
  change auxKineticValues T κ (γ.form p) = auxScale (-T*κ) (auxKineticValues (-1) 1 (γ.form p))
  norm_num [auxKineticValues,auxScale,neg_mul] <;> (congr 1 <;> ring) <;> trivial

theorem coordCov_const_smul (M : NullTargetMetric E) (X Y : NullEmbedChart → E)
    (p a : NullEmbedChart) (r : ℝ) (hY : DifferentiableAt ℝ Y p) :
    nullEmbedCov M X (fun q => r • Y q) p a = r • nullEmbedCov M X Y p a := by
  have he : nullEmbedJet (fun q => r • Y q) p a = r • nullEmbedJet Y p a := by
    change fderiv ℝ (r • Y) p a = _
    rw [(hY.hasFDerivAt.const_smul r).fderiv]
    rfl
  unfold nullEmbedCov
  rw [he,map_smul,smul_add]

theorem coordCompactCovDiv_scale_of_auxiliary (M : NullTargetMetric E) (T κ : ℝ)
    (γ : C1FaceCoefficients NullEmbedChart) (hγ : ∀ q, (γ.form q).det < 0)
    (X : NullEmbedChart → E) (hX : ContDiff ℝ 2 X) (p : NullEmbedChart) :
    coordCompactCovDiv M (auxiliaryCompactCoefficients T κ γ hγ) X p =
      (-T*κ) • coordCompactCovDiv M (auxiliaryCompactCoefficients (-1) 1 γ hγ) X p := by
  let C := auxiliaryCompactCoefficients T κ γ hγ
  let D := auxiliaryCompactCoefficients (-1) 1 γ hγ
  have hU : coordCompactMomU C X = fun q => (-T*κ) • coordCompactMomU D X q := by
    funext q
    unfold coordCompactMomU
    rw [show C.form q = auxScale (-T*κ) (D.form q) from coordAuxiliaryDensitized_scale T κ γ hγ q]
    simp only [auxScale,smul_add,mul_smul]
  have hV : coordCompactMomV C X = fun q => (-T*κ) • coordCompactMomV D X q := by
    funext q
    unfold coordCompactMomV
    rw [show C.form q = auxScale (-T*κ) (D.form q) from coordAuxiliaryDensitized_scale T κ γ hγ q]
    simp only [auxScale,smul_add,mul_smul]
  change coordCompactCovDiv M C X p = (-T*κ) • coordCompactCovDiv M D X p
  unfold coordCompactCovDiv
  rw [hU,hV,coordCov_const_smul M X _ p nullU _ (coordCompactMomU_diff D X hX p),
    coordCov_const_smul M X _ p nullV _ (coordCompactMomV_diff D X hX p),smul_add]

theorem coordExterior_swap_last (B : WZTwoFormOn E) (x v u s : E) :
    extDeriv B x ![v,s,u] = -extDeriv B x ![v,u,s] := by
  have he : (![v,s,u] : Fin 3 → E) = ![v,u,s] ∘ Equiv.swap (1:Fin 3) 2 := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact (extDeriv B x).toAlternatingMap.map_swap ![v,u,s] (by decide : (1:Fin 3) ≠ 2)

/-- Exact coefficient of manuscript (440–451): explicit (Tκ)
multiplying the actual positive densitized inverse, and the half of
the two signed epsilon components of the genuine exterior derivative. -/
theorem coordCompactEL_matches_printed (M : NullTargetMetric E) (B : WZTwoFormOn E)
    (T κ : ℝ) (γ : C1FaceCoefficients NullEmbedChart) (hγ : ∀ q, (γ.form q).det < 0)
    (X : NullEmbedChart → E) (hX : ContDiff ℝ 2 X) (p : NullEmbedChart) (v : E) :
    coordCompactEL M B (auxiliaryCompactCoefficients T κ γ hγ) X p v =
      (T*κ)*M.metric (X p) v (coordCompactCovDiv M (auxiliaryCompactCoefficients (-1) 1 γ hγ) X p)+
        (extDeriv B (X p) ![v,nullEmbedJet X p nullU,nullEmbedJet X p nullV]-
          extDeriv B (X p) ![v,nullEmbedJet X p nullV,nullEmbedJet X p nullU])/2 := by
  unfold coordCompactEL coordCompactTorsionForce
  rw [coordCompactCovDiv_scale_of_auxiliary M T κ γ hγ X hX p,coordExterior_swap_last]
  simp only [map_smul,smul_eq_mul]
  ring

#print axioms coordCompactKinetic_matches_group_current
#print axioms coordCompactTorsion_matches_actual_Cartan
#print axioms coordCompactEL_matches_printed

end SAQG.Foundation.WessZumino
