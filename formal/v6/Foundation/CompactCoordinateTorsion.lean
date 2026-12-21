import Foundation.NullEmbeddingPolyakov
import Foundation.WessZuminoExactFormBox
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-! Long manuscript lines 439–451: in an actual local target potential
(B), the first variation of the pullback density (B(X_t,X_s))
is its exterior derivative on the real three tangent vectors plus the
two explicit boundary fluxes. Mixed second derivatives cancel by the
genuine alternating form, not by a prescribed torsion coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def coordBPair (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) : ℝ := ω ![u,v]

noncomputable def coordBDeriv (B : WZTwoFormOn E) (x a u v : E) : ℝ :=
  coordBPair (fderiv ℝ B x a) u v

theorem coordBPair_swap (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    coordBPair ω v u = -coordBPair ω u v := by
  have h : (![v,u] : Fin 2 → E) = ![u,v] ∘ Equiv.swap (0:Fin 2) 1 := by
    funext i
    fin_cases i <;> rfl
  unfold coordBPair
  rw [h]
  exact ω.toAlternatingMap.map_swap ![u,v] (by decide : (0:Fin 2) ≠ 1)

theorem coordBDeriv_fixed_args (B : WZTwoFormOn E) (x a u v : E)
    (hB : DifferentiableAt ℝ B x) :
    dR (fun y => coordBPair (B y) u v) x a = coordBDeriv B x a u v := by
  let P := ContinuousAlternatingMap.apply ℝ E ℝ ![u,v]
  change fderiv ℝ (P ∘ B) x a = _
  rw [(P.hasFDerivAt.comp x hB.hasFDerivAt).fderiv]
  rfl

theorem coordExterior_expanded (B : WZTwoFormOn E) (x a u v : E)
    (hB : DifferentiableAt ℝ B x) :
    extDeriv B x ![a,u,v] =
      coordBDeriv B x a u v - coordBDeriv B x u a v + coordBDeriv B x v a u := by
  have h0 : (0:Fin 3).removeNth (![a,u,v] : Fin 3 → E) = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  have h1 : (1:Fin 3).removeNth (![a,u,v] : Fin 3 → E) = ![a,v] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (2:Fin 3).removeNth (![a,u,v] : Fin 3 → E) = ![a,u] := by
    funext i
    fin_cases i <;> rfl
  rw [extDeriv_apply hB,Fin.sum_univ_three,h0,h1,h2]
  rw [show (![a,u,v] : Fin 3 → E) 0 = a from rfl,
    show (![a,u,v] : Fin 3 → E) 1 = u from rfl,
    show (![a,u,v] : Fin 3 → E) 2 = v from rfl]
  norm_num [smul_eq_mul]
  change dR (fun y => coordBPair (B y) u v) x a +
      -(dR (fun y => coordBPair (B y) a v) x u) +
      dR (fun y => coordBPair (B y) a u) x v = _
  rw [coordBDeriv_fixed_args B x a u v hB,coordBDeriv_fixed_args B x u a v hB,
    coordBDeriv_fixed_args B x v a u hB]
  ring

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem coordBPair_chainDeriv (B : WZTwoFormOn E) (X U V : F → E) (p a : F)
    (hB : DifferentiableAt ℝ B (X p)) (hX : DifferentiableAt ℝ X p)
    (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p) :
    dR (fun q => coordBPair (B (X q)) (U q) (V q)) p a =
      coordBDeriv B (X p) (fderiv ℝ X p a) (U p) (V p) +
      coordBPair (B (X p)) (fderiv ℝ U p a) (V p) +
      coordBPair (B (X p)) (U p) (fderiv ℝ V p a) := by
  let G (i : Fin 2) (q : F) : E := (![U q,V q] : Fin 2 → E) i
  have hG : ∀ i : Fin 2, DifferentiableAt ℝ (G i) p := by
    intro i
    fin_cases i
    · exact hU
    · exact hV
  have hP := hB.hasFDerivAt.comp p hX.hasFDerivAt
  have hR := fderiv_continuousAlternatingMap_apply_apply
    (f := B ∘ X) (g := G) hP.differentiableAt hG a
  have hTuple (q : F) : (G · q) = ![U q,V q] := rfl
  have hu : G 0 = U := rfl
  have hv : G 1 = V := rfl
  have h0 (d : E) : Function.update (G · p) 0 d = ![d,V p] := by
    rw [hTuple]
    funext i
    fin_cases i <;> simp
  have h1 (d : E) : Function.update (G · p) 1 d = ![U p,d] := by
    rw [hTuple]
    funext i
    fin_cases i <;> simp
  rw [hP.fderiv,Fin.sum_univ_two,h0,h1,hTuple,hu,hv] at hR
  change dR (fun q => coordBPair (B (X q)) (U q) (V q)) p a = _
  exact (show dR (fun q => coordBPair (B (X q)) (U q) (V q)) p a =
      coordBDeriv B (X p) (fderiv ℝ X p a) (U p) (V p) +
      (coordBPair (B (X p)) (fderiv ℝ U p a) (V p) +
        coordBPair (B (X p)) (U p) (fderiv ℝ V p a)) from hR).trans (add_assoc _ _ _).symm

noncomputable def coordBActionDensity (B : WZTwoFormOn E) (X : NullEmbedChart → E)
    (p : NullEmbedChart) : ℝ :=
  coordBPair (B (X p)) (nullEmbedJet X p nullU) (nullEmbedJet X p nullV)

noncomputable def coordBTangentBoundary (B : WZTwoFormOn E) (X η : NullEmbedChart → E)
    (p : NullEmbedChart) : ℝ :=
  dR (fun q => coordBPair (B (X q)) (η q) (nullEmbedJet X q nullV)) p nullU +
    dR (fun q => coordBPair (B (X q)) (nullEmbedJet X q nullU) (η q)) p nullV

theorem coordBAction_actual_variation (B : WZTwoFormOn E) (hB : ContDiff ℝ 1 B)
    (X η : NullEmbedChart → E) (hX : ContDiff ℝ 2 X) (p : NullEmbedChart)
    (hη : DifferentiableAt ℝ η p) :
    HasDerivAt (fun t => coordBActionDensity B (nullEmbedVariation X η t) p)
      (extDeriv B (X p) ![η p,nullEmbedJet X p nullU,nullEmbedJet X p nullV]+
        coordBTangentBoundary B X η p) 0 := by
  let U := fun q => nullEmbedJet X q nullU
  let V := fun q => nullEmbedJet X q nullV
  let f (t : ℝ) := X p+t • η p
  let g (t : ℝ) := U p+t • nullEmbedJet η p nullU
  let h (t : ℝ) := V p+t • nullEmbedJet η p nullV
  have hf : HasDerivAt f (η p) 0 := nullEmbedVariation_line _ _
  have hg : HasDerivAt g (nullEmbedJet η p nullU) 0 := nullEmbedVariation_line _ _
  have hh : HasDerivAt h (nullEmbedJet η p nullV) 0 := nullEmbedVariation_line _ _
  have hf0 : f 0 = X p := by simp [f]
  have hg0 : g 0 = U p := by simp [g]
  have hh0 : h 0 = V p := by simp [h]
  have hBf : DifferentiableAt ℝ B (f 0) := hf0.symm ▸ hB.differentiable (by decide) (X p)
  have hD : DifferentiableAt ℝ (fun t => coordBPair (B (f t)) (g t) (h t)) 0 := by
    let G (i : Fin 2) (t : ℝ) : E := (![g t,h t] : Fin 2 → E) i
    have hG : ∀ i : Fin 2, DifferentiableAt ℝ (G i) 0 := by
      intro i
      fin_cases i
      · exact hg.differentiableAt
      · exact hh.differentiableAt
    exact (hBf.comp 0 hf.differentiableAt).continuousAlternatingMap_apply hG
  have hAct := hD.hasDerivAt
  rw [← fderiv_apply_one_eq_deriv] at hAct
  change HasDerivAt _ (dR (fun t => coordBPair (B (f t)) (g t) (h t)) 0 1) _ at hAct
  rw [coordBPair_chainDeriv B f g h 0 1 hBf hf.differentiableAt hg.differentiableAt hh.differentiableAt,
    fderiv_apply_one_eq_deriv,fderiv_apply_one_eq_deriv,fderiv_apply_one_eq_deriv,
    hf.deriv,hg.deriv,hh.deriv,hf0,hg0,hh0] at hAct
  have hXd := hX.differentiable (by decide) p
  have hUd := (nullEmbedJet_contDiff X hX nullU).differentiable (by decide) p
  have hVd := (nullEmbedJet_contDiff X hX nullV).differentiable (by decide) p
  have hb := hB.differentiable (by decide) (X p)
  have hForm : (fun t => coordBActionDensity B (nullEmbedVariation X η t) p) =
      fun t => coordBPair (B (f t)) (g t) (h t) := by
    funext t
    unfold coordBActionDensity f g h U V
    rw [nullEmbedVariedJet X η p nullU t hXd hη,nullEmbedVariedJet X η p nullV t hXd hη]
    rfl
  rw [hForm]
  have hc : extDeriv B (X p) ![η p,U p,V p]+coordBTangentBoundary B X η p =
      coordBDeriv B (X p) (η p) (U p) (V p) +
      coordBPair (B (X p)) (nullEmbedJet η p nullU) (V p) +
      coordBPair (B (X p)) (U p) (nullEmbedJet η p nullV) := by
    unfold coordBTangentBoundary
    rw [coordBPair_chainDeriv B X η V p nullU hb hXd hη hVd,
      coordBPair_chainDeriv B X U η p nullV hb hXd hUd hη,
      coordExterior_expanded B (X p) (η p) (U p) (V p) hb]
    have hm : fderiv ℝ V p nullU = fderiv ℝ U p nullV := by
      change nullEmbedJet (fun q => nullEmbedJet X q nullV) p nullU =
        nullEmbedJet (fun q => nullEmbedJet X q nullU) p nullV
      rw [nullEmbedMixedJet X hX,nullEmbedMixedJet X hX]
      exact hX.contDiffAt.isSymmSndFDerivAt (by simp) nullU nullV
    rw [hm,coordBPair_swap (B (X p)) (fderiv ℝ U p nullV) (η p)]
    change _ = _
    have hsym : coordBDeriv B (X p) (U p) (η p) (V p) =
        coordBDeriv B (X p) (fderiv ℝ X p nullU) (η p) (V p) := rfl
    have hv : coordBDeriv B (X p) (fderiv ℝ X p nullV) (U p) (η p) =
        -coordBDeriv B (X p) (V p) (η p) (U p) :=
      coordBPair_swap (fderiv ℝ B (X p) (V p)) (η p) (U p)
    rw [hsym,hv]
    unfold nullEmbedJet
    ring
  exact hc ▸ hAct

#print axioms coordBAction_actual_variation

end SAQG.Foundation.WessZumino
