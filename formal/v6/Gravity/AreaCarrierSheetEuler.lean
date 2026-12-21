import Foundation.CompactCoordinateEuler
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! Original local determinant-plus-internal-form Euler law,
§26 (lines 7294–7352). The finite Gram is varied before restriction
to the advected diagonal gauge. The exact divergence terms are kept. -/
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
open SAQG.Foundation SAQG.Foundation.WessZumino
noncomputable section
namespace SAQG.Gravity.AreaCarrier
set_option maxHeartbeats 1700000
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev SheetChart := NullEmbedChart

def carrierMapActionDensity (M : NullTargetMetric W) (B : WZTwoFormOn W)
    (T : ℝ) (Z : SheetChart→W) (p : SheetChart) : ℝ :=
  (-T)*Real.sqrt (-(nullEmbedMetricGram M Z p).det)+T*coordBActionDensity B Z p

def carrierTimeVelocity (Z : SheetChart→W) (p : SheetChart) : W := nullEmbedJet Z p nullU

def carrierEdgeVelocity (Z : SheetChart→W) (lam : SheetChart→ℝ) (p : SheetChart) : W :=
  (lam p)⁻¹ • nullEmbedJet Z p nullV

def carrierGaugeAt (M : NullTargetMetric W) (Z : SheetChart→W)
    (lam Λ : SheetChart→ℝ) (p : SheetChart) : Prop :=
  nullEmbedMetricGram M Z p=⟨-Λ p,0,(Λ p)*(lam p)^2⟩

def carrierVariableDensitizedInverse (T : ℝ) (lam : SheetChart→ℝ)
    (hl : ContDiff ℝ 1 lam) (hp : ∀ q,0<lam q) : C1FaceCoefficients SheetChart :=
  ⟨fun p => ⟨T*lam p,0,-T/lam p⟩,contDiff_const.mul hl,contDiff_const,
    contDiff_const.div hl (fun q => (hp q).ne')⟩

private theorem physical_det_map_area_variation (M : NullTargetMetric W)
    (T : ℝ) (Z η : SheetChart→W) (p : SheetChart) (lam Λ : SheetChart→ℝ)
    (hZ : DifferentiableAt ℝ Z p) (hη : DifferentiableAt ℝ η p)
    (hl : 0<lam p) (hΛ : 0<Λ p) (hg : carrierGaugeAt M Z lam Λ p) :
    let a := coordMetricVariationPair M Z η p nullU nullU
    let c := coordMetricVariationPair M Z η p nullV nullV
    HasDerivAt (fun ε : ℝ => (-T)*Real.sqrt
      (-(nullEmbedMetricGram M (nullEmbedVariation Z η ε) p).det))
      (T*lam p/2*a+(-T/lam p)/2*c) 0 := by
  intro a c
  let G := fun ε : ℝ => nullEmbedMetricGram M (nullEmbedVariation Z η ε) p
  let r := fun ε : ℝ => -(G ε).det
  have hz0 : nullEmbedVariation Z η 0 = Z := by
    funext q
    simp [nullEmbedVariation]
  have h0 : G 0=⟨-Λ p,0,Λ p*(lam p)^2⟩ := by unfold G; rw [hz0]; exact hg
  have hA : HasDerivAt (fun ε => (G ε).tt) a 0 :=
    coordMetricPair_actual_variation M Z η p nullU nullU hZ hη
  have hB := coordMetricPair_actual_variation M Z η p nullU nullV hZ hη
  have hB' : HasDerivAt (fun ε => (G ε).ts) (coordMetricVariationPair M Z η p nullU nullV) 0 := hB
  have hC : HasDerivAt (fun ε => (G ε).ss) c 0 :=
    coordMetricPair_actual_variation M Z η p nullV nullV hZ hη
  have hR : HasDerivAt r (Λ p*(c-(lam p)^2*a)) 0 := by
    have H := HasDerivAt.neg (HasDerivAt.fun_sub (hA.fun_mul hC) (hB'.fun_mul hB'))
    rw [h0] at H
    simp only [mul_zero,zero_mul,add_zero,sub_zero] at H
    change HasDerivAt r (-(a*(Λ p*(lam p)^2)+(-Λ p)*c)) 0 at H
    have he : -(a*(Λ p*(lam p)^2)+(-Λ p)*c)=Λ p*(c-(lam p)^2*a) := by ring
    rwa [he] at H
  have hr0 : r 0=(Λ p*lam p)^2 := by
    unfold r
    rw [h0]
    simp only [Sym2.det,mul_zero,sub_zero]
    ring
  have hs : Real.sqrt (r 0)=Λ p*lam p := by
    rw [hr0, Real.sqrt_sq (mul_nonneg hΛ.le hl.le)]
  have hn : r 0≠0 := by rw [hr0]; positivity
  have H := ((Real.hasDerivAt_sqrt hn).comp 0 hR).const_mul (-T)
  have he : (-T)*((1/(2*Real.sqrt (r 0)))*(Λ p*(c-(lam p)^2*a)))=
      T*lam p/2*a+(-T/lam p)/2*c := by
    rw [hs]
    field_simp [hl.ne',hΛ.ne']
    ring
  rw [←he]
  exact H

def carrierAreaBoundary (M : NullTargetMetric W) (Z η : SheetChart→W)
    (T : ℝ) (lam : SheetChart→ℝ) (hl : ContDiff ℝ 1 lam)
    (hpos : ∀ q,0<lam q) (p : SheetChart) : ℝ :=
  coordKineticTangentBoundary M (carrierVariableDensitizedInverse T lam hl hpos) Z η p

theorem original_carrier_map_action_boundary_and_bulk (M : NullTargetMetric W)
    (B : WZTwoFormOn W) (hB : ContDiff ℝ 1 B)
    (T : ℝ) (Z η : SheetChart→W) (hZ : ContDiff ℝ 2 Z) (p : SheetChart)
    (hη : DifferentiableAt ℝ η p) (lam Λ : SheetChart→ℝ)
    (hl : ContDiff ℝ 1 lam) (hp : ∀ q,0<lam q) (hΛ : 0<Λ p)
    (hg : carrierGaugeAt M Z lam Λ p) :
    let C := carrierVariableDensitizedInverse T lam hl hp
    HasDerivAt (fun ε : ℝ => carrierMapActionDensity M B T (nullEmbedVariation Z η ε) p)
      (carrierAreaBoundary M Z η T lam hl hp p+T*coordBTangentBoundary B Z η p+
        (-M.metric (Z p) (η p) (coordCompactCovDiv M C Z p)+
          T*coordCompactTorsionForce B Z p (η p))) 0 := by
  intro C
  have hD := physical_det_map_area_variation M T Z η p lam Λ
    (hZ.differentiable (by decide) p) hη (hp p) hΛ hg
  have hK : HasDerivAt (fun ε : ℝ => (-T)*Real.sqrt
        (-(nullEmbedMetricGram M (nullEmbedVariation Z η ε) p).det))
      (coordKineticRawVariation M C Z η p) 0 := by
    simpa only [coordKineticRawVariation,C,carrierVariableDensitizedInverse,zero_mul,add_zero] using hD
  rw [coordKineticRawVariation_by_parts M C Z η p hZ hη] at hK
  have hW := (coordBAction_actual_variation B hB Z η hZ p hη).const_mul T
  have h := hK.fun_add hW
  change HasDerivAt (fun ε : ℝ => carrierMapActionDensity M B T (nullEmbedVariation Z η ε) p) _ 0 at h
  convert h using 1
  simp only [carrierAreaBoundary,coordCompactTorsionForce,C]
  ring

/-- The local Euler equation for compactly supported variations: the
first differential of the full density has exactly the two boundary
divergences. This is imposed on solutions, not the desired ray law. -/
def actualCarrierInteriorCritical (M : NullTargetMetric W) (B : WZTwoFormOn W)
    (T : ℝ) (Z : SheetChart→W) (lam : SheetChart→ℝ) (hl : ContDiff ℝ 1 lam)
    (hpos : ∀ q,0<lam q) (p : SheetChart) : Prop :=
  ∀ η : SheetChart→W, DifferentiableAt ℝ η p →
    HasDerivAt (fun ε : ℝ => carrierMapActionDensity M B T (nullEmbedVariation Z η ε) p)
      (carrierAreaBoundary M Z η T lam hl hpos p+T*coordBTangentBoundary B Z η p) 0

private theorem carrierCov_variable_smul (M : NullTargetMetric W)
    (Z Y : SheetChart→W) (f : SheetChart→ℝ) (p a : SheetChart)
    (hY : DifferentiableAt ℝ Y p) (hf : DifferentiableAt ℝ f p) :
    nullEmbedCov M Z (fun q => f q • Y q) p a=
      f p • nullEmbedCov M Z Y p a+(dR f p a) • Y p := by
  unfold nullEmbedCov nullEmbedJet dR
  rw [fderiv_fun_smul hf hY]
  have he : (f p • fderiv ℝ Y p+(fderiv ℝ f p).smulRight (Y p)) a=
      f p • fderiv ℝ Y p a+(fderiv ℝ f p a) • Y p := rfl
  rw [he,map_smul,smul_add]
  abel

private theorem carrierCov_const_smul (M : NullTargetMetric W)
    (Z Y : SheetChart→W) (T : ℝ) (p a : SheetChart) (hY : DifferentiableAt ℝ Y p) :
    nullEmbedCov M Z (fun q => T • Y q) p a=T • nullEmbedCov M Z Y p a := by
  rw [carrierCov_variable_smul M Z Y (fun _ => T) p a hY (differentiableAt_const T)]
  simp [dR]

private theorem carrier_edge_smooth (Z : SheetChart→W) (lam : SheetChart→ℝ)
    (hZ : ContDiff ℝ 2 Z) (hl : ContDiff ℝ 1 lam) (hp : ∀ q,0<lam q) :
    ContDiff ℝ 1 (carrierEdgeVelocity Z lam) :=
  (hl.inv (fun q => (hp q).ne')).smul (nullEmbedJet_contDiff Z hZ nullV)

def carrierAlpha (lam : SheetChart→ℝ) (p : SheetChart) : ℝ := -(dR lam p nullU)/(lam p)

def carrierAlongTime (M : NullTargetMetric W) (Z W' : SheetChart→W) (p : SheetChart) : W :=
  nullEmbedCov M Z W' p nullU

def carrierAlongEdge (M : NullTargetMetric W) (Z W' : SheetChart→W)
    (lam : SheetChart→ℝ) (p : SheetChart) : W :=
  (lam p)⁻¹ • nullEmbedCov M Z W' p nullV

theorem original_carrier_advected_mixed_covariant (M : NullTargetMetric W)
    (Z : SheetChart→W) (hZ : ContDiff ℝ 2 Z) (lam : SheetChart→ℝ)
    (hl : ContDiff ℝ 1 lam) (hp : ∀ q,0<lam q) (p : SheetChart) :
    let V := carrierTimeVelocity Z
    let E := carrierEdgeVelocity Z lam
    carrierAlongTime M Z E p-carrierAlongEdge M Z V lam p=carrierAlpha lam p • E p := by
  intro V E
  have he : (fun q => lam q • E q)=(fun q => nullEmbedJet Z q nullV) := by
    funext q
    unfold E carrierEdgeVelocity
    rw [smul_smul,mul_inv_cancel₀ (hp q).ne',one_smul]
  have hc := nullEmbedCov_mixed M Z hZ p nullU nullV
  rw [←he,carrierCov_variable_smul M Z E lam p nullU
    ((carrier_edge_smooth Z lam hZ hl hp).differentiable (by decide) p)
    (hl.differentiable (by decide) p)] at hc
  change lam p • carrierAlongTime M Z E p+(dR lam p nullU) • E p=
    nullEmbedCov M Z V p nullV at hc
  have he' := congrArg (fun v : W => (lam p)⁻¹ • v) hc
  simp only [smul_add,smul_smul,inv_mul_cancel₀ (hp p).ne',one_smul] at he'
  unfold carrierAlongEdge carrierAlpha
  rw [show (lam p)⁻¹ • nullEmbedCov M Z V p nullV =
    carrierAlongTime M Z E p + ((lam p)⁻¹*dR lam p nullU) • E p from he'.symm]
  rw [show -(dR lam p nullU)/lam p=-((lam p)⁻¹*dR lam p nullU) by ring,neg_smul]
  abel

theorem original_carrier_determinant_force (M : NullTargetMetric W) (B : WZTwoFormOn W)
    (hB : ContDiff ℝ 1 B) (T : ℝ) (hT : T≠0) (Z : SheetChart→W)
    (hZ : ContDiff ℝ 2 Z) (lam Λ : SheetChart→ℝ) (hl : ContDiff ℝ 1 lam)
    (hp : ∀ q,0<lam q) (p : SheetChart) (hΛ : 0<Λ p) (hg : carrierGaugeAt M Z lam Λ p)
    (crit : actualCarrierInteriorCritical M B T Z lam hl hp p) (Hsharp : W)
    (raised : ∀ w, M.metric (Z p) w Hsharp=
      extDeriv B (Z p) ![w,carrierTimeVelocity Z p, carrierEdgeVelocity Z lam p]) :
    let V := carrierTimeVelocity Z
    let E := carrierEdgeVelocity Z lam
    carrierAlongTime M Z V p-carrierAlongEdge M Z E lam p=carrierAlpha lam p • V p+Hsharp := by
  intro V E
  let C := carrierVariableDensitizedInverse T lam hl hp
  let A := carrierAlongTime M Z V p
  let B' := carrierAlongEdge M Z E lam p
  let α := carrierAlpha lam p
  have hVz : (fun q => lam q • E q)=(fun q => nullEmbedJet Z q nullV) := by
    funext q
    unfold E carrierEdgeVelocity
    rw [smul_smul,mul_inv_cancel₀ (hp q).ne',one_smul]
  have hMomentU : coordCompactMomU C Z=(fun q => (T*lam q) • V q) := by
    funext q
    simp only [coordCompactMomU,C,carrierVariableDensitizedInverse,V,carrierTimeVelocity,zero_smul,add_zero]
  have hMomentV : coordCompactMomV C Z=(fun q => (-T) • E q) := by
    funext q
    simp only [coordCompactMomV,C,carrierVariableDensitizedInverse,E,carrierEdgeVelocity,zero_smul,zero_add,
      smul_smul,div_eq_mul_inv]
  have hd : DifferentiableAt ℝ E p := (carrier_edge_smooth Z lam hZ hl hp).differentiable (by decide) p
  have hu : DifferentiableAt ℝ V p := (nullEmbedJet_contDiff Z hZ nullU).differentiable (by decide) p
  have hcoef : DifferentiableAt ℝ (fun q => T*lam q) p :=
    (hl.differentiable (by decide) p).const_mul T
  have hlD : dR (fun q => T*lam q) p nullU=T*dR lam p nullU := by
    unfold dR
    rw [fderiv_const_mul (hl.differentiable (by decide) p) T]
    rfl
  have hbulk : coordCompactCovDiv M C Z p=(T*lam p) • (A-B'-α • V p) := by
    unfold coordCompactCovDiv
    rw [hMomentU,hMomentV,carrierCov_variable_smul M Z V _ p nullU hu hcoef,
      carrierCov_const_smul M Z E (-T) p nullV hd,hlD]
    unfold A B' α carrierAlongTime carrierAlongEdge carrierAlpha
    simp only [smul_sub,smul_smul,div_eq_mul_inv]
    have he : T*lam p*(lam p)⁻¹=T := by rw [mul_assoc,mul_inv_cancel₀ (hp p).ne',mul_one]
    have hα : T*lam p*(-dR lam p nullU*(lam p)⁻¹)= -(T*dR lam p nullU) := calc
      _ = -(T*dR lam p nullU)*(lam p*(lam p)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hp p).ne',mul_one]
    rw [he,hα,neg_smul,neg_smul]
    abel
  apply sub_eq_zero.mp
  apply M.nondegenerate (Z p)
  intro w
  let η : SheetChart→W := fun _ => w
  have hη : DifferentiableAt ℝ η p := differentiableAt_const w
  have ht := (original_carrier_map_action_boundary_and_bulk M B hB T Z η hZ p hη lam Λ hl hp hΛ hg).unique
    (crit η hη)
  change carrierAreaBoundary M Z η T lam hl hp p + T*coordBTangentBoundary B Z η p +
      (-M.metric (Z p) w (coordCompactCovDiv M C Z p)+
       T*coordCompactTorsionForce B Z p w) =
      carrierAreaBoundary M Z η T lam hl hp p+T*coordBTangentBoundary B Z η p at ht
  have htor : coordCompactTorsionForce B Z p w = lam p*M.metric (Z p) w Hsharp := by
    unfold coordCompactTorsionForce
    rw [←congrFun hVz p]
    have he : (![w,nullEmbedJet Z p nullU,lam p • E p] : Fin 3→W) =
        Function.update ![w,V p,E p] (2:Fin 3) (lam p • E p) := by
      funext j
      fin_cases j <;> rfl
    rw [he,ContinuousAlternatingMap.map_update_smul]
    simp only [smul_eq_mul]
    have hself : Function.update ![w,V p,E p] (2:Fin 3) (E p)= ![w,V p,E p] := by
      funext i
      fin_cases i <;> rfl
    rw [hself]
    exact congrArg (fun x : ℝ => lam p*x) (raised w).symm
  rw [hbulk,htor,map_smul,smul_eq_mul] at ht
  have hEq : M.metric (Z p) w (A-B'-α • V p)=M.metric (Z p) w Hsharp := by
    apply mul_left_cancel₀ (mul_ne_zero hT (hp p).ne')
    linarith only [ht]
  rw [map_sub] at hEq
  change M.metric (Z p) w (A-B'-(α • V p+Hsharp))=0
  rw [map_sub,map_add]
  linarith only [hEq]

theorem original_opposite_carrier_ray_transport
    (M : NullTargetMetric W) (Z V E : SheetChart→W) (lam : SheetChart→ℝ)
    (p : SheetChart) (Hsharp : W) (hV : DifferentiableAt ℝ V p)
    (hE : DifferentiableAt ℝ E p)
    (force : carrierAlongTime M Z V p-carrierAlongEdge M Z E lam p=carrierAlpha lam p • V p+Hsharp)
    (commute : carrierAlongTime M Z E p-carrierAlongEdge M Z V lam p=carrierAlpha lam p • E p) :
    let plus := fun q => V q+E q
    let minus := fun q => V q-E q
    carrierAlongTime M Z plus p-carrierAlongEdge M Z plus lam p =
      carrierAlpha lam p • plus p+Hsharp ∧
    carrierAlongTime M Z minus p+carrierAlongEdge M Z minus lam p =
      carrierAlpha lam p • minus p+Hsharp := by
  intro plus minus
  have hA (a : SheetChart) :
      nullEmbedCov M Z plus p a=nullEmbedCov M Z V p a+nullEmbedCov M Z E p a := by
    unfold plus nullEmbedCov nullEmbedJet
    rw [fderiv_fun_add hV hE]
    change fderiv ℝ V p a+fderiv ℝ E p a+M.conn (Z p) (fderiv ℝ Z p a) (V p+E p)=_
    rw [map_add]
    abel
  have hB (a : SheetChart) :
      nullEmbedCov M Z minus p a=nullEmbedCov M Z V p a-nullEmbedCov M Z E p a := by
    unfold minus nullEmbedCov nullEmbedJet
    rw [fderiv_fun_sub hV hE]
    change fderiv ℝ V p a-fderiv ℝ E p a+M.conn (Z p) (fderiv ℝ Z p a) (V p-E p)=_
    rw [map_sub]
    abel
  unfold carrierAlongTime carrierAlongEdge at *
  rw [hA,hA,hB,hB,smul_add,smul_sub]
  change (_=carrierAlpha lam p • (V p+E p)+Hsharp) ∧
    (_=carrierAlpha lam p • (V p-E p)+Hsharp)
  rw [smul_add,smul_sub]
  constructor
  · calc
      _ = (nullEmbedCov M Z V p nullU-(lam p)⁻¹ • nullEmbedCov M Z E p nullV)+
          (nullEmbedCov M Z E p nullU-(lam p)⁻¹ • nullEmbedCov M Z V p nullV) := by abel
      _ = _ := by rw [force,commute]; abel
  · calc
      _ = (nullEmbedCov M Z V p nullU-(lam p)⁻¹ • nullEmbedCov M Z E p nullV)-
          (nullEmbedCov M Z E p nullU-(lam p)⁻¹ • nullEmbedCov M Z V p nullV) := by abel
      _ = _ := by rw [force,commute]; abel

#print axioms original_carrier_map_action_boundary_and_bulk
#print axioms original_carrier_advected_mixed_covariant
#print axioms original_carrier_determinant_force
#print axioms original_opposite_carrier_ray_transport
end SAQG.Gravity.AreaCarrier
