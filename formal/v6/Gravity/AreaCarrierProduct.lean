import Foundation.CompactCoordinateEuler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Actual ordinary/compact product geometry of §26 (7294–7352,
7466–7470). The product metric identity defines the branch. Its
connection splitting and absence of horizontal torsion force are derived. -/
open scoped SAQG.Foundation.WessZumino
open SAQG.Foundation.WessZumino
noncomputable section
namespace SAQG.Gravity.AreaCarrier
set_option maxHeartbeats 1600000
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def IsCarrierProductMetric (G : NullTargetMetric (X×Y))
    (g : NullTargetMetric X) (h : NullTargetMetric Y) : Prop :=
  ∀ x u v, G.metric x u v=g.metric x.1 u.1 v.1+h.metric x.2 u.2 v.2

private theorem carrier_const_metric_slots {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : NullTargetMetric W) (p u v : W) :
    HasFDerivAt (fun q => g.metric q u v)
      (((ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (W→L[ℝ] ℝ) u)).comp
        (fderiv ℝ g.metric p)) p := by
  let L := (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (W→L[ℝ] ℝ) u)
  change HasFDerivAt (L ∘ g.metric) (L.comp (fderiv ℝ g.metric p)) p
  exact L.hasFDerivAt.comp p ((g.smooth.differentiable (by decide) p).hasFDerivAt)

/-- The Levi-Civita connection on the manuscript's product branch really
splits. This is proved from smooth metric compatibility and torsion freedom,
not inserted as an extra horizontal-force assumption. -/
theorem actual_carrier_product_connection (G : NullTargetMetric (X×Y))
    (g : NullTargetMetric X) (h : NullTargetMetric Y)
    (hg : IsCarrierProductMetric G g h) (p a u : X×Y) :
    G.conn p a u=(g.conn p.1 a.1 u.1,h.conn p.2 a.2 u.2) := by
  let K := fun a u : X×Y => (g.conn p.1 a.1 u.1,h.conn p.2 a.2 u.2)
  let δ := fun a u v => G.metric p (G.conn p a u-K a u) v
  have hs (a u v : X×Y) : δ a u v=δ u a v := by
    dsimp [δ,K]
    rw [G.torsionFree p a u,g.torsionFree p.1 a.1 u.1,h.torsionFree p.2 a.2 u.2]
  have ha (a u v : X×Y) : δ a u v= -δ a v u := by
    have hG := carrier_const_metric_slots G p u v
    have hL := (carrier_const_metric_slots g p.1 u.1 v.1).comp p hasFDerivAt_fst
    have hR := (carrier_const_metric_slots h p.2 u.2 v.2).comp p hasFDerivAt_snd
    have heq : (fun q => G.metric q u v) =
        (fun q : X×Y => g.metric q.1 u.1 v.1+h.metric q.2 u.2 v.2) := by
      funext q
      exact hg q u v
    have hk := congrArg (fun f : (X×Y)→L[ℝ] ℝ => f a)
      ((hG.fderiv.symm.trans (congrArg (fun f => fderiv ℝ f p) heq)).trans (hL.add hR).fderiv)
    change fderiv ℝ G.metric p a u v =
      fderiv ℝ g.metric p.1 a.1 u.1 v.1+fderiv ℝ h.metric p.2 a.2 u.2 v.2 at hk
    rw [G.compatible,g.compatible,h.compatible] at hk
    have h₁ := hg p (K a u) v
    have h₂ := hg p u (K a v)
    dsimp only [δ]
    rw [map_sub,map_sub]
    change G.metric p (G.conn p a u) v-G.metric p (K a u) v =
      -(G.metric p (G.conn p a v) u-G.metric p (K a v) u)
    rw [G.symmetric p (G.conn p a v) u,G.symmetric p (K a v) u]
    dsimp only [K] at h₁ h₂
    linarith only [hk,h₁,h₂]
  apply sub_eq_zero.mp
  apply G.nondegenerate p
  intro v
  rw [G.symmetric]
  change δ a u v=0
  have hz : δ a u v= -δ a u v := calc
    δ a u v = δ u a v := hs a u v
    _ = -δ u v a := ha u a v
    _ = -δ v u a := by rw [hs u v a]
    _ = δ v a u := by rw [ha v u a,neg_neg]
    _ = δ a v u := hs v a u
    _ = -δ a u v := ha a v u
  linarith only [hz]

def compactCarrierPullback (B : WZTwoFormOn Y) : WZTwoFormOn (X×Y) :=
  fun p => (B p.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ X Y)

theorem actual_carrier_compact_pullback_smooth (B : WZTwoFormOn Y) (hB : ContDiff ℝ 1 B) :
    ContDiff ℝ 1 (compactCarrierPullback (X:=X) B) := by
  let L : (Y [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ((X×Y) [⋀^Fin 2]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.snd ℝ X Y)
  change ContDiff ℝ 1 (L ∘ B ∘ Prod.snd)
  exact L.contDiff.comp (hB.comp contDiff_snd)

theorem actual_carrier_exterior_derivative_is_internal (B : WZTwoFormOn Y)
    (hB : ContDiff ℝ 1 B) (p : X×Y) :
    extDeriv (compactCarrierPullback (X:=X) B) p =
      (extDeriv B p.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ X Y) := by
  unfold compactCarrierPullback
  simpa only [fderiv_snd] using
    (extDeriv_pullback (f:=Prod.snd) (x:=p)
      (hB.differentiable (by decide) p.2)
      (contDiff_snd.contDiffAt : ContDiffAt ℝ 2 (@Prod.snd X Y) p) (by simp))

theorem actual_carrier_raised_torsion_horizontal_zero (G : NullTargetMetric (X×Y))
    (g : NullTargetMetric X) (h : NullTargetMetric Y)
    (hg : IsCarrierProductMetric G g h) (B : WZTwoFormOn Y)
    (hB : ContDiff ℝ 1 B) (p V E Hsharp : X×Y)
    (raised : ∀ w, G.metric p w Hsharp=extDeriv (compactCarrierPullback (X:=X) B) p ![w,V,E]) :
    Hsharp.1=0 := by
  apply g.nondegenerate p.1
  intro w
  have hh := raised (w,0)
  rw [hg,actual_carrier_exterior_derivative_is_internal B hB] at hh
  have hv : (fun j : Fin 3 => (![ (w,0),V,E] j).2)= ![(0:Y),V.2,E.2] := by
    funext j
    fin_cases j <;> rfl
  change g.metric p.1 w Hsharp.1+h.metric p.2 0 Hsharp.2=
    extDeriv B p.2 (fun j => (![ (w,0),V,E] j).2) at hh
  rw [hv,(extDeriv B p.2).map_coord_zero (0:Fin 3) rfl] at hh
  simpa using hh

theorem actual_carrier_torsion_orthogonal_to_both_fronts (G : NullTargetMetric (X×Y))
    (B : WZTwoFormOn (X×Y)) (p V E Hsharp : X×Y)
    (raised : ∀ w,G.metric p w Hsharp=extDeriv B p ![w,V,E]) :
    G.metric p (V+E) Hsharp=0 ∧ G.metric p (V-E) Hsharp=0 := by
  have hV := raised V
  have hE := raised E
  rw [(extDeriv B p).map_eq_zero_of_eq ![V,V,E]
    (i:=(0:Fin 3)) (j:=(1:Fin 3)) rfl (by decide)] at hV
  rw [(extDeriv B p).map_eq_zero_of_eq ![E,V,E]
    (i:=(0:Fin 3)) (j:=(2:Fin 3)) rfl (by decide)] at hE
  constructor
  · rw [map_add]
    change G.metric p V Hsharp+G.metric p E Hsharp=0
    rw [hV,hE,add_zero]
  · rw [map_sub]
    change G.metric p V Hsharp-G.metric p E Hsharp=0
    rw [hV,hE,sub_zero]

/-- Projection of the actual coordinate derivative is not a formal choice
of a separate connection. Together with the exterior derivative lemma
this is the exact absence of internal torque in the ordinary equation. -/
theorem actual_carrier_covariant_horizontal_projection (G : NullTargetMetric (X×Y))
    (g : NullTargetMetric X) (h : NullTargetMetric Y) (hg : IsCarrierProductMetric G g h)
    (Z U : NullEmbedChart→X×Y) (p a : NullEmbedChart)
    (hZ : DifferentiableAt ℝ Z p) (hU : DifferentiableAt ℝ U p) :
    (nullEmbedCov G Z U p a).1 = nullEmbedCov g (fun q => (Z q).1) (fun q => (U q).1) p a := by
  unfold nullEmbedCov
  rw [actual_carrier_product_connection G g h hg]
  have hj (F : NullEmbedChart→X×Y) (hd : DifferentiableAt ℝ F p) :
      nullEmbedJet (fun q => (F q).1) p a=(nullEmbedJet F p a).1 := by
    unfold nullEmbedJet
    change fderiv ℝ (Prod.fst ∘ F) p a=(fderiv ℝ F p a).1
    rw [((hasFDerivAt_fst (p:=F p)).comp p hd.hasFDerivAt).fderiv]
    rfl
  rw [hj Z hZ,hj U hU]
  rfl

#print axioms actual_carrier_product_connection
#print axioms actual_carrier_compact_pullback_smooth
#print axioms actual_carrier_exterior_derivative_is_internal
#print axioms actual_carrier_raised_torsion_horizontal_zero
#print axioms actual_carrier_torsion_orthogonal_to_both_fronts
#print axioms actual_carrier_covariant_horizontal_projection
end SAQG.Gravity.AreaCarrier
