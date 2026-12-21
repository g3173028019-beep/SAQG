import Causal.Section12TransportDomain
import Causal.ActualSpectralCutGenerator
/-! Actual clock, with height away from zero, and the product-rule connection
from the moving phase (not conjugation of merely the spatial kinetic term). -/
namespace SAQG.Causal.Section12
open Complex Filter FacetTransport
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 530000
private theorem local_ds {n : ℕ} {f : Field} (H : ContDiff ℝ (n+1 : ℕ) f) (u : FieldPoint) :
    ContDiff ℝ n (dir u f) := by
  apply (H.fderiv_right (m:=n) (by simp)).clm_apply contDiff_const

private theorem local_hz {rate : ℝ→ℝ} (i : Fin 4) (x : FieldPoint) (H : DifferentiableAt ℝ rate x.1) :
    dir (zVec i) (fun x : FieldPoint=>(rate x.1:ℂ)) x=0 := by
  let p:=ContinuousLinearMap.fst ℝ ℝ (TipDirections×ℝ)
  have η:=ofRealCLM.hasFDerivAt.comp x (H.hasFDerivAt.comp x p.hasFDerivAt)
  have K:=congrArg (fun m : FieldPoint→L[ℝ]ℂ=>m (zVec i)) η.fderiv
  change fderiv ℝ (fun x : FieldPoint=>ofRealCLM (rate (p x))) x (zVec i)=_
  apply K.trans;simp [p,zVec]

theorem local_height_commutes (h : ℝ) {rate : ℝ→ℝ} {f : Field}
    (F : ContDiff ℝ 3 f) (i : Fin 4) (x : FieldPoint) (H : DifferentiableAt ℝ rate x.1) :
    dir (zVec i) (bareHeight h rate f) x=bareHeight h rate (dir (zVec i) f) x := by
  let Z:=zVec i
  have F₂ : ContDiff ℝ 2 f := F.of_le (by norm_num)
  have fQ : ContDiff ℝ 2 (dir qVec f) := local_ds (n:=2) F _
  have E₀ := dirs_commute F₂ Z hVec
  have E₁ := dirs_commute fQ Z qVec
  have E₂ := dirs_commute F₂ Z qVec
  rw [E₂] at E₁
  let k : ℂ:=-I*h;let l : ℂ:= -(h:ℂ)^2/2
  have Dp:=((local_ds (n:=1) F₂ hVec).differentiable (by norm_num) x).hasFDerivAt
  have Dq:=((local_ds (n:=1) fQ qVec).differentiable (by norm_num) x).hasFDerivAt
  have Da : DifferentiableAt ℝ (fun p : FieldPoint=>(rate p.1:ℂ)) x := ofRealCLM.differentiableAt.comp x (H.comp x differentiable_fst.differentiableAt)
  have E:=((Dp.const_mul k).add (((Da.hasFDerivAt.const_mul l).mul Dq))).fderiv
  have K:=congrArg (fun m : FieldPoint→L[ℝ]ℂ=>m Z) E
  change fderiv ℝ (fun x : FieldPoint=>k*dir hVec f x+(l*(rate x.1:ℂ))*dir qVec (dir qVec f) x) x Z=_
  apply K.trans
  change k*dir Z (dir hVec f) x+(l*(rate x.1:ℂ)*dir Z (dir qVec (dir qVec f)) x+
    dir qVec (dir qVec f) x*(l*(fderiv ℝ (fun p : FieldPoint=>(rate p.1:ℂ)) x Z)))=_
  have hz:=local_hz i x H
  change fderiv ℝ (fun x : FieldPoint=>(rate x.1:ℂ)) x Z=0 at hz
  simp only [hz,mul_zero,add_zero,zero_mul]
  change k*dir Z (dir hVec f) x+_ = _
  rw [E₀]
  change k*dir hVec (dir Z f) x+ l*(rate x.1:ℂ)*dir Z (dir qVec (dir qVec f)) x=_
  rw [E₁];rfl


theorem native_dressed_pde_commutator (h c : ℝ) (hc : 0<c) (G : FieldPoint→ℝ)
    {f : Field} (F : ContDiff ℝ 3 f) (i : Fin 4) (x : FieldPoint) (X : 0<x.1) :
    let rate:=heightRate (actualRefinementClockCoeff c hc) heightMetricA (sourceReferenceEquatorRat:ℝ) (sourceReferencePolesRat:ℝ)
    dressedFieldOp h G (dir (zVec i)) (dressedFieldOp h G (bareHeight h rate) (phaseField h G f)) x=
    dressedFieldOp h G (bareHeight h rate) (dressedFieldOp h G (dir (zVec i)) (phaseField h G f)) x := by
  dsimp only
  rw [full_height_dress,full_height_dress,full_height_dress,full_height_dress]
  have E : 0<(sourceReferenceEquatorRat:ℝ) := (sourceReferenceStep c hc).equator_pos
  have a:=height_metric_a_pos
  unfold phaseField
  rw [local_height_commutes h F i x]
  unfold heightRate;fun_prop (disch:=positivity)

theorem moving_phase_height_deriv {h p g : ℝ} (hh : h≠0) {G : ℝ→ℝ} {f : ℝ→ℂ} {u : ℂ}
    (P : HasDerivAt G g p) (W : HasDerivAt f u p) :
    let χ:=fun t=>cexp (I*(G t:ℂ)/h)
    (-I)*h*deriv (fun t=>χ t*f t) p-(g:ℂ)*(χ p*f p)=χ p*(-I*h*u) := by
  let χ:=fun t=>cexp (I*(G t:ℂ)/h)
  have q:=ofRealCLM.hasFDerivAt.comp_hasDerivAt p P
  have e:=((((q.const_mul I).div_const (h:ℂ)).cexp).mul W).deriv
  change -I*h*deriv (fun t=>χ t*f t) p-(g:ℂ)*(χ p*f p)=χ p*(-I*h*u)
  change deriv (fun t=>χ t*f t) p= _ at e
  rw [e]
  change -I*h*((χ p*(I*(g:ℂ)/h))*f p+χ p*u)-(g:ℂ)*(χ p*f p)=χ p*(-I*h*u)
  field_simp [Complex.ofReal_ne_zero.mpr hh]
  ring_nf
  simp [I_sq]

#print axioms native_dressed_pde_commutator
#print axioms moving_phase_height_deriv
end
end SAQG.Causal.Section12
