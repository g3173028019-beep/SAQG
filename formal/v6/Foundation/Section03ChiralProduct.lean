import Foundation.BarotropicRestData

/-! The actual noncommutative product of two chiral SU(3) profiles
for the original ungauged WZW sign, separate from realizability of
commuting positive Cartan profiles and all closed-strip restrictions. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1850000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino
noncomputable section

def chiralPullRight (U : SmoothSU3 NullEmbedChart) : SmoothSU3 NullEmbedChart where
  field p := U.field (0,p.2)
  smooth := U.smooth.comp (contDiff_const.prodMk contDiff_snd)
  unitary_det p := U.unitary_det (0,p.2)

def chiralTrace (U : SmoothSU3 NullEmbedChart) (axis : Bool) : SmoothSU3 ℝ where
  field s := U.field (if axis then (s,0) else (0,s))
  smooth := by
    cases axis
    · change ContDiff ℝ 2 (U.field ∘ (fun x : ℝ=>((0:ℝ),x)))
      exact U.smooth.comp (contDiff_const.prodMk (contDiff_id : ContDiff ℝ 2 (id : ℝ→ℝ)))
    · change ContDiff ℝ 2 (U.field ∘ (fun x : ℝ=>(x,(0:ℝ))))
      exact U.smooth.comp ((contDiff_id : ContDiff ℝ 2 (id : ℝ→ℝ)).prodMk contDiff_const)
  unitary_det s := U.unitary_det _

private theorem chiralPullRight_current (U : SmoothSU3 NullEmbedChart) (p : NullEmbedChart) :
    current (chiralPullRight U) p nullV=current U (0,p.2) nullV := by
  have j : HasFDerivAt (fun x : NullEmbedChart=>((0:ℝ),x.2)) _ p :=
    (hasFDerivAt_const (0:ℝ) p).prodMk (hasFDerivAt_snd (𝕜:=ℝ) (p:=p))
  have H := (U.smooth.differentiable (by decide) (0,p.2)).hasFDerivAt.comp p j
  change invField U (0,p.2)*dM (fun x : NullEmbedChart=>U.field (0,x.2)) p nullV=_
  unfold dM
  have HH : HasFDerivAt (fun x : NullEmbedChart=>U.field (0,x.2)) _ p := H
  rw [HH.fderiv]
  rfl

private theorem chiral_zero_current_field_derivative (U : SmoothSU3 NullEmbedChart)
    (p a : NullEmbedChart) (h : current U p a=0) : dM U.field p a=0 := by
  have J : U.field p * current U p a=dM U.field p a := by
    unfold current
    rw [←mul_assoc,invField_right,one_mul]
  rw [←J,h,mul_zero]

private theorem chiral_matrix_const_along (f : NullEmbedChart→Mat3)
    (hs : Differentiable ℝ f)
    (h : ∀ p,dM f p nullU=0) (u v : ℝ) : f (u,v)=f (0,v) := by
  have H (s : ℝ) : HasDerivAt (fun t : ℝ=>f (t,v)) 0 s := by
    have hLine : HasDerivAt (fun t : ℝ=>(t,v)) nullU s := by
      simpa [nullU] using (hasDerivAt_id s).prodMk (hasDerivAt_const s v)
    have g := (hs (s,v)).hasFDerivAt.comp_hasDerivAt s hLine
    change HasDerivAt _ (dM f (s,v) nullU) s at g
    rwa [h] at g
  exact is_const_of_deriv_eq_zero (fun s=>(H s).differentiableAt) (fun s=>(H s).deriv) u 0

private theorem chiral_matrix_const_vertical (f : NullEmbedChart→Mat3)
    (hs : Differentiable ℝ f)
    (h : ∀ p,dM f p nullV=0) (u v : ℝ) : f (u,v)=f (u,0) := by
  have H (s : ℝ) : HasDerivAt (fun t : ℝ=>f (u,t)) 0 s := by
    have hLine : HasDerivAt (fun t : ℝ=>(u,t)) nullV s := by
      simpa [nullV] using (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
    have g := (hs (u,s)).hasFDerivAt.comp_hasDerivAt s hLine
    change HasDerivAt _ (dM f (u,s) nullV) s at g
    rwa [h] at g
  exact is_const_of_deriv_eq_zero (fun s=>(H s).differentiableAt) (fun s=>(H s).deriv) v 0

theorem original_ungauged_WZW_noncommuting_chiral_factorization
    (U : SmoothSU3 NullEmbedChart) (σ : ℝ) (hσ : σ≠0)
    (h : ∀ p,localCompactFieldCoefficient U ungaugedChart
      (nullKineticCoefficients σ) (-(σ/3)) p nullU nullV=0) :
    ∃ L R : SmoothSU3 ℝ, L.field 0=1 ∧
      (∀ v,R.field v=U.field (0,v)) ∧
      (∀ u v,U.field (u,v)=L.field u*R.field v) := by
  have H (p : NullEmbedChart) : dM (fun q=>current U q nullV) p nullU=0 := by
    have J := h p
    rw [ungauged_nullCompactFieldCoefficient_reverse,neg_eq_zero,smul_eq_zero] at J
    exact J.resolve_left (mul_ne_zero (by norm_num) hσ)
  let V := chiralPullRight U
  have Ec (p : NullEmbedChart) : current U p nullV=current V p nullV := by
    rw [show V=chiralPullRight U from rfl,chiralPullRight_current]
    exact chiral_matrix_const_along (fun q=>current U q nullV)
      ((current_contDiff_one U nullV).differentiable (by decide)) H p.1 p.2
  let G := smoothProduct U (inverseGauge V)
  have Gz (p : NullEmbedChart) : dM G.field p nullV=0 := by
    apply chiral_zero_current_field_derivative
    have I : gaugeRightCurrent (inverseGauge V) p nullV = -current V p nullV := by
      unfold gaugeRightCurrent
      change dM (invField V) p nullV * invField (inverseGauge V) p=_
      rw [inverse_variation,inverseGauge_invField,neg_mul,mul_assoc,invField_left,mul_one]
    rw [show G=smoothProduct U (inverseGauge V) from rfl,current_smoothProduct,Ec,I,add_neg_cancel]
    simp [vectorAd]
  have E (u v : ℝ) : G.field (u,v)=G.field (u,0) :=
    chiral_matrix_const_vertical G.field (G.smooth.differentiable (by decide)) Gz u v
  refine ⟨chiralTrace G true,chiralTrace U false,?_,fun v=>rfl,fun u v=>?_⟩
  · change U.field (0,0)*invField U (0,0)=1
    exact invField_right U (0,0)
  · change U.field (u,v)=G.field (u,0)*U.field (0,v)
    rw [←E u v]
    change U.field (u,v)=U.field (u,v)*invField U (0,v)*U.field (0,v)
    rw [mul_assoc,invField_left,mul_one]

#print axioms original_ungauged_WZW_noncommuting_chiral_factorization
end
end SAQG.Foundation.WessZumino
