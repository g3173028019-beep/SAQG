import Gravity.Section09MovingCurve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1200
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
open MaterialLinearExpression
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
namespace Site
variable {L : Site H} {q : H}

variable {O : Set H} {h : H → MaterialSmallMatrix} {m : H → ℝ}
attribute [local irreducible] Matrix.det actualMaterialMissingArray actualMaterialLocalMetricTest
  actualMaterialGeometricDisplacement actualMovingRegisteredW materialMetricVariation

private theorem smoothPathFields (p : ChartParameters) (B : ℝ × H → MovingInput)
    (q : H) (x : MovingInput) (eq : B (0,q)=x)
    (s : ContDiffAt ℝ ∞ B (0,q))
    (a : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) x) :
    MaterialSmoothFieldAt (movingLaboratory p ∘ B) (movingU p ∘ B) (movingInv p ∘ B) (0,q) := by
  subst x
  exact ⟨fun i=>((a.lab i).contDiffAt.of_le le_top).comp (0,q) s,
    (a.compact.contDiffAt.of_le le_top).comp (0,q) s,(a.inverse.contDiffAt.of_le le_top).comp (0,q) s⟩

private theorem velocity (p : ChartParameters) (B : ℝ × H → MovingInput)
    (q : H) (x u : MovingInput) (eq : B (0,q)=x)
    (s : ContDiffAt ℝ ∞ B (0,q))
    (a : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) x)
    (der : HasDerivAt (fun t => B (t,q)) u 0) :
    actualJointMaterialVelocity (movingLaboratory p ∘ B) (movingU p ∘ B) (movingInv p ∘ B) q =
      targetVelocity (movingLaboratory p) (movingU p) (movingInv p) u x := by
  have v := smoothPathFields p B q x eq s a
  apply Prod.ext
  · funext i
    have t := original_material_time_slice_fderiv 0 q ((v.lab i).differentiableAt (by simp))
    exact t.unique ((a.lab i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 der eq.symm)
  · have t := original_material_time_slice_fderiv 0 q (v.compact.differentiableAt (by simp))
    have j := t.unique (a.compact.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 der eq.symm)
    unfold actualJointMaterialVelocity targetVelocity lieRate directionalRate
    simp only [Function.comp_apply,eq]
    exact congrArg (fun z : M3 => movingInv p x * z) j

def pathMetric (L : Site H) (h : H→MaterialSmallMatrix) (m : H→ℝ) :=
  actualJointMaterialMetric L.p.κ (movingLaboratory L.p ∘ L.path h m)
    (movingU L.p ∘ L.path h m) (movingInv L.p ∘ L.path h m) L.d

theorem Valid.smPath (a : L.Valid O) (hh : ∀ x∈O, MaterialSmoothRows h x)
    (hm : ContDiffAt ℝ ∞ m q) (hq : q∈O) :
    ContDiffAt ℝ ∞ (L.path h m) (0,q) :=
  move_smooth L.X _ _ _ (a.2 q hq).1.sx (a.smCorrection hh hm hq) (a.smShift hh hm hq)

theorem Valid.metric (a : L.Valid O) (hh : ∀ x∈O, MaterialSmoothRows h x)
    (hm : ∀ x∈O,ContDiffAt ℝ ∞ m x) (hq : q∈O) (sym : ∀ i j,h q i j=h q j i)
    (i j : Fin 4) :
    HasDerivAt (fun t => L.pathMetric h m (t,q) i j) (h q i j) 0 := by
  let B := L.path h m
  have eq (x : H) : B (0,x) = L.X x := move_zero _ _ _ _ _
  have s := smoothPathFields L.p B q (L.X q) (eq q) (a.smPath hh (hm q hq) hq) (a.2 q hq).1.chart
  have inv : ∀ᶠ x in 𝓝 ((0:ℝ),q), (movingInv L.p ∘ B) x * (movingU L.p ∘ B) x=1 :=
    Eventually.of_forall fun x=>moving_actual_inverse L.p (B x)
  have der := original_actual_joint_material_metric_derivative L.p.κ _ _ _ L.d q s inv i j
  have germ : actualJointMaterialVelocity (movingLaboratory L.p ∘ B)
      (movingU L.p ∘ B) (movingInv L.p ∘ B) =ᶠ[𝓝 q] L.V h := by
    filter_upwards [a.1.mem_nhds hq] with x hx
    obtain ⟨dom,r⟩ := a.2 x hx
    exact (velocity L.p B x (L.X x) (L.offset h x) (eq x)
      (a.smPath hh (hm x hx) hx) dom.chart (a.path_deriv hh (hm x hx) hx)).trans (dom.decoder_read r h)
  have f := original_actual_metric_differential_germ L.p.κ L.F L.U L.I germ (L.d i) (L.d j)
  have r := f.trans (a.ten hh hq sym i j)
  rw [←r]
  simp only [Function.comp_apply,eq] at der
  exact der

theorem Valid.pulled_metric (a : L.Valid O)
    (ψ Φ : H→H) (e : Fin 4 → H →L[ℝ] ℝ)
    (hd : ∀ i j,e i (L.d j)=if i=j then 1 else 0)
    (hψ : DifferentiableAt ℝ ψ q) (hΦ : DifferentiableAt ℝ Φ (ψ q))
    (plane : RespectsMaterialCoordinatePlane ψ L.d e q)
    (inverse : Φ ∘ ψ =ᶠ[𝓝 q] id)
    (k : H → MaterialSmallMatrix)
    (hh : ∀ x∈O,MaterialSmoothRows (actualMaterialTensorPullback Φ L.d e k) x)
    (hm : ∀ x∈O,ContDiffAt ℝ ∞ m x) (hq : ψ q∈O)
    (sym : ∀ i j,actualMaterialTensorPullback Φ L.d e k (ψ q) i j =
      actualMaterialTensorPullback Φ L.d e k (ψ q) j i)
    (i j : Fin 4) :
    let u := actualMaterialTensorPullback Φ L.d e k
    HasDerivAt (fun t => actualMaterialTensorPullback ψ L.d e
      (fun x => L.pathMetric u m (t,x)) q i j) (k q i j) 0 := by
  intro u
  have v := original_actual_material_inverse_pullbacks ψ Φ L.d e k q hd hψ hΦ plane inverse
  have R : HasDerivAt (fun t => actualMaterialTensorPullback ψ L.d e
      (fun x => L.pathMetric u m (t,x)) q i j) (actualMaterialTensorPullback ψ L.d e u q i j) 0 := by
    simp only [actualMaterialTensorPullback,Matrix.of_apply]
    exact HasDerivAt.fun_sum (u:=Finset.univ) fun l _ =>
      HasDerivAt.fun_sum (u:=Finset.univ) fun r _ =>
        (a.metric hh hm hq sym l r).const_mul _
  exact (congrArg (fun A : MaterialSmallMatrix => HasDerivAt (fun t => actualMaterialTensorPullback ψ
    L.d e (fun x => L.pathMetric u m (t,x)) q i j) (A i j) 0) v).mp R

#print axioms Valid.metric
#print axioms Valid.pulled_metric

end Site
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9
end
