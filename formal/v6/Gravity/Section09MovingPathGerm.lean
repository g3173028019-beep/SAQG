import Gravity.Section09MovingTargetCutoff

/-! Germ compatibility for the donor's actual compensated path and
unretreated mark, including the directional derivatives used in each.
This makes zero extension an exact physical-path operation. -/
noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark

def actualResponsePathMetric (p : ChartParameters) (X W : H→MovingInput)
    (d : Fin 4→H) (ξ : H→Fin 4→ℝ) : ℝ×H→MaterialSmallMatrix :=
  actualJointMaterialMetric p.κ (movingLaboratory p ∘ move X W d ξ)
    (movingU p ∘ move X W d ξ) (movingInv p ∘ move X W d ξ) d

def actualResponsePathMark (p : ChartParameters) (X W : H→MovingInput)
    (d : Fin 4→H) (t : ℝ) (q : H) : ℝ :=
  movingActualMark p (actualMovingMarkJet (fun y=>X y+t • W y) (d 3) q)

theorem original_moving_compensated_path_congr_germ (X W Z : H→MovingInput)
    (d : Fin 4→H) (ξ ζ : H→Fin 4→ℝ) {q : H}
    (hW : W=ᶠ[𝓝 q] Z) (hξ : ξ=ᶠ[𝓝 q] ζ) (ζc : ContinuousAt ζ q) :
    move X W d ξ=ᶠ[𝓝 ((0:ℝ),q)] move X Z d ζ := by
  let a := fun s : ℝ×H=>materialAxialRetreat d ξ s.1 s.2
  let b := fun s : ℝ×H=>materialAxialRetreat d ζ s.1 s.2
  have s : Tendsto (Prod.snd : ℝ×H→H) (𝓝 ((0:ℝ),q)) (𝓝 q) :=
    continuous_snd.continuousAt.tendsto
  have E : a=ᶠ[𝓝 ((0:ℝ),q)] b := by
    filter_upwards [hξ.comp_tendsto s] with x hx
    change ξ x.2=ζ x.2 at hx
    simp [a,b,materialAxialRetreat,materialAxialVelocity,hx]
  have v : ContinuousAt (materialAxialVelocity d ζ) q := by
    unfold materialAxialVelocity
    have V (i : Fin 4) : ContinuousAt (fun x=>ζ x i • d i) q :=
      ((continuous_apply i).continuousAt.comp ζc).smul continuousAt_const
    have B (s : Finset (Fin 4)) : ContinuousAt (fun x=>∑ i∈s,ζ x i • d i) q := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuousAt_const (y:=(0:H)) (x:=q))
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        change ContinuousAt ((fun x=>ζ x i • d i) + (fun x=>∑ i∈s,ζ x i • d i)) q
        exact (V i).add ih
    exact B Finset.univ
  have b0 : b (0,q)=q := by simp [b,materialAxialRetreat]
  have cS : ContinuousAt (Prod.snd : ℝ×H→H) ((0:ℝ),q) := continuousAt_snd
  have cF : ContinuousAt (Prod.fst : ℝ×H→ℝ) ((0:ℝ),q) := continuousAt_fst
  have v' : ContinuousAt (materialAxialVelocity d ζ ∘ (Prod.snd : ℝ×H→H)) ((0:ℝ),q) :=
    v.comp cS
  have bc : ContinuousAt b (0,q) := cS.sub (cF.smul v')
  have T : Tendsto b (𝓝 ((0:ℝ),q)) (𝓝 q) := by simpa only [b0] using bc.tendsto
  filter_upwards [E,hW.comp_tendsto T] with x Eₓ Wₓ
  change X (a x)+x.1 • W (a x)=X (b x)+x.1 • Z (b x)
  rw [Eₓ,show W (b x)=Z (b x) from Wₓ]

private theorem targetVelocity_congr_germ {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (p : ChartParameters) {X Y : K→MovingInput} {q : K}
    (E : X=ᶠ[𝓝 q] Y) (v : K) :
    targetVelocity (movingLaboratory p ∘ X) (movingU p ∘ X) (movingInv p ∘ X) v q =
    targetVelocity (movingLaboratory p ∘ Y) (movingU p ∘ Y) (movingInv p ∘ Y) v q := by
  apply Prod.ext
  · funext i
    change fderiv ℝ (fun x=>movingLaboratory p (X x) i) q v=
      fderiv ℝ (fun x=>movingLaboratory p (Y x) i) q v
    exact congrArg (fun A : K→L[ℝ]ℝ=>A v)
      (E.fun_comp (fun w=>movingLaboratory p w i)).fderiv_eq
  · have hU : fderiv ℝ (movingU p ∘ X) q=fderiv ℝ (movingU p ∘ Y) q :=
      (E.fun_comp (movingU p)).fderiv_eq
    change movingInv p (X q)*fderiv ℝ (movingU p ∘ X) q v=
      movingInv p (Y q)*fderiv ℝ (movingU p ∘ Y) q v
    rw [E.eq_of_nhds,hU]

theorem original_moving_path_metric_congr_germ (p : ChartParameters) (X W Z : H→MovingInput)
    (d : Fin 4→H) (ξ ζ : H→Fin 4→ℝ) {q : H}
    (hW : W=ᶠ[𝓝 q] Z) (hξ : ξ=ᶠ[𝓝 q] ζ) (ζc : ContinuousAt ζ q) :
    actualResponsePathMetric p X W d ξ=ᶠ[𝓝 ((0:ℝ),q)]
      actualResponsePathMetric p X Z d ζ := by
  have E := original_moving_compensated_path_congr_germ X W Z d ξ ζ hW hξ ζc
  filter_upwards [E.eventuallyEq_nhds] with y Hy
  ext i j
  simp only [actualResponsePathMetric,actualJointMaterialMetric,Matrix.of_apply,inducedGram]
  rw [targetVelocity_congr_germ p Hy,targetVelocity_congr_germ p Hy]

theorem original_moving_path_mark_congr_germ (p : ChartParameters) (X W Z : H→MovingInput)
    (d : Fin 4→H) {q : H} (hW : W=ᶠ[𝓝 q] Z) :
    (fun t=>actualResponsePathMark p X W d t q)=(fun t=>actualResponsePathMark p X Z d t q) := by
  funext t
  have E : (fun y=>X y+t • W y)=ᶠ[𝓝 q] (fun y=>X y+t • Z y) := by
    filter_upwards [hW] with x hx using congrArg (fun w=>X x+t • w) hx
  unfold actualResponsePathMark actualMovingMarkJet
  exact congrArg (movingActualMark p) (Prod.ext E.eq_of_nhds
    (congrArg (fun A : H→L[ℝ]MovingInput=>A (d 3)) E.fderiv_eq))

private theorem snd_const_fderiv {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (f : H→K) (t : ℝ) (q : H) :
    fderiv ℝ (fun x : ℝ×H=>f x.2) (t,q)=fderiv ℝ (fun x : ℝ×H=>f x.2) (0,q) := by
  let g : ℝ×H→K := fun x=>f x.2
  have V : (fun x : ℝ×H=>g (x+(t,0)))=g := by funext x; simp [g]
  have h := fderiv_comp_add_right (𝕜:=ℝ) (f:=g) (x:=((0:ℝ),q)) (t,0)
  rw [V,show ((0:ℝ),q)+(t,0)=(t,q) by simp] at h
  exact h.symm

theorem original_moving_path_metric_zero_constant (p : ChartParameters) (X : H→MovingInput)
    (d : Fin 4→H) (q : H) (i j : Fin 4) :
    (fun t : ℝ=>actualResponsePathMetric p X 0 d 0 (t,q) i j)=
      fun _=>actualResponsePathMetric p X 0 d 0 (0,q) i j := by
  have E : move X (0:H→MovingInput) d 0 = X ∘ Prod.snd := by
    funext z
    simp [move,materialAxialRetreat,materialAxialVelocity]
  funext t
  simp only [actualResponsePathMetric,actualJointMaterialMetric,Matrix.of_apply,E,inducedGram]
  have vel (v : H) :
      targetVelocity (movingLaboratory p ∘ (X ∘ Prod.snd)) (movingU p ∘ (X ∘ Prod.snd))
        (movingInv p ∘ (X ∘ Prod.snd)) ((0:ℝ),v) (t,q)=
      targetVelocity (movingLaboratory p ∘ (X ∘ Prod.snd)) (movingU p ∘ (X ∘ Prod.snd))
        (movingInv p ∘ (X ∘ Prod.snd)) ((0:ℝ),v) ((0:ℝ),q) := by
    apply Prod.ext
    · funext i
      change fderiv ℝ (fun x : ℝ×H=>movingLaboratory p (X x.2) i) (t,q) (0,v)=
        fderiv ℝ (fun x : ℝ×H=>movingLaboratory p (X x.2) i) (0,q) (0,v)
      rw [snd_const_fderiv (fun x=>movingLaboratory p (X x) i) t q]
    · change movingInv p (X q)*fderiv ℝ (fun x : ℝ×H=>movingU p (X x.2)) (t,q) (0,v)=
        movingInv p (X q)*fderiv ℝ (fun x : ℝ×H=>movingU p (X x.2)) (0,q) (0,v)
      exact congrArg (fun A : (ℝ×H)→L[ℝ]M3=>movingInv p (X q)*A ((0:ℝ),v))
        (snd_const_fderiv (K:=M3) (fun x=>movingU p (X x)) t q)
  exact congrArg₂ (targetPair p.κ) (vel (d i)) (vel (d j))

#print axioms original_moving_compensated_path_congr_germ
#print axioms original_moving_path_metric_congr_germ
#print axioms original_moving_path_mark_congr_germ
#print axioms original_moving_path_metric_zero_constant
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
