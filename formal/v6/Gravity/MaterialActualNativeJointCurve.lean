import Gravity.MaterialActualJointGramSlice
import Gravity.MaterialActualTameNativeAxial
import Gravity.MaterialActualTameExteriorCutoff

/-! One literal native displacement curve drives both the genuine
Cartesian × compact metric and the source's first-jet mark. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark

def nativeMaterialVariationMap (W : MovingInput→MovingInput) (x : ℝ×MovingInput) : MovingInput :=
  x.2+x.1 • W x.2

def nativeMaterialVariationMetric (p : ChartParameters) (d : Fin 4→MovingInput)
    (W : MovingInput→MovingInput) : ℝ×MovingInput→MaterialSmallMatrix :=
  actualJointMaterialMetric p.κ (movingLaboratory p ∘ nativeMaterialVariationMap W)
    (movingU p ∘ nativeMaterialVariationMap W) (movingInv p ∘ nativeMaterialVariationMap W) d

def nativeMaterialVariationMark (p : ChartParameters) (dy : MovingInput)
    (W : MovingInput→MovingInput) (x : ℝ×MovingInput) : ℝ :=
  movingActualMark p (nativeMaterialVariationMap W x,
    fderiv ℝ (fun q=>nativeMaterialVariationMap W (x.1,q)) x.2 dy)

def nativeMaterialMarkResponse (p : ChartParameters) (dy : MovingInput)
    (W : MovingInput→MovingInput) (q : MovingInput) : ℝ :=
  covectorS (movingActualMark p) (q,dy) (W q)+
    covectorP (movingActualMark p) (q,dy) (fderiv ℝ W q dy)

def nativeMaterialAmbientDirection (p : ChartParameters) (W : MovingInput→MovingInput)
    (q : MovingInput) : Tangent :=
  targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (W q) q

private theorem native_variation_smooth {W : MovingInput→MovingInput} {q : MovingInput}
    (h : ContDiffAt ℝ ∞ W q) : ContDiffAt ℝ ∞ (nativeMaterialVariationMap W) (0,q) :=
  contDiffAt_snd.add (contDiffAt_fst.smul (h.comp (0,q) contDiffAt_snd))

private theorem native_variation_fields (p : ChartParameters) {W : MovingInput→MovingInput}
    {q : MovingInput} (h : ContDiffAt ℝ ∞ W q)
    (hP : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) q) :
    MaterialSmoothFieldAt (movingLaboratory p ∘ nativeMaterialVariationMap W)
      (movingU p ∘ nativeMaterialVariationMap W) (movingInv p ∘ nativeMaterialVariationMap W) (0,q) := by
  have Y : nativeMaterialVariationMap W ((0:ℝ),q)=q := by simp [nativeMaterialVariationMap]
  have V := native_variation_smooth h
  have B : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p)
      (nativeMaterialVariationMap W (0,q)) := Y.symm ▸ hP
  exact ⟨fun k=>(B.lab k).comp (0,q) V,B.compact.comp (0,q) V,B.inverse.comp (0,q) V⟩

private theorem native_variation_time_velocity (p : ChartParameters) {W : MovingInput→MovingInput}
    {q : MovingInput} (h : ContDiffAt ℝ ∞ W q)
    (hP : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) q) :
    actualJointMaterialVelocity (movingLaboratory p ∘ nativeMaterialVariationMap W)
      (movingU p ∘ nativeMaterialVariationMap W) (movingInv p ∘ nativeMaterialVariationMap W) q =
      nativeMaterialAmbientDirection p W q := by
  have H : HasDerivAt (fun t : ℝ=>nativeMaterialVariationMap W (t,q)) (W q) 0 := by
    simpa only [nativeMaterialVariationMap,one_smul,id_eq] using
      ((hasDerivAt_id (0:ℝ)).smul_const (W q)).const_add q
  have Y : nativeMaterialVariationMap W ((0:ℝ),q)=q := by simp [nativeMaterialVariationMap]
  have V := native_variation_fields p h hP
  apply Prod.ext
  · funext i
    have A := original_material_time_slice_fderiv 0 q ((V.lab i).differentiableAt (by simp))
    have B := ((hP.lab i).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 H Y.symm
    exact A.unique B
  · have A := original_material_time_slice_fderiv 0 q (V.compact.differentiableAt (by simp))
    have B := (hP.compact.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 H Y.symm
    have D := A.unique B
    unfold actualJointMaterialVelocity nativeMaterialAmbientDirection targetVelocity lieRate directionalRate
    simp only [Function.comp_apply,Y]
    exact congrArg (fun x : M3=>movingInv p q*x) D

theorem original_actual_native_variation_metric_smooth
    (p : ChartParameters) (d : Fin 4→MovingInput) {W : MovingInput→MovingInput} {q : MovingInput}
    (h : ContDiffAt ℝ ∞ W q)
    (hP : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) q) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun x=>nativeMaterialVariationMetric p d W x i j) (0,q) :=
  original_actual_joint_material_metric_smooth p.κ _ _ _ d 0 q (native_variation_fields p h hP) i j

theorem original_actual_native_variation_metric_at_zero
    (p : ChartParameters) (d : Fin 4→MovingInput) {W : MovingInput→MovingInput} {q : MovingInput}
    (h : ContDiffAt ℝ ∞ W q)
    (hP : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) q) (i j : Fin 4) :
    nativeMaterialVariationMetric p d W (0,q) i j =
      inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p) (d i) (d j) q := by
  have E := original_actual_joint_material_metric_value p.κ _ _ _ d 0 q (native_variation_fields p h hP) i j
  simpa only [nativeMaterialVariationMetric,nativeMaterialVariationMap,zero_smul,add_zero,Function.comp_apply] using E

theorem original_actual_native_variation_metric_derivative
    (p : ChartParameters) (d : Fin 4→MovingInput) {W : MovingInput→MovingInput} {q : MovingInput}
    (h : ∀ᶠ x in 𝓝 q,ContDiffAt ℝ ∞ W x ∧
      MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) x) (i j : Fin 4) :
    HasDerivAt (fun t=>nativeMaterialVariationMetric p d W (t,q) i j)
      (materialMetricVariation p.κ (movingLaboratory p) (movingU p) (movingInv p)
        (nativeMaterialAmbientDirection p W) (d i) (d j) q) 0 := by
  let B := nativeMaterialVariationMap W
  have V := native_variation_fields p h.self_of_nhds.1 h.self_of_nhds.2
  have Inv : ∀ᶠ x in 𝓝 ((0:ℝ),q), (movingInv p ∘ B) x*(movingU p ∘ B) x=1 :=
    Filter.Eventually.of_forall (fun x=>moving_actual_inverse p (B x))
  have E := original_actual_joint_material_metric_derivative p.κ _ _ _ d q V Inv i j
  have g : actualJointMaterialVelocity (movingLaboratory p ∘ B) (movingU p ∘ B) (movingInv p ∘ B)
      =ᶠ[𝓝 q] nativeMaterialAmbientDirection p W :=
    h.mono (fun x hx=>native_variation_time_velocity p hx.1 hx.2)
  have Z := original_actual_metric_differential_germ p.κ (movingLaboratory p) (movingU p) (movingInv p)
    g (d i) (d j)
  rw [←Z]
  simpa only [B,nativeMaterialVariationMetric,nativeMaterialVariationMap,zero_smul,add_zero,Function.comp_apply] using E

private theorem native_jet_mark_derivative
    (M : MovingInput×MovingInput→ℝ) (dy : MovingInput)
    {W : MovingInput→MovingInput} {q : MovingInput}
    (hW : DifferentiableAt ℝ W q) (hM : DifferentiableAt ℝ M (q,dy)) :
    HasDerivAt (fun t=>M (nativeMaterialVariationMap W (t,q),
      fderiv ℝ (fun x=>nativeMaterialVariationMap W (t,x)) q dy))
      (covectorS M (q,dy) (W q)+covectorP M (q,dy) (fderiv ℝ W q dy)) 0 := by
  have ψ (t : ℝ) : fderiv ℝ (fun x=>nativeMaterialVariationMap W (t,x)) q dy =
      dy+t • fderiv ℝ W q dy := by
    have A := (hasFDerivAt_id q).add (hW.hasFDerivAt.const_smul t)
    exact congrArg (fun B : MovingInput→L[ℝ]MovingInput=>B dy) A.fderiv
  have H (x u : MovingInput) : HasDerivAt (fun t : ℝ=>x+t • u) u 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add x
  have B := hM.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((H q (W q)).prodMk (H dy (fderiv ℝ W q dy))) (by simp)
  have E : fderiv ℝ M (q,dy) (W q,fderiv ℝ W q dy) =
      covectorS M (q,dy) (W q)+covectorP M (q,dy) (fderiv ℝ W q dy) := by
    rw [show (W q,fderiv ℝ W q dy)=(W q,0)+(0,fderiv ℝ W q dy) by simp,map_add]
    rfl
  rw [←E]
  exact B.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t=>by
    change M (q+t • W q,fderiv ℝ (fun x=>nativeMaterialVariationMap W (t,x)) q dy)=
      M (q+t • W q,dy+t • fderiv ℝ W q dy)
    rw [ψ t]))

theorem original_actual_native_variation_mark_derivative
    (p : ChartParameters) (dy : MovingInput) {W : MovingInput→MovingInput} {q : MovingInput}
    (hW : DifferentiableAt ℝ W q) (hM : DifferentiableAt ℝ (movingActualMark p) (q,dy)) :
    HasDerivAt (fun t=>nativeMaterialVariationMark p dy W (t,q))
      (nativeMaterialMarkResponse p dy W q) 0 :=
  native_jet_mark_derivative (movingActualMark p) dy hW hM

#print axioms original_actual_native_variation_metric_at_zero
#print axioms original_actual_native_variation_metric_smooth
#print axioms original_actual_native_variation_metric_derivative
#print axioms original_actual_native_variation_mark_derivative
end SAQG.Sections.Gravity.MaterialGramConnection
