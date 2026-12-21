import Gravity.MaterialActualSmoothGramCurve

/-! Spatial restriction of one joint laboratory/compact family. The
time velocity on the very same family supplies the actual metric
response on the t=0 slice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem original_material_spatial_slice_fderiv {f : ℝ×H→E} (t : ℝ) (q u : H)
    (hf : DifferentiableAt ℝ f (t,q)) :
    fderiv ℝ (fun x=>f (t,x)) q u=fderiv ℝ f (t,q) (0,u) := by
  let J : H→L[ℝ] ℝ×H := (0 : H→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ H)
  have emb : HasFDerivAt (fun x:H=>(t,x)) J q :=
    (hasFDerivAt_const (c:=t) q).prodMk (hasFDerivAt_id q)
  exact congrArg (fun L : H→L[ℝ]E=>L u) (hf.hasFDerivAt.comp q emb).fderiv

theorem original_material_time_slice_fderiv {f : ℝ×H→E} (t : ℝ) (q : H)
    (hf : DifferentiableAt ℝ f (t,q)) :
    HasDerivAt (fun s=>f (s,q)) (fderiv ℝ f (t,q) (1,0)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t q))

def actualJointMaterialMetric (κ : ℝ) (F : ℝ×H→Laboratory) (U C : ℝ×H→M3)
    (d : Fin 4→H) (y : ℝ×H) : MaterialSmallMatrix :=
  Matrix.of fun i j=>inducedGram κ F U C (0,d i) (0,d j) y

def actualJointMaterialVelocity (F : ℝ×H→Laboratory) (U C : ℝ×H→M3) (q : H) : Tangent :=
  targetVelocity F U C (1,0) (0,q)

private theorem joint_slice_velocity {F : ℝ×H→Laboratory} {U C : ℝ×H→M3}
    {t : ℝ} {q : H} (h : MaterialSmoothFieldAt F U C (t,q)) (u : H) :
    targetVelocity F U C (0,u) (t,q)=
      targetVelocity (fun x=>F (t,x)) (fun x=>U (t,x)) (fun x=>C (t,x)) u q := by
  apply Prod.ext
  · funext i
    exact (original_material_spatial_slice_fderiv t q u ((h.lab i).differentiableAt (by simp))).symm
  · exact congrArg (fun v : M3=>C (t,q)*v)
      (original_material_spatial_slice_fderiv (E:=M3) t q u (h.compact.differentiableAt (by simp))).symm

private theorem joint_slice_covariant {F : ℝ×H→Laboratory} {U C : ℝ×H→M3}
    {q : H} (h : MaterialSmoothFieldAt F U C (0,q)) (u : H) :
    covariant U C (targetVelocity F U C (1,0)) (0,u) (0,q) =
      covariant (fun x=>U (0,x)) (fun x=>C (0,x)) (actualJointMaterialVelocity F U C) u q := by
  have W := material_smooth_target_velocity h (1,0)
  have J := congrArg Prod.snd (joint_slice_velocity h u)
  apply Prod.ext
  · funext i
    exact (original_material_spatial_slice_fderiv 0 q u ((W.1 i).differentiableAt (by simp))).symm
  · change compactCovRate (lieRate U C (0,u) (0,q))
      ((targetVelocity F U C (1,0) (0,q)).2)
      (fderiv ℝ (fun p=>(targetVelocity F U C (1,0) p).2) (0,q) (0,u))=_
    change _=compactCovRate (lieRate (fun x=>U (0,x)) (fun x=>C (0,x)) u q)
      ((targetVelocity F U C (1,0) (0,q)).2)
      (fderiv ℝ (fun x=>(targetVelocity F U C (1,0) (0,x)).2) q u)
    have K := original_material_spatial_slice_fderiv (E:=M3) 0 q u
      (W.2.differentiableAt (by simp))
    exact congrArg₂ (fun a b : M3=>compactCovRate a (targetVelocity F U C (1,0) (0,q)).2 b) J K.symm

theorem original_actual_joint_material_metric_value
    (κ : ℝ) (F : ℝ×H→Laboratory) (U C : ℝ×H→M3) (d : Fin 4→H)
    (t : ℝ) (q : H) (h : MaterialSmoothFieldAt F U C (t,q)) (i j : Fin 4) :
    actualJointMaterialMetric κ F U C d (t,q) i j =
      inducedGram κ (fun x=>F (t,x)) (fun x=>U (t,x)) (fun x=>C (t,x)) (d i) (d j) q := by
  unfold actualJointMaterialMetric inducedGram
  rw [Matrix.of_apply,joint_slice_velocity h (d i),joint_slice_velocity h (d j)]

theorem original_actual_joint_material_metric_smooth
    (κ : ℝ) (F : ℝ×H→Laboratory) (U C : ℝ×H→M3) (d : Fin 4→H)
    (t : ℝ) (q : H) (h : MaterialSmoothFieldAt F U C (t,q)) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun a=>actualJointMaterialMetric κ F U C d a i j) (t,q) :=
  material_smooth_target_pair κ (material_smooth_target_velocity h (0,d i))
    (material_smooth_target_velocity h (0,d j))

theorem original_actual_joint_material_metric_derivative
    (κ : ℝ) (F : ℝ×H→Laboratory) (U C : ℝ×H→M3) (d : Fin 4→H)
    (q : H) (h : MaterialSmoothFieldAt F U C (0,q))
    (hInv : ∀ᶠ x in 𝓝 (0,q),C x*U x=1) (i j : Fin 4) :
    HasDerivAt (fun t=>actualJointMaterialMetric κ F U C d (t,q) i j)
      (materialMetricVariation κ (fun x=>F (0,x)) (fun x=>U (0,x)) (fun x=>C (0,x))
        (actualJointMaterialVelocity F U C) (d i) (d j) q) 0 := by
  have A := original_smooth_material_gram_direction_derivative κ h hInv (0,d i) (0,d j) (1,0)
  have P (t : ℝ) : straight (0,q) (1,0) t=(t,q) := by simp [straight]
  simp_rw [P] at A
  have C0 :
      materialMetricVariation κ F U C (targetVelocity F U C (1,0)) (0,d i) (0,d j) (0,q)=
      materialMetricVariation κ (fun x=>F (0,x)) (fun x=>U (0,x)) (fun x=>C (0,x))
        (actualJointMaterialVelocity F U C) (d i) (d j) q := by
    unfold materialMetricVariation
    rw [joint_slice_covariant h (d i),joint_slice_covariant h (d j),
      joint_slice_velocity h (d i),joint_slice_velocity h (d j)]
  rw [←C0]
  exact A

#print axioms original_actual_joint_material_metric_value
#print axioms original_actual_joint_material_metric_smooth
#print axioms original_actual_joint_material_metric_derivative
end SAQG.Sections.Gravity.MaterialGramConnection
