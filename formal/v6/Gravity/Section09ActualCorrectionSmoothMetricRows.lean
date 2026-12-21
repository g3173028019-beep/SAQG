import Gravity.MaterialActualTameSmoothCoefficients
import Gravity.MaterialActualGeometricLift

/-! The compatibility and tangent/normal variation identities needed
by the moving smooth immersion. These use ordinary differentiability
of the target tangent fields, not the analytic-collar shortcut. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem correction_line_hasDeriv (q d : H) : HasDerivAt (fun t : ℝ=>q+t • d) d 0 := by
  simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const d).const_add q)

theorem original_smooth_correction_covariant_pair_partial
    (κ : ℝ) {U Ui : H→M3} {V W : H→Tangent} {q : H} (d : H)
    (hv : DifferentiableMaterialTest V q) (hw : DifferentiableMaterialTest W q) :
    scalarPartial (fun x=>targetPair κ (V x) (W x)) d q =
      targetPair κ (covariant U Ui V d q) (W q)+targetPair κ (V q) (covariant U Ui W d q) := by
  let line := fun t : ℝ=>q+t • d
  have L : HasDerivAt line d 0 := correction_line_hasDeriv q d
  have J : line 0=q := by simp [line]
  have lab (Y : H→Tangent) (hy : DifferentiableMaterialTest Y q) (i : Fin 5) :
      HasDerivAt (fun t=>(Y (line t)).1 i) ((covariant U Ui Y d q).1 i) 0 :=
    (hy.1 i).hasFDerivAt.comp_hasDerivAt_of_eq 0 L J.symm
  have comp (Y : H→Tangent) (hy : DifferentiableMaterialTest Y q) :
      HasDerivAt (fun t=>(Y (line t)).2) ((covariant U Ui Y d q).2-
        (1/2:ℝ) • bracket (lieRate U Ui d q) (Y (line 0)).2) 0 := by
    have D := hy.2.hasFDerivAt.comp_hasDerivAt_of_eq 0 L J.symm
    rw [J]
    change HasDerivAt _ (fderiv ℝ (fun x=>(Y x).2) q d +
      (1/2:ℝ) • bracket (lieRate U Ui d q) (Y q).2 -
        (1/2:ℝ) • bracket (lieRate U Ui d q) (Y q).2) 0
    rwa [add_sub_cancel_right]
  have Dy := ordinary_laboratory_pair_derivative κ (lab V hv) (lab W hw) (comp V hv) (comp W hw)
  have Hv : DifferentiableAt ℝ V q := (differentiableAt_pi.mpr hv.1).prodMk hv.2
  have Hw : DifferentiableAt ℝ W q := (differentiableAt_pi.mpr hw.1).prodMk hw.2
  let traceL : M3→L[ℝ]ℝ := (-κ) •
    (Complex.reCLM.comp (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap)
  have C := traceL.differentiableAt.comp q (Hv.snd.mul Hw.snd)
  have D : DifferentiableAt ℝ (fun x=>targetPair κ (V x) (W x)) q := by
    exact ((((((hv.1 0).mul (hw.1 0)).neg.add ((hv.1 1).mul (hw.1 1))).add
      ((hv.1 2).mul (hw.1 2))).add ((hv.1 3).mul (hw.1 3))).add ((hv.1 4).mul (hw.1 4))).add C
  exact ((D.hasFDerivAt.comp_hasDerivAt_of_eq 0 L J.symm).unique Dy).trans
    (by rw [J])

theorem original_smooth_correction_first_kind_from_same_second_form
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H} (d : Fin 4→H)
    (hF : MaterialSmoothFieldAt F U Ui q)
    (sB : ∀ i j,secondForm F U Ui (d i) (d j) q=secondForm F U Ui (d j) (d i) q)
    (k i j : Fin 4) :
    targetPair κ (targetVelocity F U Ui (d k) q) (secondForm F U Ui (d i) (d j) q) =
      materialFirstKind κ F U Ui (d k) (d i) (d j) q := by
  have P (a b c : Fin 4) :
      scalarPartial (inducedGram κ F U Ui (d a) (d b)) (d c) q =
        targetPair κ (secondForm F U Ui (d c) (d a) q) (targetVelocity F U Ui (d b) q) +
        targetPair κ (targetVelocity F U Ui (d a) q) (secondForm F U Ui (d c) (d b) q) :=
    original_smooth_correction_covariant_pair_partial κ (d c)
      (material_smooth_target_velocity hF (d a)).differentiableMaterialTest
      (material_smooth_target_velocity hF (d b)).differentiableMaterialTest
  unfold materialFirstKind
  rw [P k j i,P k i j,P i j k,sB i k,sB j k,sB j i]
  rw [targetPair_symm κ (secondForm F U Ui (d k) (d j) q) (targetVelocity F U Ui (d i) q)]
  ring

theorem original_smooth_correction_metric_pair_formula
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H} (d : Fin 4→H)
    (hF : MaterialSmoothFieldAt F U Ui q)
    (sB : ∀ i j,secondForm F U Ui (d i) (d j) q=secondForm F U Ui (d j) (d i) q)
    {Y : H→Tangent} (hY : DifferentiableMaterialTest Y q) (i j : Fin 4) :
    materialMetricVariation κ F U Ui Y (d i) (d j) q =
      scalarPartial (fun x=>targetPair κ (Y x) (targetVelocity F U Ui (d j) x)) (d i) q+
      scalarPartial (fun x=>targetPair κ (Y x) (targetVelocity F U Ui (d i) x)) (d j) q-
      2*targetPair κ (Y q) (secondForm F U Ui (d i) (d j) q) := by
  have P (a b : Fin 4) :=
    original_smooth_correction_covariant_pair_partial κ (U:=U) (Ui:=Ui) (d a) hY
      (material_smooth_target_velocity hF (d b)).differentiableMaterialTest
  rw [P i j,P j i]
  change targetPair κ (covariant U Ui Y (d i) q) (targetVelocity F U Ui (d j) q) +
      targetPair κ (targetVelocity F U Ui (d i) q) (covariant U Ui Y (d j) q)=_
  have E (a b : Fin 4) : covariant U Ui (targetVelocity F U Ui (d b)) (d a) q =
      secondForm F U Ui (d a) (d b) q := rfl
  rw [E i j,E j i,sB j i,targetPair_symm κ (covariant U Ui Y (d j) q) (targetVelocity F U Ui (d i) q)]
  ring

theorem original_smooth_correction_tangent_normal_rows
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H} (d : Fin 4→H)
    (hF : MaterialSmoothFieldAt F U Ui q)
    (sB : ∀ i j,secondForm F U Ui (d i) (d j) q=secondForm F U Ui (d j) (d i) q)
    (ξ : H→Fin 4→ℝ) {Y N : H→Tangent} (hY : DifferentiableMaterialTest Y q)
    (split : ∀ᶠ x in 𝓝 q,Y x=(∑ k,ξ x k • targetVelocity F U Ui (d k) x)+N x)
    (normal : ∀ᶠ x in 𝓝 q,∀ k,targetPair κ (N x) (targetVelocity F U Ui (d k) x)=0)
    (i j : Fin 4) :
    materialMetricVariation κ F U Ui Y (d i) (d j) q =
      materialTangentMetricVariation κ F U Ui d ξ i j q-
        2*targetPair κ (N q) (secondForm F U Ui (d i) (d j) q) := by
  have lower (a : Fin 4) :
      (fun x=>targetPair κ (Y x) (targetVelocity F U Ui (d a) x)) =ᶠ[𝓝 q]
      loweredMaterialDisplacement κ F U Ui d ξ a := by
    filter_upwards [split,normal] with x s n
    let L := targetLowering κ (targetVelocity F U Ui (d a) x)
    change L (Y x)=_
    rw [s,map_add,map_sum]
    have zn : L (N x)=0 := n a
    rw [zn,add_zero]
    simp only [map_smul,smul_eq_mul,loweredMaterialDisplacement,inducedGram]
    rfl
  have hk (a b : Fin 4) :
      scalarPartial (fun x=>targetPair κ (Y x) (targetVelocity F U Ui (d a) x)) (d b) q=
        scalarPartial (loweredMaterialDisplacement κ F U Ui d ξ a) (d b) q := by
    unfold scalarPartial
    rw [(lower a).fderiv_eq]
  have B : targetPair κ (Y q) (secondForm F U Ui (d i) (d j) q)=
        (∑ k,ξ q k*materialFirstKind κ F U Ui (d k) (d i) (d j) q)+
        targetPair κ (N q) (secondForm F U Ui (d i) (d j) q) := by
    let L := targetLowering κ (secondForm F U Ui (d i) (d j) q)
    change L (Y q)=_
    rw [split.self_of_nhds,map_add,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul]
    change ξ q k*targetPair κ (targetVelocity F U Ui (d k) q)
      (secondForm F U Ui (d i) (d j) q)=_
    rw [original_smooth_correction_first_kind_from_same_second_form κ d hF sB]
  rw [original_smooth_correction_metric_pair_formula κ d hF sB hY, hk,hk,B,
    materialTangentMetricVariation]
  ring

#print axioms original_smooth_correction_covariant_pair_partial
#print axioms original_smooth_correction_first_kind_from_same_second_form
#print axioms original_smooth_correction_metric_pair_formula
#print axioms original_smooth_correction_tangent_normal_rows
end SAQG.Sections.Gravity.MaterialGramConnection
