import Dynamics.ShearAffineTraceStatic
import Dynamics.ShearAffineResponseCalibration

/-! §15.5 literal four-guide-preparation trace difference, now joined
to the same static constant of both candidate moving responses over
the true general complex affine load rectangle. -/
namespace SAQG.Full.Dynamics
open Matrix ContinuousLinearMap MeasureTheory Filter Set
open scoped ComplexOrder Topology Matrix.Norms.L2Operator BigOperators Interval
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def affineStaticTraceGuide (H₀ A B : @AffinePairMat ι) (x : ℝ) (q : ℝ×ℝ) : ℝ :=
  let H := affineLoadedMass H₀ A B x q
  (Matrix.trace (H*cfc Real.log H)).re

omit [Fintype ι] [Nonempty ι] in
private theorem source_affine_matrix_update_u (H₀ A B : @AffinePairMat ι)
    (x u v w : ℝ) :
    affineLoadedMass H₀ A B x (u,v)+(w-u)•A=affineLoadedMass H₀ A B x (w,v) := by
  unfold affineLoadedMass
  rw [sub_smul]
  abel

omit [Fintype ι] [Nonempty ι] in
private theorem source_affine_matrix_update_v (H₀ A B : @AffinePairMat ι)
    (x u v w : ℝ) :
    affineLoadedMass H₀ A B x (u,v)+(w-v)•B=affineLoadedMass H₀ A B x (u,w) := by
  unfold affineLoadedMass
  rw [sub_smul]
  abel

omit [Nonempty ι] in
private theorem affine_static_joint_integrable (H₀ A B : @AffinePairMat ι)
    (x a b : ℝ) (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef) :
    Integrable (fun q : (ℝ×ℝ)×ℝ=>affinePairWork (affineLoadedMass H₀ A B x q.1) A B q.2 0 1)
      ((exposureMeasure a b).prod parameterMeasure) := by
  let K := (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) ×ˢ Icc (0:ℝ) 1
  let f := fun q : (ℝ×ℝ)×ℝ=>affinePairWork (affineLoadedMass H₀ A B x q.1) A B q.2 0 1
  have C : Continuous (fun q : (ℝ×ℝ)×ℝ=>(affineLoadedMass H₀ A B x q.1,q.2,(0:ℝ))) := by
    unfold affineLoadedMass
    fun_prop
  have E : ContinuousOn f K := by
    intro q Q
    have D : (affineLoadedMass H₀ A B x q.1).PosDef :=
      affine_loaded_mass_posDef _ _ _ _ _ H PA PB Q.1.1.1 Q.1.2.1
    let v := fun y : (ℝ×ℝ)×ℝ=>(affineLoadedMass H₀ A B x y.1,y.2,(0:ℝ))
    let w := fun y : (@AffinePairMat ι)×ℝ×ℝ=>affinePairWork y.1 A B y.2.1 y.2.2 1
    have F : ContinuousAt v q := C.continuousAt
    have T : ContinuousAt w (v q) := continuousAt_affine_pair_work A B 1 (v q) D Q.2 le_rfl
    have V : ContinuousAt (fun y=>w (v y)) q := ContinuousAt.comp' (f:=v) T F
    exact V.continuousWithinAt
  have V : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  unfold exposureMeasure parameterMeasure
  rw [Measure.prod_restrict,Measure.prod_restrict]
  exact (E.integrableOn_compact V).mono_set
    (Set.prod_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) Ioc_subset_Icc_self)

/-- Integrating the true complex affine trace Hessian over the load
rectangle gives the original four separately prepared guide traces. -/
theorem affine_static_response_is_guide_rectangle
    (H₀ A B : @AffinePairMat ι) (x a b c : ℝ) (A0 : 0≤a) (B0 : 0≤b)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef) (τ : ℝ×ℝ→ℝ) :
    affineMovingTransfer H₀ A B x a b c τ 0 =
      c*(affineStaticTraceGuide H₀ A B x (a,b)+affineStaticTraceGuide H₀ A B x (0,0)-
        affineStaticTraceGuide H₀ A B x (a,0)-affineStaticTraceGuide H₀ A B x (0,b)) := by
  let HH := affineLoadedMass H₀ A B x
  let G := fun u v=>(shearTraceLog (HH (u,v))).re
  let J := fun u v=>(Matrix.trace (A*(shearIntegrableMatrixLog (HH (u,v))+1))).re
  let K := fun u v=>∫ ξ,affinePairWork (HH (u,v)) A B ξ 0 1 ∂parameterMeasure
  have D (u v : ℝ) (U : 0≤u) (V : 0≤v) : (HH (u,v)).PosDef :=
    affine_loaded_mass_posDef H₀ A B x (u,v) H PA PB U V
  have F (u v : ℝ) (U : 0≤u) (V : 0≤v) : HasDerivAt (fun t=>G t v) (J u v) u := by
    have T := affine_positive_trace_hlogh_first (HH (u,v)) A (D u v U V)
    have E := T.comp_of_eq u ((hasDerivAt_id u).sub_const u) (by simp)
    simpa only [G,Function.comp_def,id_eq,sub_self,one_mul,mul_one,HH,source_affine_matrix_update_u] using E
  have V (u v : ℝ) (U : 0≤u) (V0 : 0≤v) : HasDerivAt (J u) (K u v) v := by
    have T := affine_positive_trace_log_hessian_is_static_response (HH (u,v)) A B (D u v U V0)
    have E := T.comp_of_eq v ((hasDerivAt_id v).sub_const v) (by simp)
    simpa only [J,K,Function.comp_def,id_eq,sub_self,one_mul,mul_one,HH,source_affine_matrix_update_v] using E
  have U (u v : ℝ) (U0 : 0≤u) (V : 0≤v) : ContinuousAt (fun t=>J t v) u := by
    have T := affine_positive_trace_log_hessian_is_static_response (HH (u,v)) A A (D u v U0 V)
    have E := T.comp_of_eq u ((hasDerivAt_id u).sub_const u) (by simp)
    simpa only [J,Function.comp_def,id_eq,sub_self,one_mul,mul_one,HH,source_affine_matrix_update_u] using E.continuousAt
  have GI (u v : ℝ) (U : 0≤u) (V : 0≤v) :
      G u v=affineStaticTraceGuide H₀ A B x (u,v) := by
    unfold G affineStaticTraceGuide shearTraceLog
    rw [actual_positive_hermitian_matrix_log _ (D u v U V)]
  let _ := parameter_probability
  have IV : Integrable (fun q : ℝ×ℝ=>K q.1 q.2) (exposureMeasure a b) :=
    (affine_static_joint_integrable H₀ A B x a b H PA PB).integral_prod_left
  let Λ := (exposureMeasure a b)
  let _ : IsFiniteMeasure Λ := by unfold Λ exposureMeasure; infer_instance
  let ν := parameterMeasure.prod parameterMeasure
  let f := fun q : AffineExposureArg=>affinePairWork (HH q.1) A B q.2.1 0 1
  have IP : Integrable f (Λ.prod ν) := by
    have F : Integrable (fun q : (ℝ×ℝ)×ℝ=>affinePairWork (HH q.1) A B q.2 0 1)
        (Λ.prod parameterMeasure) := affine_static_joint_integrable H₀ A B x a b H PA PB
    have FF := F.comp_fst (ν:=parameterMeasure)
    let E : (((ℝ×ℝ)×ℝ)×ℝ) ≃ᵐ ((ℝ×ℝ)×(ℝ×ℝ)) := MeasurableEquiv.prodAssoc
    have MP : MeasurePreserving E ((Λ.prod parameterMeasure).prod parameterMeasure) (Λ.prod ν) :=
      measurePreserving_prodAssoc Λ parameterMeasure parameterMeasure
    exact (MP.integrable_comp_emb E.measurableEmbedding).1 FF
  have T : affineMovingTransfer H₀ A B x a b c τ 0=c*(∫ q,K q.1 q.2 ∂Λ) := by
    unfold affineMovingTransfer affineExposureLaw
    simp only [mul_zero]
    congr 1
    change (∫ q,f q ∂Λ.prod ν)=_
    rw [integral_prod _ IP]
    apply integral_congr_ae
    exact .of_forall fun q=>by
      let F := fun ξ=>affinePairWork (HH q) A B ξ 0 1
      change (∫ p,F p.1 ∂ν)=∫ ξ,F ξ ∂parameterMeasure
      have E : (fun p : ℝ×ℝ=>F p.1)=fun p=>F p.1*(1:ℝ) := by funext p; rw [mul_one]
      unfold ν
      rw [E]
      have R := integral_prod_mul (μ:=parameterMeasure) (ν:=parameterMeasure) F (fun _ : ℝ=>(1:ℝ))
      rw [R]
      simp
  rw [T]
  have ER : (∫ q,K q.1 q.2 ∂Λ)=G a b+G 0 0-G a 0-G 0 b := by
    unfold Λ exposureMeasure at *
    rw [integral_prod _ IV]
    have E : (fun u : ℝ=>∫ v in Ioc (0:ℝ) b,K u v)=ᵐ[volume.restrict (Ioc (0:ℝ) a)]
        fun u=>J u b-J u 0 := by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) a)),
        IV.prod_right_ae] with u UU IU
      rw [←intervalIntegral.integral_of_le B0]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v VV=>by
          rw [uIcc_of_le B0] at VV
          exact V u v UU.1.le VV.1)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le B0).2 IU)
    rw [integral_congr_ae E,←intervalIntegral.integral_of_le A0]
    have CC : ContinuousOn (fun u=>J u b-J u 0) (Icc (0:ℝ) a) := by
      intro u UU
      exact ((U u b UU.1 B0).sub (U u 0 UU.1 le_rfl)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u UU=>by
        rw [uIcc_of_le A0] at UU
        exact (F u b UU.1 B0).sub (F u 0 UU.1 le_rfl))
      (CC.intervalIntegrable_of_Icc A0)]
    change G a b-G a 0-(G 0 b-G 0 0)=G a b+G 0 0-G a 0-G 0 b
    ring
  rw [ER,GI a b A0 B0,GI 0 0 le_rfl le_rfl,GI a 0 A0 le_rfl,GI 0 b le_rfl B0]

#print axioms affine_static_response_is_guide_rectangle
end
end SAQG.Full.Dynamics
