import Dynamics.DressedMotionBerryOrigin
import Mathlib.Analysis.Asymptotics.Ring

/-! Exact sudden rejection of the actual old and new transmitted
columns: a joint, direction-uniform O(‖δr‖³) on the three-dimensional
signed input space, not merely an estimate on each fixed ray.
The complement is geometrical; a rejection energy is an independent
physical input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
open Matrix SAQG.Quantum Filter Asymptotics
open scoped Matrix Matrix.Norms.L2Operator Topology ContDiff
namespace SAQG.Full.Dynamics

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "R" => MountedSignedCoordinate
local notation "M" => ι×Copy
local notation "B" => Matrix M Copy ℝ

def actualJointSuddenRejectionMap (S : SpectralPort ι) (r : R) : B :=
  let V := actualSignedMountedPort S r
  ((1:Matrix M M ℝ)-V*Vᵀ)*actualSignedMountedPort S 0

theorem actual_joint_sudden_rejection_analytic (S : SpectralPort ι) (p : R) :
    AnalyticAt ℝ (actualJointSuddenRejectionMap S) p := by
  let V := actualSignedMountedPort S
  let T := mountedTransposeCLM M Copy
  have hV : AnalyticAt ℝ V p := actual_signed_mounted_port_analytic S p
  have hT : AnalyticAt ℝ (fun r => (V r)ᵀ) p := (T.analyticAt (V p)).comp hV
  have hP := mounted_rect_analytic_mul hV hT
  exact mounted_rect_analytic_mul (analyticAt_const.sub hP) analyticAt_const

theorem actual_joint_sudden_rejection_zero (S : SpectralPort ι) :
    actualJointSuddenRejectionMap S 0=0 := by
  let V := actualSignedMountedPort S 0
  have hV : Vᵀ*V=1 := by
    simpa only [V,actualSignedMountedPort_zero] using actual_octet_dressed_port_normalized S 0 0 0
  change ((1:Matrix M M ℝ)-V*Vᵀ)*V=0
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hV,Matrix.mul_one,sub_self]

theorem actual_joint_sudden_rejection_fderiv (S : SpectralPort ι) (X : R) :
    let V := actualSignedMountedPort S
    let W := fderiv ℝ V 0 X
    let Q := (1:Matrix M M ℝ)-V 0*(V 0)ᵀ
    fderiv ℝ (actualJointSuddenRejectionMap S) 0 X=-(Q*W) := by
  intro V W Q
  let T := mountedTransposeCLM M Copy
  let P (q : R) := V q*(V q)ᵀ
  have hV : AnalyticAt ℝ V 0 := actual_signed_mounted_port_analytic S 0
  have hT : AnalyticAt ℝ (fun q => (V q)ᵀ) 0 := (T.analyticAt (V 0)).comp hV
  have hP : AnalyticAt ℝ P 0 := mounted_rect_analytic_mul hV hT
  have hN (q : R) : (V q)ᵀ*V q=1 :=
    actual_octet_dressed_port_normalized S (q 0) (q 1) (q 2)
  have hD := mounted_rect_fderiv_apply (X := X)
    hV.differentiableAt.hasFDerivAt hT.differentiableAt.hasFDerivAt
  have ht : fderiv ℝ (fun q => (V q)ᵀ) 0 X=Wᵀ := by
    have hh := T.hasFDerivAt.comp (0:R) hV.differentiableAt.hasFDerivAt
    exact DFunLike.congr_fun hh.fderiv X
  have hp' : fderiv ℝ P 0 X=W*(V 0)ᵀ+V 0*Wᵀ := by
    rw [ht] at hD
    exact hD
  have hQ : HasFDerivAt (fun q => (1:Matrix M M ℝ)-P q)
      (0-fderiv ℝ P 0) 0 :=
    (hasFDerivAt_const (1:Matrix M M ℝ) (0:R)).sub hP.differentiableAt.hasFDerivAt
  have hR := mounted_rect_fderiv_apply (X := X) hQ (hasFDerivAt_const (V 0) (0:R))
  have hSub : ((0 : R →L[ℝ] Matrix M M ℝ)-fderiv ℝ P 0) X =
      -(fderiv ℝ P 0 X) := by
    change (0:Matrix M M ℝ)-fderiv ℝ P 0 X=_
    exact zero_sub _
  have hZero : (0 : R →L[ℝ] B) X=(0:B) := rfl
  simp only [hSub,hZero,Matrix.mul_zero,add_zero] at hR
  change fderiv ℝ (actualJointSuddenRejectionMap S) 0 X=
    (-(fderiv ℝ P 0 X))*V 0 at hR
  rw [hp',Matrix.neg_mul,Matrix.add_mul] at hR
  have hOrth : Wᵀ*V 0=-( (V 0)ᵀ*W) :=
    eq_neg_of_add_eq_zero_left (mounted_differentiated_normalization V 0 X hV.differentiableAt hN)
  rw [hR]
  congr 1
  rw [Matrix.mul_assoc W (V 0)ᵀ (V 0),hN 0,Matrix.mul_one,
    Matrix.mul_assoc (V 0) Wᵀ (V 0),hOrth,Matrix.mul_neg]
  change _=((1:Matrix M M ℝ)-V 0*(V 0)ᵀ)*W
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  abel

private def jointRejectEntry (η : Copy→ℝ) (i : M) : B →L[ℝ] ℝ :=
  ({toFun := fun U => (U *ᵥ η) i
    map_add' := fun U V => congrFun (Matrix.add_mulVec U V η) i
    map_smul' := fun a U => congrFun (Matrix.smul_mulVec a U η) i} :
      B →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem jointRejectEntry_apply (η : Copy→ℝ) (i : M) (U : B) :
    jointRejectEntry η i U=(U *ᵥ η) i := rfl

private theorem analytic_joint_probability {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L : E →L[ℝ] ℝ} (hf : AnalyticAt ℝ f 0)
    (h₀ : f 0=0) (h₁ : HasFDerivAt f L 0) :
    (fun x => f x^2-(L x)^2) =O[𝓝 0] (fun x : E => ‖x‖^3) := by
  obtain ⟨p,hp⟩ := hf
  have hL : continuousMultilinearCurryFin1 ℝ E ℝ (p 1)=L := hp.hasFDerivAt.unique h₁
  have hl (x : E) : p 1 (fun _ => x)=L x :=
    DFunLike.congr_fun hL x
  have hP1 (x : E) : p.partialSum 1 x=0 := by
    rw [FormalMultilinearSeries.partialSum,Finset.sum_range_one,hp.coeff_zero,h₀]
  have hP2 (x : E) : p.partialSum 2 x=L x := by
    rw [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,Finset.sum_range_one,hp.coeff_zero,h₀,
      zero_add,hl]
  have hq : f =O[𝓝 0] (fun x : E=> ‖x‖) := by
    simpa only [zero_add,hP1,sub_zero,pow_one] using hp.isBigO_sub_partialSum_pow 1
  have hd : (fun x => f x-L x)=O[𝓝 0] (fun x : E=> ‖x‖^2) := by
    simpa only [zero_add,hP2] using hp.isBigO_sub_partialSum_pow 2
  have hLin : (fun x => L x)=O[𝓝 0] (fun x : E=> ‖x‖) := by
    apply IsBigO.of_bound ‖L‖
    filter_upwards with x
    simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x)] using L.le_opNorm x
  have h := hd.mul (hq.add hLin)
  exact h.congr (fun x=>by ring) (fun x=>by ring)

theorem actual_mounted_rejection_velocity_norm (S : SpectralPort ι) (x a b : ℝ) (η : Copy→ℝ) :
    let V := actualDressedOctetPort S 0 0 0
    let Q := (1:Matrix M M ℝ)-V*Vᵀ
    let W := actualMountedPortVelocity S x a b
    ∑ i, ((-(Q*W)) *ᵥ η) i^2 =
      (actualMountTransverseVariance S*signedNormSq x a b)*(η ⬝ᵥ η) := by
  intro V Q W
  let X := -(Q*W)
  have hP := actual_octet_physical_body_projector S 0 0 0
  have ht : Qᵀ=Q := by
    change ((1:Matrix M M ℝ)-V*Vᵀ)ᵀ=1-V*Vᵀ
    simp only [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hq : Q*Q=Q := by
    change ((1:Matrix M M ℝ)-V*Vᵀ)*((1:Matrix M M ℝ)-V*Vᵀ)=1-V*Vᵀ
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.one_mul,
      Matrix.mul_one,hP.2.1]
    abel
  have hp : Wᵀ*Q*W=actualMountTransverseVariance S • (Gr x a b*Gr x a b) :=
    actual_mounted_origin_transverse_velocity_pair S x a b x a b
  have hX : Xᵀ*X=(actualMountTransverseVariance S*signedNormSq x a b) • (1:Matrix Copy Copy ℝ) := by
    unfold X
    rw [Matrix.transpose_neg,Matrix.transpose_mul,Matrix.neg_mul,Matrix.mul_neg,neg_neg,ht]
    calc
      _ = Wᵀ*(Q*Q)*W := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hq,hp,←pow_two,Gr_sq,smul_smul]
  change (∑ i, (X *ᵥ η) i^2)=_
  simp only [pow_two]
  change (X *ᵥ η) ⬝ᵥ (X *ᵥ η)=_
  rw [←Matrix.dotProduct_transpose_mulVec X η (X *ᵥ η),Matrix.mulVec_mulVec,hX,
    Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]


theorem actual_signed_coordinate_norm_sq (X : R) :
    ‖X‖^2=signedNormSq (X 0) (X 1) (X 2) := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change X 0 ^ 2 + (X 1 ^ 2 + X 2 ^ 2) = signedNormSq (X 0) (X 1) (X 2)
  simp only [signedNormSq,add_assoc]

private theorem analytic_rect_rejection (F : R→B) (η : Copy→ℝ)
    (hF : AnalyticAt ℝ F 0) (h0 : F 0=0) (D : R →L[ℝ] B)
    (hD : HasFDerivAt F D 0) :
    (fun r : R => ∑ i, (((F r) *ᵥ η) i^2-((D r) *ᵥ η) i^2))
      =O[𝓝 0] (fun r : R=>‖r‖^3) := by
  apply Asymptotics.IsBigO.fun_sum
  intro i _
  let E := jointRejectEntry η i
  have hE : AnalyticAt ℝ (fun r : R => E (F r)) 0 := (E.analyticAt (F 0)).comp hF
  have hE0 : E (F 0)=0 := by rw [h0,map_zero]
  have hED : HasFDerivAt (fun r : R => E (F r)) (E.comp D) 0 :=
    E.hasFDerivAt.comp 0 hD
  have hb := analytic_joint_probability (f := fun r : R => E (F r))
    (L := E.comp D) hE hE0 hED
  simpa only [ContinuousLinearMap.comp_apply,E,jointRejectEntry_apply] using hb

/-- Eq. dressed:loss jointly at the origin for the genuinely measured
old port, with one uniform cubic remainder in the signed input norm. -/
theorem original_actual_joint_sudden_mark_loss (S : SpectralPort ι) (η : Copy→ℝ) :
    (fun r : R => (∑ i, ((actualJointSuddenRejectionMap S r) *ᵥ η) i^2)-
      ‖r‖^2*actualMountTransverseVariance S*(η ⬝ᵥ η)) =O[𝓝 0] (fun r : R=>‖r‖^3) := by
  let F := actualJointSuddenRejectionMap S
  let D := fderiv ℝ F 0
  have hF : AnalyticAt ℝ F 0 := actual_joint_sudden_rejection_analytic S 0
  have hD : HasFDerivAt F D 0 := hF.differentiableAt.hasFDerivAt
  have h0 : F 0=0 := actual_joint_sudden_rejection_zero S
  have hs := analytic_rect_rejection F η hF h0 D hD
  have hNorm (r : R) : (∑ i, ((D r) *ᵥ η) i^2)=
      (actualMountTransverseVariance S*‖r‖^2)*(η ⬝ᵥ η) := by
    have hR := actual_joint_sudden_rejection_fderiv S r
    change D r=-( ((1:Matrix M M ℝ)-actualSignedMountedPort S 0*(actualSignedMountedPort S 0)ᵀ)*
      (fderiv ℝ (actualSignedMountedPort S) 0 r)) at hR
    rw [hR,actualSignedMountedPort_zero,actual_signed_mounted_fderiv_origin,
      actual_signed_coordinate_norm_sq]
    exact actual_mounted_rejection_velocity_norm S (r 0) (r 1) (r 2) η
  apply hs.congr_left
  intro r
  rw [Finset.sum_sub_distrib,hNorm]
  ring

theorem original_actual_joint_sudden_mark_loss_normalized (S : SpectralPort ι)
    (η : Copy→ℝ) (hη : η ⬝ᵥ η=1) :
    (fun r : R => (∑ i, ((actualJointSuddenRejectionMap S r) *ᵥ η) i^2)-
      actualMountTransverseVariance S*‖r‖^2) =O[𝓝 0] (fun r : R=>‖r‖^3) := by
  have hh := original_actual_joint_sudden_mark_loss S η
  apply hh.congr_left
  intro r
  rw [hη,mul_one,mul_comm (‖r‖^2)]

#print axioms actual_joint_sudden_rejection_analytic
#print axioms actual_joint_sudden_rejection_fderiv
#print axioms actual_mounted_rejection_velocity_norm
#print axioms original_actual_joint_sudden_mark_loss
#print axioms original_actual_joint_sudden_mark_loss_normalized
end SAQG.Full.Dynamics
