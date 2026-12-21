import Causal.Section12TiltedGoodStep
import Causal.ActualWardPhysicalAction
import Causal.Section12StationaryPhysical
/-! Explicit ten endpoint coordinates and nonzero native stationary pole,
without an assumed Schur matrix. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12 Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 530000
theorem tilted_variation_end_split (x y z r : ℝ) (X : x≠0) (Y : y≠0) (u v : CutCoordinates)
    (Q : ℝ) (E : u 4=Q) (F : v 4=Q) :
    let d := (TiltStep.mk x y z r Q (wardTip u) (wardTip v)).variation
    d=wardEnd false x u+wardEnd true y v+d 0•northPoleImpulse := by
  let d := (TiltStep.mk x y z r Q (wardTip u) (wardTip v)).variation
  have old (i : Link) : d (oldLengthSlot i)=wardLeg x u i := by
    have T := (TiltStep.mk x y z r Q (wardTip u) (wardTip v)).variation_reads .old (.shell i)
    change d (oldLengthSlot i)=deriv (fun t => flatWardSquaredEdge (tiltedWardTip x z (wardTip u) t) (flatWardShell Q t i)) 0 at T
    rw [(native_tilted_gauge_leg x z Q X (wardTip u) i).deriv] at T
    simpa only [wardLeg,E] using T
  have new (i : Link) : d (newLengthSlot i)=wardLeg y v i := by
    have T := (TiltStep.mk x y z r Q (wardTip u) (wardTip v)).variation_reads .new (.shell i)
    change d (newLengthSlot i)=deriv (fun t => flatWardSquaredEdge (tiltedWardTip y r (wardTip v) t) (flatWardShell Q t i)) 0 at T
    rw [(native_tilted_gauge_leg y r Q Y (wardTip v) i).deriv] at T
    simpa only [wardLeg,F] using T
  change d=wardEnd false x u+wardEnd true y v+d 0•northPoleImpulse
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · change d 0=wardEnd false x u 0+wardEnd true y v 0+d 0*northPoleImpulse 0
    rw [wardEnd_zero_pole,wardEnd_zero_pole]
    simp [northPoleImpulse]
  · simpa [wardEnd,wardEndData,northPoleImpulse,oldLengthSlot] using old .E₁
  · simpa [wardEnd,wardEndData,northPoleImpulse,oldLengthSlot] using old .E₂
  · simpa [wardEnd,wardEndData,northPoleImpulse,oldLengthSlot] using old .E₃
  · simpa [wardEnd,wardEndData,northPoleImpulse,oldLengthSlot] using old .U
  · simpa [wardEnd,wardEndData,northPoleImpulse,oldLengthSlot] using old .V
  · simpa [wardEnd,wardEndData,northPoleImpulse,newLengthSlot] using new .E₁
  · simpa [wardEnd,wardEndData,northPoleImpulse,newLengthSlot] using new .E₂
  · simpa [wardEnd,wardEndData,northPoleImpulse,newLengthSlot] using new .E₃
  · simpa [wardEnd,wardEndData,northPoleImpulse,newLengthSlot] using new .U
  · simpa [wardEnd,wardEndData,northPoleImpulse,newLengthSlot] using new .V


theorem native_pole_negative : ∀ᶠ q : TiltArgs in 𝓝 tOrigin,q.1.1<q.1.2→∀ c : ℝ,0<c→∀ α : RegisteredOpenHinge→ℝ,
    actualHeightHessian c α (tReg q) northPoleImpulse northPoleImpulse<0 := by
  have T : Tendsto Prod.snd (𝓝 tOrigin) (𝓝 ((0,0):ℝ×ℝ)) := continuous_snd.continuousAt
  have X : ∀ᶠ q : TiltArgs in 𝓝 tOrigin,0<q.1.1 := (continuous_fst.comp continuous_fst).continuousAt.eventually
    (eventually_gt_nhds (show (0:ℝ)<tOrigin.1.1 by norm_num [tOrigin]))
  have H : ∀ᶠ q : TiltArgs in 𝓝 tOrigin,|q.2.1|<1 := (show Continuous (fun q : TiltArgs=>|q.2.1|) by fun_prop).continuousAt.eventually
    (eventually_lt_nhds (show |tOrigin.2.1|<(1:ℝ) by norm_num [tOrigin]))
  filter_upwards [X,H,T.eventually native_closed_branch_uniform_width,T.eventually native_flat_uniform_width,
    T.eventually lineA_near_origin_pos,native_exterior_uniform_near_collapse,tOrigin_uniform_positivity]
    with q x h C F A B z w c hc α
  have R := (native_tilted_hessian_rows w A h (C _ _ w) (B w) (F _ _ w) c α).1
  have rr : actualHeightHessian c α (tReg q) northPoleImpulse northPoleImpulse=srcPoleRow (tReg q) c α 0 := by
    rw [actual_height_hessian_reads_directional c α (tReg q) (C _ _ w) (B w)]
    unfold srcPoleRow;rw [chron_control_zero];rfl
  rw [rr];rw [show tReg q=lateralLineRegistration q.1.1 q.1.2 q.2.1 q.2.2 from rfl,R]
  have a:=Real.sqrt_pos.mpr A
  have v : 0<lineV q.2.2 := div_pos (Real.sqrt_pos.mpr (by norm_num [referenceCellVolumeSquare])) a
  exact signed_lateral_pole h (mul_pos a x) (mul_pos a (x.trans w)) z.1 z.2.1 z.2.2.1 hc v (mul_pos a (sub_pos.mpr w))

#print axioms tilted_variation_end_split
#print axioms native_pole_negative
end
end SAQG.Causal.FacetTransport
