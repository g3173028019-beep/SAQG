import Dynamics.PressureShareComposition

/-! The literal phase quotient tends to the common unloaded first inverse moment
under arbitrary joint positive load removal, not just on the equal-shift ray. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open Set Filter PressureLineMoments PressureGapExpansion
open scoped Topology

private abbrev positivePair : Set (ℝ×ℝ) := (Ioi (0:ℝ)).prod (Ioi (0:ℝ))

theorem original_phase_response_weak_loading_limit (y : ℝ) (hy : 0<y) :
    Tendsto (fun p : ℝ×ℝ =>
      let R := Section16SpacelikeTaylor.averagedResponse (actualRigidRectangleGap y p.1 p.2);
      (-deriv R 0/R 0)) (𝓝[positivePair] (0:ℝ×ℝ)) (𝓝 (1/(6*y))) := by
  let φ := fun p : ℝ×ℝ => actualPhaseTwo y p.1 p.2 1/(6*actualPhaseOne y p.1 p.2 1)
  let c := fun p : ℝ×ℝ => (5*(p.1^2+p.2^2)-18*p.1*p.2)/(360*y^3)
  let f := fun p : ℝ×ℝ => shiftedLineMomentRatio y p.1 p.2 1-c p
  let g := fun p : ℝ×ℝ => 9*(p.1+p.2)^3/y^4
  have hs : Continuous (fun p : ℝ×ℝ => p.1+p.2) := by fun_prop
  have hs0 : Tendsto (fun p : ℝ×ℝ => p.1+p.2) (𝓝[positivePair] (0:ℝ×ℝ)) (𝓝 (0:ℝ)) := by
    have H : ContinuousWithinAt (fun p : ℝ×ℝ => p.1+p.2) positivePair 0 :=
      hs.continuousAt.continuousWithinAt
    simpa using H.tendsto
  have hSmall : ∀ᶠ p : ℝ×ℝ in 𝓝[positivePair] (0:ℝ×ℝ),p.1+p.2<y/4 :=
    (tendsto_order.1 hs0).2 _ (by positivity)
  have hC : ContinuousAt f (0:ℝ×ℝ) := by
    unfold f c shiftedLineMomentRatio
    fun_prop (disch := simp [hy.ne'])
  have hf0 : f (0:ℝ×ℝ)=1/(6*y) := by
    dsimp [f,c,shiftedLineMomentRatio]
    simp only [mul_zero,add_zero,zero_add,zero_pow (by decide : (2:ℕ)≠0),sub_zero,zero_div]
    field_simp [hy.ne'] <;> ring
  have hF : Tendsto f (𝓝[positivePair] (0:ℝ×ℝ)) (𝓝 (1/(6*y))) := by
    rw [← hf0]
    exact hC.continuousWithinAt
  have hCg : Continuous g := by unfold g; fun_prop
  have hg0 : g (0:ℝ×ℝ)=0 := by norm_num [g]
  have hG : Tendsto g (𝓝[positivePair] (0:ℝ×ℝ)) (𝓝 0) := by
    rw [← hg0]
    exact hCg.continuousAt.continuousWithinAt
  have hI : ∀ᶠ p : ℝ×ℝ in 𝓝[positivePair] (0:ℝ×ℝ), |φ p-f p|≤g p := by
    filter_upwards [self_mem_nhdsWithin (s:=positivePair) (a:=(0:ℝ×ℝ)),hSmall] with p hp hS
    have ha : 0<p.1 := hp.1
    have hb : 0<p.2 := hp.2
    have H := actual_weak_loading_cubic_bound y p.1 p.2 hy ha.le hb.le hS.le
    change |shiftedLineMomentRatio y p.1 p.2 1-φ p-c p|≤g p at H
    have hE : -(φ p-f p)=shiftedLineMomentRatio y p.1 p.2 1-φ p-c p := by
      unfold f
      ring
    rw [← abs_neg,hE]
    exact H
  have hDiff : Tendsto (fun p => φ p-f p) (𝓝[positivePair] (0:ℝ×ℝ)) (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simpa only [Real.dist_eq,sub_zero] using
      (squeeze_zero' (Filter.Eventually.of_forall (fun p => abs_nonneg (φ p-f p))) hI hG)
  have hφ' := hDiff.add hF
  simp only [sub_add_cancel,zero_add] at hφ'
  apply hφ'.congr'
  filter_upwards [self_mem_nhdsWithin (s:=positivePair) (a:=(0:ℝ×ℝ))] with p hp
  exact (actual_rigid_phase_measured_moment_ratio y p.1 p.2 hy hp.1 hp.2).2.2.symm

#print axioms original_phase_response_weak_loading_limit
end SAQG.Full.Dynamics.PressureShare
