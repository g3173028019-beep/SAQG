import Gravity.AreaCarrierLabelChart
import Gravity.AreaCarrierConservation
import Mathlib.Tactic.Ring

/-! Strong pointwise endpoint propagation in the original regular spacetime
chart, from the scalar continuity and transported line bracket, not from a
postulated derivative of the endpoint defect. -/
open Filter Topology
open scoped BigOperators
noncomputable section
namespace SAQG.Gravity.AreaCarrier
set_option maxHeartbeats 1600000

def carrierPartial (f : MovingLabelChart→ℝ) (d p : MovingLabelChart) : ℝ := fderiv ℝ f p d

private theorem carrier_partial_contDiff (f : MovingLabelChart→ℝ) (hf : ContDiff ℝ 2 f)
    (d : MovingLabelChart) : ContDiff ℝ 1 (carrierPartial f d) := by
  change ContDiff ℝ 1 ((ContinuousLinearMap.apply ℝ ℝ d) ∘ fderiv ℝ f)
  exact (ContinuousLinearMap.apply ℝ ℝ d).contDiff.comp (hf.fderiv_right (by decide))

private theorem carrier_partial_sum {ι : Type*} [Fintype ι] (f : ι→MovingLabelChart→ℝ)
    (d p : MovingLabelChart) (hd : ∀ i,DifferentiableAt ℝ (f i) p) :
    carrierPartial (fun q => ∑ i,f i q) d p=∑ i,carrierPartial (f i) d p := by
  unfold carrierPartial
  rw [fderiv_fun_sum (fun i _ => hd i)]
  simp only [_root_.sum_apply]

private theorem carrier_partial_commute (f : MovingLabelChart→ℝ) (hf : ContDiff ℝ 2 f)
    (a b p : MovingLabelChart) :
    carrierPartial (carrierPartial f a) b p=carrierPartial (carrierPartial f b) a p := by
  have hd := (hf.fderiv_right (m:=1) (by decide)).differentiable (by decide) p
  unfold carrierPartial
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ a) ∘ fderiv ℝ f) p b=
    fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ b) ∘ fderiv ℝ f) p a
  rw [((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp p hd.hasFDerivAt).fderiv,
      ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp p hd.hasFDerivAt).fderiv]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) b a

private theorem carrier_clm_add_eval (f g : MovingLabelChart→L[ℝ] ℝ) (x : MovingLabelChart) :
    (f+g) x=f x+g x := rfl
private theorem carrier_clm_sub_eval (f g : MovingLabelChart→L[ℝ] ℝ) (x : MovingLabelChart) :
    (f-g) x=f x-g x := rfl
private theorem carrier_clm_smul_eval (a : ℝ) (f : MovingLabelChart→L[ℝ] ℝ) (x : MovingLabelChart) :
    (a • f) x=a*f x := rfl

private theorem carrier_partial_mul (f g : MovingLabelChart→ℝ) (d p : MovingLabelChart)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    carrierPartial (fun q => f q*g q) d p=
      carrierPartial f d p*g p+f p*carrierPartial g d p := by
  unfold carrierPartial
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [carrier_clm_add_eval,carrier_clm_smul_eval]
  ring

private theorem carrier_partial_add (f g : MovingLabelChart→ℝ) (d p : MovingLabelChart)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    carrierPartial (fun q => f q+g q) d p=carrierPartial f d p+carrierPartial g d p := by
  unfold carrierPartial
  rw [fderiv_fun_add hf hg]
  exact carrier_clm_add_eval _ _ _

private theorem carrier_partial_neg (f : MovingLabelChart→ℝ) (d p : MovingLabelChart) :
    carrierPartial (fun q => -f q) d p= -carrierPartial f d p := by
  unfold carrierPartial
  rw [fderiv_fun_neg]
  rfl

/-- `W = r e` is the true line current and `D` its ordinary spatial
divergence. C² suffices for differentiating the first-order balance;
no third derivative of the spacetime or metric is used here. -/
theorem original_smooth_end_constraint_transport
    (r α : MovingLabelChart→ℝ) (v e : Fin 3→MovingLabelChart→ℝ)
    (hr : ContDiff ℝ 2 r) (hv : ∀ i,ContDiff ℝ 2 (v i)) (he : ∀ i,ContDiff ℝ 2 (e i))
    (p : MovingLabelChart)
    (density : ∀ᶠ q in 𝓝 p,carrierPartial r carrierLabelTime q+
      localDirection (fun j => v j q) (fun j => carrierPartial r (carrierLabelAxis j) q)+
      r q*localExpansion (fun j i => carrierPartial (v i) (carrierLabelAxis j) q)= -α q*r q)
    (bracket : ∀ᶠ q in 𝓝 p, ∀ i,carrierPartial (e i) carrierLabelTime q+
      localAdvect (fun j => v j q) (fun j k => carrierPartial (e k) (carrierLabelAxis j) q) i-
      localAdvect (fun j => e j q) (fun j k => carrierPartial (v k) (carrierLabelAxis j) q) i=α q*e i q)
    :
    let W := fun i q => r q*e i q
    let D := fun q => ∑ i,carrierPartial (W i) (carrierLabelAxis i) q
    carrierPartial D carrierLabelTime p+
      (∑ i,carrierPartial (fun q => v i q*D q) (carrierLabelAxis i) p)=0 := by
  intro W D
  let flux := fun (j i : Fin 3) q => r q*(v j q*e i q-e j q*v i q)
  have hW (i : Fin 3) : ContDiff ℝ 2 (W i) := hr.mul (he i)
  have hF (j i : Fin 3) : ContDiff ℝ 2 (flux j i) := hr.mul (((hv j).mul (he i)).sub ((he j).mul (hv i)))
  have hD : ContDiff ℝ 1 D := by
    unfold D
    exact ContDiff.sum (fun i _ => carrier_partial_contDiff (W i) (hW i) _)
  have hd0 : ∀ q,D q = endDivergenceAt (r q) (fun j => carrierPartial r (carrierLabelAxis j) q)
      (fun j => e j q) (fun j k => carrierPartial (e k) (carrierLabelAxis j) q) := by
    intro q
    unfold D endDivergenceAt localDirection localExpansion
    simp only [W,carrier_partial_mul _ _ _ _ (hr.differentiable (by decide) q)
      ((he _).differentiable (by decide) q),Finset.sum_add_distrib,Finset.mul_sum]
    simp_rw [mul_comm (carrierPartial r _ q)]
  have hbal (i : Fin 3) : (fun q => carrierPartial (W i) carrierLabelTime q+
      (∑ j,carrierPartial (flux j i) (carrierLabelAxis j) q)+v i q*D q) =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [density,bracket] with q den br
    have h := actual_line_current_flux_law (r q) (carrierPartial r carrierLabelTime q) (α q)
      (fun j => carrierPartial r (carrierLabelAxis j) q) (fun j => v j q) (fun j => e j q)
      (fun j => carrierPartial (e j) carrierLabelTime q)
      (fun j k => carrierPartial (v k) (carrierLabelAxis j) q)
      (fun j k => carrierPartial (e k) (carrierLabelAxis j) q) den br i
    have hflux (j : Fin 3) : carrierPartial (flux j i) (carrierLabelAxis j) q=
        materialAntisymmetricFluxDerivativeAt (r q) (fun k => carrierPartial r (carrierLabelAxis k) q)
          (fun j => v j q) (fun j => e j q)
          (fun j k => carrierPartial (v k) (carrierLabelAxis j) q)
          (fun j k => carrierPartial (e k) (carrierLabelAxis j) q) j j i := by
      have hd (f : MovingLabelChart→ℝ) (hf : ContDiff ℝ 2 f) := (hf.differentiable (by decide) q).hasFDerivAt
      have hp := (hd r hr).fun_mul (HasFDerivAt.fun_sub
        ((hd (v j) (hv j)).fun_mul (hd (e i) (he i)))
        ((hd (e j) (he j)).fun_mul (hd (v i) (hv i))))
      unfold carrierPartial flux materialAntisymmetricFluxDerivativeAt
      rw [hp.fderiv]
      simp only [carrier_clm_add_eval,carrier_clm_sub_eval,carrier_clm_smul_eval]
      ring
    simp_rw [hflux]
    rw [hd0]
    change carrierPartial (fun u => r u*e i u) carrierLabelTime q+_+_=0
    rw [carrier_partial_mul _ _ _ _ (hr.differentiable (by decide) q)
      ((he i).differentiable (by decide) q)]
    linarith only [h]
  let D2 := fun i j k l => carrierPartial (carrierPartial (flux k l) (carrierLabelAxis j)) (carrierLabelAxis i) p
  have hcomm (i j k l) : D2 i j k l=D2 j i k l := carrier_partial_commute _ (hF k l) _ _ _
  have hanti (i j k l) : D2 i j k l= -D2 i j l k := by
    have hf : flux k l = fun q => -flux l k q := by funext q; unfold flux; ring
    unfold D2
    rw [hf]
    have hh : carrierPartial (fun q => -flux l k q) (carrierLabelAxis j)=
        (fun q => -carrierPartial (flux l k) (carrierLabelAxis j) q) := by
      funext q
      exact carrier_partial_neg _ _ _
    rw [hh,carrier_partial_neg]
  have hder (i : Fin 3) :
      carrierPartial (carrierPartial (W i) carrierLabelTime) (carrierLabelAxis i) p+
        (∑ j,D2 i j j i)+carrierPartial (fun q => v i q*D q) (carrierLabelAxis i) p=0 := by
    have h₁ := (carrier_partial_contDiff (W i) (hW i) carrierLabelTime).differentiable (by decide) p
    have h₂ (j : Fin 3) := (carrier_partial_contDiff (flux j i) (hF j i) (carrierLabelAxis j)).differentiable (by decide) p
    have h₃ : DifferentiableAt ℝ (fun q => v i q*D q) p :=
      ((hv i).differentiable (by decide) p).mul (hD.differentiable (by decide) p)
    have hs : DifferentiableAt ℝ (fun q => ∑ j,carrierPartial (flux j i) (carrierLabelAxis j) q) p :=
      DifferentiableAt.fun_sum (fun j _ => h₂ j)
    have ha : DifferentiableAt ℝ (fun q => carrierPartial (W i) carrierLabelTime q+
        (∑ j,carrierPartial (flux j i) (carrierLabelAxis j) q)) p := DifferentiableAt.fun_add h₁ hs
    have h := congrArg (fun L : MovingLabelChart→L[ℝ] ℝ => L (carrierLabelAxis i))
      ((hbal i).fderiv_eq (𝕜:=ℝ))
    change carrierPartial (fun q => carrierPartial (W i) carrierLabelTime q+
        (∑ j,carrierPartial (flux j i) (carrierLabelAxis j) q)+v i q*D q) (carrierLabelAxis i) p =
      carrierPartial (fun _ => 0) (carrierLabelAxis i) p at h
    rw [carrier_partial_add _ _ _ _ ha h₃,carrier_partial_add _ _ _ _ h₁ hs,
      carrier_partial_sum _ _ _ h₂] at h
    have hzero : carrierPartial (fun _ => 0) (carrierLabelAxis i) p=0 := by
      simp [carrierPartial]
    exact h.trans hzero
  have hh := actual_end_constraint_propagates D2 _ _ hcomm hanti hder
  rw [carrier_partial_sum _ _ _ (fun i => (carrier_partial_contDiff _ (hW i) _).differentiable (by decide) p)]
  simp_rw [carrier_partial_commute (W _) (hW _) (carrierLabelAxis _) carrierLabelTime]
  exact hh

#print axioms original_smooth_end_constraint_transport
end SAQG.Gravity.AreaCarrier
