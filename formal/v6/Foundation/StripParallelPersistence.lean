import Foundation.StripCovariantFlux

/-! Common temporal frame and finite owner charge persistence.
Spatial parallel transport and time parallel transport are actual
supplied SU(3) frames satisfying their respective ODEs. Pointwise
curvature and endpoint flux hypotheses are explicit; no Cauchy
constraint evolution is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem stripDt_partial {f : StripPoint → Mat3} {t s : ℝ}
    (h : DifferentiableAt ℝ f (t,s)) :
    HasDerivAt (fun u => f (u,s)) (stripDt f (t,s)) t := by
  have hj : HasDerivAt (fun u : ℝ => (u,s)) stripTime t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  exact h.hasFDerivAt.comp_hasDerivAt t hj

theorem stripDs_partial {f : StripPoint → Mat3} {t s : ℝ}
    (h : DifferentiableAt ℝ f (t,s)) :
    HasDerivAt (fun u => f (t,u)) (stripDs f (t,s)) s := by
  have hj : HasDerivAt (fun u : ℝ => (t,u)) stripSpace s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  exact h.hasFDerivAt.comp_hasDerivAt s hj

theorem spatialParallelFrame_iff_ODE (G : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (l r : ℝ) :
    IsSpatialParallelFrame G A l r ↔
      ∀ t s : ℝ, s ∈ Icc l r →
        HasDerivAt (fun y => G.field (t,y)) (G.field (t,s) * A (t,s) stripSpace) s := by
  constructor
  · intro h t s hs
    have h1 := h t s hs
    unfold gaugeRightCurrent vectorAd at h1
    have he := congrArg (fun M : Mat3 => M * G.field (t,s)) h1
    simp only [mul_assoc,invField_left,mul_one] at he
    rw [← he]
    exact stripDs_hasDerivAt G.field (G.smooth.of_le (by decide)) t s
  · intro h t s hs
    have he := (stripDs_hasDerivAt G.field (G.smooth.of_le (by decide)) t s).unique (h t s hs)
    change dM G.field (t,s) stripSpace = G.field (t,s) * A (t,s) stripSpace at he
    unfold gaugeRightCurrent vectorAd
    rw [he]

/-- A supplied spatial transporter plus flatness on the strip makes
the transformed time potential exactly independent of strip position.
The common K for multiple strips still needs a common frame
registration; it is not inferred from each strip's flatness. -/
theorem stripParallel_time_constant_of_flat (G : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (l r : ℝ) (hg : IsSpatialParallelFrame G A l r)
    (hAt : ∀ x, DifferentiableAt ℝ (fun y => A y stripTime) x)
    (hAs : ∀ x, DifferentiableAt ℝ (fun y => A y stripSpace) x)
    (hFlat : ∀ t s : ℝ, s ∈ Icc l r → connectionCurvature A (t,s) stripTime stripSpace = 0)
    (t s : ℝ) (hs : s ∈ Icc l r) :
    gaugeConnection G A (t,s) stripTime = gaugeConnection G A (t,l) stripTime := by
  let Ft := fun x => gaugeConnection G A x stripTime
  let Fs := fun x => gaugeConnection G A x stripSpace
  have hFt (x : StripPoint) : DifferentiableAt ℝ Ft x :=
    gaugeConnection_differentiable G A x stripTime (hAt x)
  have hFs (x : StripPoint) : DifferentiableAt ℝ Fs x :=
    gaugeConnection_differentiable G A x stripSpace (hAs x)
  have hd (z : ℝ) (hz : z ∈ Icc l r) : HasDerivAt (fun y => Ft (t,y)) 0 z := by
    have ht' := stripDt_partial (hFs (t,z))
    have hs' := stripDs_partial (hFt (t,z))
    have he : (fun y : ℝ => Fs (y,z)) = fun _ => (0 : Mat3) :=
      funext (fun y => spatialParallelFrame_Aspace_zero G A l r hg y z hz)
    rw [he] at ht'
    have hzt : stripDt Fs (t,z) = 0 := ht'.unique (hasDerivAt_const t 0)
    have hcurv := curvature_vectorGauge G A (t,z) stripTime stripSpace (hAt (t,z)) (hAs (t,z))
    rw [hFlat t z hz] at hcurv
    change stripDt Fs (t,z) - stripDs Ft (t,z) + comm (Ft (t,z)) (Fs (t,z)) = vectorAd G (t,z) 0 at hcurv
    have hz0 : Fs (t,z) = 0 := spatialParallelFrame_Aspace_zero G A l r hg t z hz
    rw [hzt,hz0] at hcurv
    have hzs : stripDs Ft (t,z) = 0 := by simpa [comm,vectorAd] using hcurv
    simpa only [hzs] using hs'
  have hFtAll : Differentiable ℝ Ft := hFt
  have hcont : Continuous (fun z => Ft (t,z)) :=
    hFtAll.continuous.comp (continuous_const.prodMk continuous_id)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hcont.continuousOn
    (f' := fun _ => (0 : Mat3))
    (fun z hz => hd z ⟨hz.1.le,hz.2.le.trans hs.2⟩)
    (continuous_const.intervalIntegrable l s)
  have hdiff : Ft (t,s) - Ft (t,l) = 0 := by simpa using hFTC.symm
  exact sub_eq_zero.mp hdiff

structure ParallelStripOwner (K : ℝ → Mat3) where
  left : ℝ
  right : ℝ
  width : left ≤ right
  density : StripPoint → Mat3
  flux : StripPoint → Mat3
  densitySmooth : ContDiff ℝ 1 density
  fluxSmooth : ContDiff ℝ 1 flux
  A : ChartConnection StripPoint
  ATimeContinuous : Continuous (fun x => A x stripTime)
  frame : SmoothSU3 StripPoint
  parallelSpace : IsSpatialParallelFrame frame A left right
  commonTime : ∀ t s : ℝ, s ∈ Icc left right → gaugeConnection frame A (t,s) stripTime = K t
  conservation : ∀ t s : ℝ, s ∈ Icc left right → stripCovariantDiv A density flux (t,s) = 0

/-- An owner assembled from the exact gauged compact face sources.
Only the earlier compact on-shell condition is supplied: the
covariant conservation field follows from the proved Ward identity. -/
noncomputable def actualOnShellParallelStripOwner (K : ℝ → Mat3)
    (U G : SmoothSU3 StripPoint) (A : ChartConnection StripPoint) (c : Sym2 ℝ) (w l r : ℝ)
    (hlr : l ≤ r) (hρ : ContDiff ℝ 1 (actualStripDensity U A c w))
    (hj : ContDiff ℝ 1 (actualStripFlux U A c w))
    (hA : Continuous (fun x => A x stripTime)) (hg : IsSpatialParallelFrame G A l r)
    (hCommon : ∀ t s, s ∈ Icc l r → gaugeConnection G A (t,s) stripTime = K t)
    (hat : ∀ t s, s ∈ Icc l r → DifferentiableAt ℝ (fun x => A x stripTime) (t,s))
    (has : ∀ t s, s ∈ Icc l r → DifferentiableAt ℝ (fun x => A x stripSpace) (t,s))
    (hE : ∀ t s, s ∈ Icc l r → localCompactFieldCoefficient U A c w (t,s) stripTime stripSpace = 0) :
    ParallelStripOwner K where
  left := l
  right := r
  width := hlr
  density := actualStripDensity U A c w
  flux := actualStripFlux U A c w
  densitySmooth := hρ
  fluxSmooth := hj
  A := A
  ATimeContinuous := hA
  frame := G
  parallelSpace := hg
  commonTime := hCommon
  conservation t s hs := localConnection_conserved_onShell U A c w (t,s) stripTime stripSpace
    (hat t s hs) (has t s hs) (hE t s hs)

variable {K : ℝ → Mat3}

noncomputable def ParallelStripOwner.charge (D : ParallelStripOwner K) : ℝ → Mat3 :=
  stripIntegral (stripInFrame D.frame D.density) D.left D.right

noncomputable def ParallelStripOwner.leftFlux (D : ParallelStripOwner K) (t : ℝ) : Mat3 :=
  stripInFrame D.frame D.flux (t,D.left)

noncomputable def ParallelStripOwner.rightFlux (D : ParallelStripOwner K) (t : ℝ) : Mat3 :=
  stripInFrame D.frame D.flux (t,D.right)

theorem ParallelStripOwner.charge_balance (D : ParallelStripOwner K) (t : ℝ) :
    HasDerivAt D.charge (D.leftFlux t - D.rightFlux t - comm (K t) (D.charge t)) t :=
  stripParallel_charge_balance_common_time D.frame D.A K D.density D.flux
    D.densitySmooth D.fluxSmooth D.ATimeContinuous D.left D.right t D.width D.parallelSpace
    (D.commonTime t) (D.conservation t)

noncomputable def sharedStripCharge {ι : Type*} [Fintype ι] (D : ι → ParallelStripOwner K)
    (t : ℝ) : Mat3 := ∑ i, (D i).charge t

theorem sharedStripCharge_balance {ι : Type*} [Fintype ι] (D : ι → ParallelStripOwner K) (t : ℝ) :
    HasDerivAt (sharedStripCharge D)
      ((∑ i, (D i).leftFlux t) - (∑ i, (D i).rightFlux t) -
        comm (K t) (sharedStripCharge D t)) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (D i).charge_balance t)
  have he : (∑ i, comm (K t) ((D i).charge t)) = comm (K t) (sharedStripCharge D t) := by
    change (∑ i, stripCommCLM (K t) ((D i).charge t)) =
      stripCommCLM (K t) (∑ i, (D i).charge t)
    rw [map_sum]
  simp only [Finset.sum_sub_distrib,he] at h
  exact h

theorem sharedStrip_matched_flux_cancel {ι : Type*} [Fintype ι] (D : ι → ParallelStripOwner K)
    (p : ι ≃ ι) (t : ℝ) (hm : ∀ i, (D i).leftFlux t = (D (p i)).rightFlux t) :
    (∑ i, (D i).leftFlux t) = ∑ i, (D i).rightFlux t :=
  (Finset.sum_congr rfl (fun i _ => hm i)).trans (p.sum_comp fun i => (D i).rightFlux t)

def IsSharedTimeTransport (G : SmoothSU3 ℝ) (K : ℝ → Mat3) : Prop :=
  ∀ t, gaugeRightCurrent G t 1 = vectorAd G t (K t)

theorem sharedTimeTransport_iff_ODE (G : SmoothSU3 ℝ) (K : ℝ → Mat3) :
    IsSharedTimeTransport G K ↔ ∀ t, HasDerivAt G.field (G.field t * K t) t := by
  constructor
  · intro h t
    have h1 := h t
    unfold gaugeRightCurrent vectorAd at h1
    have he := congrArg (fun M : Mat3 => M * G.field t) h1
    simp only [mul_assoc,invField_left,mul_one] at he
    rw [← he,dM,fderiv_apply_one_eq_deriv]
    exact (G.smooth.differentiable (by decide) t).hasDerivAt
  · intro h t
    have he := (G.smooth.differentiable (by decide) t).hasDerivAt.unique (h t)
    unfold gaugeRightCurrent vectorAd
    rw [dM,fderiv_apply_one_eq_deriv,he]

/-- Actual integrated balance plus actual shared parallel time frame
give constancy of the transported finite charge, provided the
transported endpoint fluxes cancel at every time. -/
theorem sharedStripCharge_transported_const {ι : Type*} [Fintype ι] (D : ι → ParallelStripOwner K)
    (G : SmoothSU3 ℝ) (hG : IsSharedTimeTransport G K)
    (hflux : ∀ t, (∑ i, (D i).leftFlux t) = ∑ i, (D i).rightFlux t) (t u : ℝ) :
    vectorAd G t (sharedStripCharge D t) = vectorAd G u (sharedStripCharge D u) := by
  let Q := sharedStripCharge D
  have hQ (s : ℝ) : HasDerivAt Q (-comm (K s) (Q s)) s := by
    have h := sharedStripCharge_balance D s
    rw [hflux s,sub_self,zero_sub] at h
    exact h
  have hd : Differentiable ℝ (fun s => vectorAd G s (Q s)) :=
    fun s => vectorAd_differentiable G (hQ s).differentiableAt
  apply is_const_of_deriv_eq_zero hd _ t u
  intro s
  rw [← fderiv_apply_one_eq_deriv]
  change dM (fun y => vectorAd G y (Q y)) s 1 = 0
  have hD : dM Q s 1 = -comm (K s) (Q s) := by
    rw [dM,fderiv_apply_one_eq_deriv,(hQ s).deriv]
  rw [vectorAd_derivative G Q s 1 (hQ s).differentiableAt,hD,hG s,
    vectorAd_neg,← vectorAd_comm,neg_add_cancel]

theorem sharedStripCharge_zero_persists {ι : Type*} [Fintype ι] (D : ι → ParallelStripOwner K)
    (G : SmoothSU3 ℝ) (hG : IsSharedTimeTransport G K)
    (hflux : ∀ t, (∑ i, (D i).leftFlux t) = ∑ i, (D i).rightFlux t)
    (t₀ t : ℝ) (h₀ : sharedStripCharge D t₀ = 0) : sharedStripCharge D t = 0 := by
  have h := sharedStripCharge_transported_const D G hG hflux t t₀
  rw [h₀,show vectorAd G t₀ 0 = 0 by simp [vectorAd]] at h
  calc
    sharedStripCharge D t = vectorAd (inverseGauge G) t (vectorAd G t (sharedStripCharge D t)) :=
      (vectorAd_inverse_cancel' G t _).symm
    _ = 0 := by rw [h]; simp [vectorAd]

theorem sharedStripCharge_zero_persists_matched {ι : Type*} [Fintype ι] (D : ι → ParallelStripOwner K)
    (G : SmoothSU3 ℝ) (hG : IsSharedTimeTransport G K) (p : ι ≃ ι)
    (hm : ∀ i t, (D i).leftFlux t = (D (p i)).rightFlux t)
    (t₀ t : ℝ) (h₀ : sharedStripCharge D t₀ = 0) : sharedStripCharge D t = 0 :=
  sharedStripCharge_zero_persists D G hG (fun s =>
    sharedStrip_matched_flux_cancel D p s (fun i => hm i s)) t₀ t h₀

end SAQG.Foundation.WessZumino
