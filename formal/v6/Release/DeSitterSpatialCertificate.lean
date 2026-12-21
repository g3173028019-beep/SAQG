import Release.DeSitterMassiveSpatial
import Release.DeSitterClosedFuture
import Release.CentreCompactGreen

/-! One actual scalar retarded de Sitter family supplies both the proper
four-volume weak unit source and full 3+1 real-space finite propagation.
The same family is integrated over the normalized compact-resolvent
vector measure, with no first mass moment and no postulated signal cone. -/
namespace SAQG.Release.ConformalScalarKG
open MeasureTheory Set MinkowskiSphere CentreFibreMeasure
open scoped FourierTransform Real Interval
noncomputable section
set_option maxHeartbeats 1700000

def spatialCertificateMode (U : ((ℝ×ℝ)×ℝ)→ℝ×ℝ) (T p m : ℝ) : Prop :=
  (∀ t<0, slabModeGreen U p m t=0) ∧
  (∀ t∈Icc (0:ℝ) T, (slabModeGreen U p m t)^2 ≤ Real.exp
    ((1+2*(deSitterScale T)^2+2*deSitterScale T)*t)) ∧
  ∀ φ φ₁ φ₂ : ℝ→ℝ,
    (∀ t∈Icc 0 T, HasDerivAt φ (φ₁ t) t) →
    (∀ t∈Icc 0 T, HasDerivAt φ₁ (φ₂ t) t) →
    ContinuousOn φ₂ (Icc 0 T) → φ T=0 → φ₁ T=0 →
    (∫ t in 0..T, (deSitterScale t)^4*slabModeGreen U p m t *
      mode (deSitterScale t) ((deSitterScale t)^2) p m (φ t) (φ₁ t) (φ₂ t))=φ 0

def spatialCertificateCone (U : ((ℝ×ℝ)×ℝ)→ℝ×ℝ) (T : ℝ) : Prop :=
  ∀ m≥0, ∀ (f : Space3→ℂ), Continuous f → Integrable f → Integrable (𝓕 f) →
    ∀ S : Set Space3, (∀ x∉S, f x=0) →
      ∀ t≤T, ∀ x, (t,x)∉metricFuture S → massiveSpatial U m f t x=0

theorem deSitter_spatial_certificate (T : ℝ) (hT : 0≤T) (hT₁ : T<1) :
    ∃ U : ((ℝ×ℝ)×ℝ)→ℝ×ℝ, Continuous U ∧
      (∀ p m, 0≤m → spatialCertificateMode U T p m) ∧ spatialCertificateCone U T := by
  obtain ⟨U,hU,h0,hD⟩ := deSitter_joint_shared_modes T hT hT₁
  refine ⟨U,hU,?_,?_⟩
  · intro p m hm
    exact deSitter_weak_from_shared_modes p m T hm hT hT₁
      (fun t => (U ((p,m),t)).1) (fun t => (U ((p,m),t)).2)
      (congrArg Prod.fst (h0 p m)) (congrArg Prod.snd (h0 p m))
      (fun t ht => (hD p m t ht).1) (fun t ht => (hD p m t ht).2)
  · intro m hm f hfc hf hF S hS t ht x hx
    exact shared_modes_massive_spatial_speed U hU h0 T hT hT₁ hD m hm f hfc hf hF S hS ht hx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def centreDeSitterSpatial (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (U : ((ℝ×ℝ)×ℝ)→ℝ×ℝ) (f : Space3→ℂ) (u : H) (z : ℝ×Space3) : ℂ :=
  geometricVectorGreen R hR (fun m z => massiveSpatial U m f z.1 z.2) u z

theorem centreDeSitterSpatial_closed_future (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (hRspec : spectrum ℝ R ⊆ Icc 0 1)
    (U : ((ℝ×ℝ)×ℝ)→ℝ×ℝ) (T : ℝ) (hT₁ : T<1) (hU : spatialCertificateCone U T)
    (f : Space3→ℂ) (hfc : Continuous f) (hf : Integrable f) (hF : Integrable (𝓕 f))
    (u : H) (S : Set Space3) (hS : IsCompact S) (hfS : ∀ x∉S, f x=0) :
    tsupport (fun z : {z : ℝ×Space3 // z.1≤T} => centreDeSitterSpatial R hR U f u z.val) ⊆
      {z : {z : ℝ×Space3 // z.1≤T} | z.val∈metricFuture S} := by
  have hJ : IsClosed {z : {z : ℝ×Space3 // z.1≤T} | z.val∈metricFuture S} := by
    let e : {z : ℝ×Space3 // z.1≤T}→{z : ℝ×Space3 // z.1<1} :=
      fun z => ⟨z.val,z.2.trans_lt hT₁⟩
    have he : Continuous e := continuous_subtypeVal.subtype_mk _
    exact (conformal_future_patch_closed S hS).preimage he
  exact geometricVectorGreen_closed_future R hR hRspec
    (fun m (z : {z : ℝ×Space3 // z.1≤T}) => massiveSpatial U m f z.val.1 z.val.2)
    _ hJ (fun m hm z hz => hU m hm f hfc hf hF S hfS _ z.2 _ hz) u

#print axioms deSitter_spatial_certificate
#print axioms centreDeSitterSpatial_closed_future
end
end SAQG.Release.ConformalScalarKG
