import Gravity.Section08PhysicalChartConnection

/-! Actual curvature naturality: differentiate the genuine Koszul
transition twice in the alternating directions. The third chart
derivative cancels by actual Fréchet Schwarz symmetry. -/
open Filter
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.ReggeInterpolation
open GeodesicBVP GeodesicEdge
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1900000
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def coordinateRiemann (Γ : X→Connection X) (x a b c : X) : X :=
  fderiv ℝ Γ x a b c-fderiv ℝ Γ x b a c+
    Γ x a (Γ x b c)-Γ x b (Γ x a c)

private theorem differentiated_chart_connection (Γ : X→Connection X) (Γ' : Y→Connection Y)
    (Ψ : X→Y) (x : X) (hΨ : ContDiffAt ℝ 3 Ψ x)
    (hg : DifferentiableAt ℝ Γ x) (hg' : DifferentiableAt ℝ Γ' (Ψ x))
    (H : ∀ᶠ z in 𝓝 x,∀ u v,fderiv ℝ Ψ z (Γ z u v)=
      fderiv ℝ (fderiv ℝ Ψ) z u v+Γ' (Ψ z) (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z v))
    (a b c : X) :
    fderiv ℝ (fderiv ℝ Ψ) x a (Γ x b c)+fderiv ℝ Ψ x (fderiv ℝ Γ x a b c)=
      fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) x a b c+
      fderiv ℝ Γ' (Ψ x) (fderiv ℝ Ψ x a) (fderiv ℝ Ψ x b) (fderiv ℝ Ψ x c)+
      Γ' (Ψ x) (fderiv ℝ (fderiv ℝ Ψ) x a b) (fderiv ℝ Ψ x c)+
      Γ' (Ψ x) (fderiv ℝ Ψ x b) (fderiv ℝ (fderiv ℝ Ψ) x a c) := by
  let J := fderiv ℝ Ψ
  let K := fderiv ℝ J
  have h₁ : ContDiffAt ℝ 2 J x := hΨ.fderiv_right (by norm_num)
  have h₂ : ContDiffAt ℝ 1 K x := h₁.fderiv_right (by norm_num)
  have Jd := (h₁.differentiableAt (by decide)).hasFDerivAt
  have Kd := (h₂.differentiableAt (by decide)).hasFDerivAt
  have Ψd := (hΨ.differentiableAt (by decide)).hasFDerivAt
  have left := Jd.clm_apply ((hg.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply
    (hasFDerivAt_const c x))
  have right := ((Kd.clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)).add
    (((hg'.hasFDerivAt.comp x Ψd).clm_apply (Jd.clm_apply (hasFDerivAt_const b x))).clm_apply
      (Jd.clm_apply (hasFDerivAt_const c x)))
  have E : (fun z=>J z (Γ z b c))=ᶠ[𝓝 x]
      (fun z=>K z b c+Γ' (Ψ z) (J z b) (J z c)) := by
    filter_upwards [H] with z Hz
    exact Hz b c
  have R := congrArg (fun D : X→L[ℝ]Y=>D a) (left.unique (right.congr_of_eventuallyEq E))
  change fderiv ℝ (fderiv ℝ Ψ) x a (Γ x b c)+fderiv ℝ Ψ x (fderiv ℝ Γ x a b c)=_
  simpa [add_assoc,add_comm,add_left_comm,J,K] using R

theorem actual_coordinate_Riemann_chart_from_connection
    (Γ : X→Connection X) (Γ' : Y→Connection Y) (Ψ : X→Y)
    (x : X) (hΨ : ContDiffAt ℝ 3 Ψ x)
    (hg : DifferentiableAt ℝ Γ x) (hg' : DifferentiableAt ℝ Γ' (Ψ x))
    (H : ∀ᶠ z in 𝓝 x,∀ u v,fderiv ℝ Ψ z (Γ z u v)=
      fderiv ℝ (fderiv ℝ Ψ) z u v+Γ' (Ψ z) (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z v))
    (a b c : X) :
    fderiv ℝ Ψ x (coordinateRiemann Γ x a b c)=
      coordinateRiemann Γ' (Ψ x) (fderiv ℝ Ψ x a) (fderiv ℝ Ψ x b) (fderiv ℝ Ψ x c) := by
  let J := fderiv ℝ Ψ x
  let T := fderiv ℝ (fderiv ℝ Ψ) x
  let U := fderiv ℝ (fderiv ℝ (fderiv ℝ Ψ)) x
  have h₂ : T a b=T b a := (hΨ.of_le (by decide : (2:ℕ∞ω)≤3)).isSymmSndFDerivAt (by simp) _ _
  have h₃ : U a b c=U b a c := by
    have E : ContDiffAt ℝ 2 (fderiv ℝ Ψ) x := hΨ.fderiv_right (by norm_num)
    exact congrArg (fun L : X→L[ℝ]Y=>L c) ((E.isSymmSndFDerivAt (by simp)).eq a b)
  have L₁ := differentiated_chart_connection Γ Γ' Ψ x hΨ hg hg' H a b c
  have L₂ := differentiated_chart_connection Γ Γ' Ψ x hΨ hg hg' H b a c
  have law := H.self_of_nhds
  change J (coordinateRiemann Γ x a b c)=coordinateRiemann Γ' (Ψ x) (J a) (J b) (J c)
  unfold coordinateRiemann
  rw [map_sub,map_add,map_sub]
  change J (fderiv ℝ Γ x a b c)-J (fderiv ℝ Γ x b a c)+
    J (Γ x a (Γ x b c))-J (Γ x b (Γ x a c))=_
  have Q₁ : J (Γ x a (Γ x b c))=T a (Γ x b c)+
      Γ' (Ψ x) (J a) (T b c)+Γ' (Ψ x) (J a) (Γ' (Ψ x) (J b) (J c)) := by
    unfold J T
    rw [law a (Γ x b c),law b c,map_add]
    abel
  have Q₂ : J (Γ x b (Γ x a c))=T b (Γ x a c)+
      Γ' (Ψ x) (J b) (T a c)+Γ' (Ψ x) (J b) (Γ' (Ψ x) (J a) (J c)) := by
    unfold J T
    rw [law b (Γ x a c),law a c,map_add]
    abel
  change T a (Γ x b c)+J (fderiv ℝ Γ x a b c)=U a b c+
    fderiv ℝ Γ' (Ψ x) (J a) (J b) (J c)+
      Γ' (Ψ x) (T a b) (J c)+Γ' (Ψ x) (J b) (T a c) at L₁
  change T b (Γ x a c)+J (fderiv ℝ Γ x b a c)=U b a c+
    fderiv ℝ Γ' (Ψ x) (J b) (J a) (J c)+
      Γ' (Ψ x) (T b a) (J c)+Γ' (Ψ x) (J a) (T b c) at L₂
  rw [Q₁,Q₂]
  rw [h₂,h₃] at L₁
  linear_combination (norm := abel) L₁-L₂

theorem actual_koszul_Riemann_chart_covariance
    (g : X→EdgeMetric X) (g' : Y→EdgeMetric Y)
    (Γ : X→Connection X) (Γ' : Y→Connection Y)
    (Ψ : X→Y) (x : X) (hΨ : ContDiffAt ℝ 3 Ψ x)
    (dΓ : DifferentiableAt ℝ Γ x) (dΓ' : DifferentiableAt ℝ Γ' (Ψ x))
    (Geom : ∀ᶠ z in 𝓝 x,ContDiffAt ℝ 2 Ψ z ∧ DifferentiableAt ℝ g z ∧
      DifferentiableAt ℝ g' (Ψ z) ∧
      (∀ᶠ q in 𝓝 z,g q=chartPullbackEdgeMetric (fderiv ℝ Ψ q) (g' (Ψ q))) ∧
      (∀ u v,g' (Ψ z) u v=g' (Ψ z) v u) ∧ Function.Injective (g' (Ψ z)) ∧
      Function.Surjective (fderiv ℝ Ψ z) ∧ MetricKoszulAt g Γ z ∧ MetricKoszulAt g' Γ' (Ψ z))
    (a b c : X) :
    fderiv ℝ Ψ x (coordinateRiemann Γ x a b c)=
      coordinateRiemann Γ' (Ψ x) (fderiv ℝ Ψ x a) (fderiv ℝ Ψ x b) (fderiv ℝ Ψ x c) := by
  apply actual_coordinate_Riemann_chart_from_connection Γ Γ' Ψ x hΨ dΓ dΓ' _ a b c
  filter_upwards [Geom] with z hz
  obtain ⟨ψ,dg,dg',metric,sym,nd,j,k,k'⟩ := hz
  exact actual_koszul_geodesic_chart_law g g' Γ Γ' Ψ z ψ dg dg' metric sym nd j k k'

#print axioms actual_coordinate_Riemann_chart_from_connection
#print axioms actual_koszul_Riemann_chart_covariance
end
end SAQG.Sections.Gravity.ReggeInterpolation
