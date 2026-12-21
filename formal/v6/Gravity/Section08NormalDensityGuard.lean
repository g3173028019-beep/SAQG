import Gravity.NormalMetricVolumeBounds
import Gravity.NormalScalarContraction

/-! §8.5 continuum side: derive the actual determinant and inverse
metric controls from the normal-chart metric entries and the center's
negative determinant margin. Then apply the exact coordinate Einstein
density expansion to the same frozen linear operator used in the
registered cochain pairing. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar Set Matrix
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1150000

def coordinateVolumeDensity (g : Matrix4) : ℝ := Real.sqrt (-g.det)
def coordinateMetricInverse (g : Matrix4) : Matrix4 := g⁻¹

theorem normal_metric_det_absolute_bound (G : Matrix4) (Q : ℝ) (hQ : 0≤Q)
    (H : ∀ i j,|G i j|≤Q) : |G.det|≤96*Q^4 := by
  have E := determinant_difference_bound G 0 Q Q hQ hQ H
    (fun _ _=>by simpa only [Matrix.zero_apply,abs_zero] using hQ)
    (fun i j=>by simpa only [Matrix.zero_apply,sub_zero] using H i j)
  simpa only [Matrix.det_zero,sub_zero,show 96*Q^3*Q=96*Q^4 by ring] using E

theorem normal_metric_inverse_absolute_bound (G : Matrix4) (Q γ : ℝ) (hQ : 1≤Q)
    (hγ : 0<γ) (HD : γ≤-G.det) (H : ∀ i j,|G i j|≤Q) (i j : Fin 4) :
    |G⁻¹ i j|≤(96*Q^4)/γ := by
  have A : |G.adjugate i j|≤96*Q^4 := by
    rw [Matrix.adjugate_apply]
    apply normal_metric_det_absolute_bound _ Q (by linarith)
    intro a b
    by_cases E : a=j
    · subst a
      rw [Matrix.updateRow_self]
      by_cases T : b=i <;> simp [T,hQ,show 0≤Q by linarith]
    · simpa only [Matrix.updateRow_ne E] using H a b
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_inv]
  rw [div_eq_mul_inv,mul_comm (96*Q^4)]
  exact mul_le_mul (inv_anti₀ hγ (by rw [abs_of_neg (by linarith : G.det<0)]; exact HD))
    A (abs_nonneg _) (inv_nonneg.mpr hγ.le)

def actualFirstSpatialMetricJet (g : ComponentField) (x : Coord) : FirstMetricJet :=
  fun a i j=>derivativeIn (axis a) (fun y=>g y i j) x

def actualSecondSpatialMetricJet (g : ComponentField) (x : Coord) : SecondMetricJet :=
  fun a b i j=>derivativeIn (axis a) (derivativeIn (axis b) (fun y=>g y i j)) x

def actualSmoothCoordinateCurvatureDensity (g : ComponentField) (x : Coord) : ℝ :=
  smoothScalarDensity (coordinateVolumeDensity (g x)) (coordinateMetricInverse (g x))
    (actualFirstSpatialMetricJet g x) (actualSecondSpatialMetricJet g x)

private theorem normal_metric_inverse_symmetric (G : Matrix4) (hG : ∀ i j,G i j=G j i) :
    ∀ i j,G⁻¹ i j=G⁻¹ j i := by
  have H : Gᵀ=G := by ext i j; exact hG j i
  have X := Matrix.transpose_nonsing_inv G
  rw [H] at X
  intro i j
  exact (congrArg (fun M : Matrix4=>M i j) X).symm

/-- Derive the actual density comparison on the source's local metric
field, with exactly the center volume factor and the cochain's linear
curvature test. The only remaining estimates here are the real zeroth,
first and second metric jets, not curvature or inverse-jet assumptions. -/
theorem actual_local_metric_density_remainder
    (g : ComponentField) (x : Coord) (Q D B γ r : ℝ)
    (hQ : 1≤Q) (hD : 0≤D) (hB : 0≤B) (hγ : 0<γ) (hr : 0≤r)
    (gS : ∀ q i j,g q i j=g q j i)
    (centerMargin : 2*γ≤ -Matrix.det (g 0 : Matrix4))
    (marginSmall : 96*Q^3*D*r^2≤γ)
    (h₀ : ∀ i j, |g 0 i j|≤Q) (hx : ∀ i j, |g x i j|≤Q)
    (hclose : ∀ i j,|g x i j-g 0 i j|≤D*r^2)
    (hfirst : ∀ a i j,|actualFirstSpatialMetricJet g x a i j|≤D*r)
    (hsecond : ∀ a b i j,|actualSecondSpatialMetricJet g x a b i j|≤B) :
    let M := Real.sqrt (96*Q^4)
    let K := 96*Q^4/γ
    let I := 16*K^2*D
    let W := 96*Q^3*D/(2*Real.sqrt γ)
    |actualSmoothCoordinateCurvatureDensity g x -
      coordinateVolumeDensity (g 0) *
        classicalFlatScalar (coordinateMetricInverse (g 0)) (fun q i j=>g q i j-g 0 i j) x| ≤
      16*(M*K*(1920*K^2*D^2)+M*K*(48*I*B)+M*I*(48*K*B)+W*K*(48*K*B))*r^2 := by
  intro M K I W
  let G : Matrix4 := g x
  let G₀ : Matrix4 := g 0
  have eG : |G.det-G₀.det|≤γ :=
    (determinant_difference_bound G G₀ Q (D*r^2) (by linarith) (by positivity) hx h₀ hclose).trans
      (by simpa only [mul_assoc] using marginSmall)
  have bx : γ≤-G.det := by
    change 2*γ≤-G₀.det at centerMargin
    linarith only [(abs_le.mp eG).2,centerMargin]
  have b₀ : γ≤-G₀.det := by
    change 2*γ≤-G₀.det at centerMargin
    linarith
  have these : |coordinateVolumeDensity G|≤M := by
    unfold coordinateVolumeDensity M
    have Hd := normal_metric_det_absolute_bound G Q (by linarith) hx
    have hp : 0≤-G.det := hγ.le.trans bx
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [abs_of_nonpos (by linarith : G.det≤0)] at Hd
    exact Real.sqrt_le_sqrt Hd
  have giant : ∀ i j, |G⁻¹ i j|≤K := normal_metric_inverse_absolute_bound G Q γ hQ hγ bx hx
  have giant0 : ∀ i j, |G₀⁻¹ i j|≤K := normal_metric_inverse_absolute_bound G₀ Q γ hQ hγ b₀ h₀
  have hK : 0≤K := by unfold K; positivity
  have hI : 0≤I := by unfold I; positivity
  have hW : 0≤W := by unfold W; positivity
  have detx : IsUnit G.det := isUnit_iff_ne_zero.mpr (by linarith : G.det<0).ne
  have det0 : IsUnit G₀.det := isUnit_iff_ne_zero.mpr (by linarith : G₀.det<0).ne
  have IC (i j : Fin 4) : |G⁻¹ i j-G₀⁻¹ i j|≤I*r^2 := by
    have IX := actual_inverse_metric_difference_bound G G₀ G⁻¹ G₀⁻¹
      (Matrix.nonsing_inv_mul _ detx) (Matrix.mul_nonsing_inv _ det0) K (D*r^2)
      hK (by positivity) giant giant0 hclose i j
    exact IX.trans_eq (by unfold I; ring)
  have WC : |coordinateVolumeDensity G-coordinateVolumeDensity G₀|≤W*r^2 := by
    have W' := lorentz_volumeFactor_difference G G₀ Q (D*r^2) γ
      (by linarith) (by positivity) hγ bx b₀ hx h₀ hclose
    exact W'.trans_eq (by unfold W; ring)
  have RT := normal_scalar_density_remainder
    (coordinateVolumeDensity G) (coordinateVolumeDensity G₀) (coordinateMetricInverse G) (coordinateMetricInverse G₀)
    (actualFirstSpatialMetricJet g x) (actualSecondSpatialMetricJet g x)
    r M K D B I W hr (Real.sqrt_nonneg _) hK hD hB hI hW these WC giant giant0 IC hfirst hsecond
  have Hess : actualSecondSpatialMetricJet g x=
    fun a b i j=>derivativeIn (axis a) (derivativeIn (axis b) (fun y=>g y i j-g 0 i j)) x := by
    funext a b i j
    have P : (fun y=>derivativeIn (axis b) (fun z=>g z i j-g 0 i j) y)
      =derivativeIn (axis b) (fun z=>g z i j) := by
      funext y
      unfold derivativeIn
      rw [fderiv_sub_const]
    simp only [actualSecondSpatialMetricJet,P]
  have symmInv := normal_metric_inverse_symmetric G₀ (gS 0)
  have heq : flatScalarDensity (coordinateVolumeDensity G₀) (coordinateMetricInverse G₀)
      (actualSecondSpatialMetricJet g x)=coordinateVolumeDensity G₀*
      classicalFlatScalar (coordinateMetricInverse G₀) (fun q i j=>g q i j-g 0 i j) x := by
    rw [Hess]
    apply flatScalarDensity_eq_classicalFlatScalar _ _ symmInv
    intro q i j
    rw [gS q i j,gS 0 i j]
  rw [heq] at RT
  exact RT

#print axioms normal_metric_det_absolute_bound
#print axioms normal_metric_inverse_absolute_bound
#print axioms actual_local_metric_density_remainder
end
end SAQG.Sections.Gravity.ReggeInterpolation
