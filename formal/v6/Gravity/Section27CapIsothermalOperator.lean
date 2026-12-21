import Gravity.Section27CapIsothermalChart
import Gravity.Section27Metric

/-! The literal two-dimensional divergence operator in the actual
smooth cap chart. The Euclidean Poisson right-hand side retains the
geometric quiet-area factor. This is local elliptic reduction only;
there is no construction or regularity claim for a global weak solution. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace SAQG.Full.Gravity.ProductScreen

theorem actual_cap_conformal_weight_at_centre (r : ℝ) (h : r≤1) :
    capConformalWeight r=1 := by
  unfold capConformalWeight
  by_cases hr : r≤0
  · exact ite_eq_left hr
  · have H : 0<r := lt_of_not_ge hr
    have E : capRadiusProfile r=r := core_exact_centre actualSmoothUnitCore (1/2) r H.le h
    rw [ite_eq_right hr,E,isothermalRadius_at_centre r h,div_self H.ne']

theorem actual_cap_conformal_weight_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) capConformalWeight := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr : 0<r
  · have h := capRadiusProfile_smooth.contDiffAt.div
      isothermalRadius_smooth.contDiffAt (isothermalRadius_pos r hr).ne'
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with q hq
    exact ite_eq_right (show (0:ℝ)<q from hq).not_ge
  · have Hr : r<1 := (le_of_not_gt hr).trans_lt zero_lt_one
    apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds Hr] with q hq
    exact actual_cap_conformal_weight_at_centre q (show q<1 from hq).le

theorem actual_cap_cartesian_conformal_weight_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z=>capConformalWeight (cornerRad z)) := by
  have N : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cornerNormSq := by
    unfold cornerNormSq
    fun_prop
  have Rc : Continuous cornerRad := Real.continuous_sqrt.comp N.continuous
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : cornerNormSq z=0
  · have r0 : cornerRad z=0 := by rw [cornerRad,hz,Real.sqrt_zero]
    apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt Rc continuous_const).mem_nhds (by rw [r0]; norm_num : cornerRad z<1)]
      with q hq
    exact actual_cap_conformal_weight_at_centre _ (show cornerRad q<1 from hq).le
  · exact actual_cap_conformal_weight_smooth.contDiffAt.comp z (N.contDiffAt.sqrt hz)

/-- The quiet area density in the actual smooth local isothermal chart. -/
def capIsoArea (e : OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ)) (q : ℝ×ℝ) : ℝ :=
  (capConformalWeight (cornerRad (e.symm q)))^2

def capIsoConductivity (e : OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ)) (q : ℝ×ℝ)
    (i j : Fin 2) : ℝ :=
  let W := capIsoArea e q
  Real.sqrt (W*W)*(if i=j then W⁻¹ else 0)

def capIsoDivergence (e : OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ))
    (f : (ℝ×ℝ)→ℝ) (q : ℝ×ℝ) : ℝ :=
  s2 (fun i=>partialScreen (fun x=>s2 (fun j=>capIsoConductivity e x i j*partialScreen f x j)) q i)

def capEuclideanLaplacian (f : (ℝ×ℝ)→ℝ) (q : ℝ×ℝ) : ℝ :=
  s2 (fun i=>partialScreen (fun x=>partialScreen f x i) q i)

theorem actual_cap_isothermal_divergence_is_flat
    (e : OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ)) (f : (ℝ×ℝ)→ℝ) (q : ℝ×ℝ) :
    capIsoDivergence e f q=capEuclideanLaplacian f q := by
  have C (x : ℝ×ℝ) (i j : Fin 2) : capIsoConductivity e x i j=if i=j then 1 else 0 :=
    actual_cap_isothermal_unit_conductivity (e.symm x) i j
  have fl (i : Fin 2) :
      (fun x=>s2 (fun j=>capIsoConductivity e x i j*partialScreen f x j))=
        (fun x=>partialScreen f x i) := by
    funext x
    fin_cases i <;> simp [s2,C]
  unfold capIsoDivergence capEuclideanLaplacian
  simp only [fl]

theorem actual_cap_isothermal_area_positive
    (e : OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ)) (q : ℝ×ℝ) : 0<capIsoArea e q := by
  let r := cornerRad (e.symm q)
  have h : 0<capConformalWeight r := by
    unfold capConformalWeight
    by_cases H : r≤0
    · rw [ite_eq_left H]; norm_num
    · have R := lt_of_not_ge H
      rw [ite_eq_right H]
      exact div_pos (capRadiusProfile_pos _ R) (isothermalRadius_pos _ R)
  exact sq_pos_of_pos h

/-- On a genuine smooth cap chart the closed-screen local operator
`-F Δ_h` is the rescaled Euclidean Laplacian. The right-hand side must
be multiplied by the physical quiet area density, not left unchanged. -/
theorem actual_cap_isothermal_local_poisson_reduction (z : ℝ×ℝ) :
    ∃ e : OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ), z∈e.source ∧
      (e : (ℝ×ℝ)→(ℝ×ℝ))=isothermalCapChart ∧
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (capIsoArea e) (isothermalCapChart z) ∧
      ∀ (f : (ℝ×ℝ)→ℝ) (q : ℝ×ℝ) (F P mean : ℝ),
        -F*(capIsoDivergence e f q/capIsoArea e q)=P-mean ↔
          -F*capEuclideanLaplacian f q=capIsoArea e q*(P-mean) := by
  obtain ⟨e,hs,H,E⟩ := actual_cap_isothermal_has_smooth_local_inverse z
  have cA : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (capIsoArea e) (isothermalCapChart z) :=
    ((actual_cap_cartesian_conformal_weight_smooth.contDiffAt.comp _ E).pow 2)
  refine ⟨e,hs,H,cA,?_⟩
  intro f q F P mean
  rw [actual_cap_isothermal_divergence_is_flat,←mul_div_assoc,div_eq_iff (actual_cap_isothermal_area_positive e q).ne',
    mul_comm (P-mean)]

#print axioms actual_cap_conformal_weight_at_centre
#print axioms actual_cap_cartesian_conformal_weight_smooth
#print axioms actual_cap_isothermal_divergence_is_flat
#print axioms actual_cap_isothermal_local_poisson_reduction
end SAQG.Full.Gravity.ProductScreen
