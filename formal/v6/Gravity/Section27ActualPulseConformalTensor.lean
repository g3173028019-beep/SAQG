import Gravity.Section27ActualQuietClassicalGauge
import Gravity.Section27ActualPulseLocalExtension
import Gravity.Section27PillowCapReparam
import Gravity.Section27ConcreteCapFields
import Gravity.Section27ProductScreen
import Gravity.Section27PulseConservation

/-! Actual original §27 tensor calculation in the conformal quiet coordinates.
The previously checked full tensor is evaluated on genuine local C² germs.
A positive representative outside a germ is not a continued solution. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
open Set Filter Function
open scoped ContDiff Topology
namespace SAQG.Full.Gravity.ProductScreen

theorem actual_local_cap_iso_inverse_agrees
    (e : OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ))
    (isActual : (e : (ℝ×ℝ)→(ℝ×ℝ))=isothermalCapChart)
    {z : ℝ×ℝ} (hz : z∈e.target) :
    e.symm z=actualCapIsothermalEquiv.symm z := by
  apply actual_cap_isothermal_chart_bijective.injective
  rw [← isActual,e.right_inv hz,isActual]
  exact (actualCapIsothermalEquiv.apply_symm_apply z).symm

theorem actual_quiet_conformal_weight_smoothAt (j : ActualQuietConformalCoordinate)
    {z : ℝ×ℝ} (hz : z∈actualConformalParameterDomain j) :
    ContDiffAt ℝ ∞ (actualConformalQuietWeight j) z := by
  cases j with
  | cap v e h =>
    change ContDiffAt ℝ ∞ (capIsoArea e) z
    have E : ContDiffAt ℝ ∞ (fun q : ℝ×ℝ =>
        (capConformalWeight (cornerRad (actualCapIsothermalEquiv.symm q)))^2) z :=
      (actual_cap_cartesian_conformal_weight_smooth.comp actual_cap_iso_inverse_smooth).contDiffAt.pow 2
    apply E.congr_of_eventuallyEq
    have hT : z ∈ e.target := hz.1
    filter_upwards [e.open_target.mem_nhds hT] with q hq
    simp [capIsoArea,actual_local_cap_iso_inverse_agrees e h hq]
  | flat s => exact contDiffAt_const
  | edge axis s => exact contDiffAt_const
  | weld v =>
    have hr : 0<cornerRad z := (sq_nonneg _ : 0≤weldAnnulusLower).trans_lt hz.1
    have hR : 0<cornerNormSq z := Real.sqrt_pos.mp hr
    have hN : ContDiff ℝ ∞ cornerNormSq := by unfold cornerNormSq; fun_prop
    have hD : ContDiffAt ℝ ∞ cornerRad z := hN.contDiffAt.sqrt hR.ne'
    exact (contDiffAt_const (c:=(1:ℝ))).div ((contDiffAt_const (c:=(4:ℝ))).mul hD)
      (mul_ne_zero (by norm_num) hr.ne')

private theorem shift_screen_continuous (x : ℝ×ℝ) (i : SIndices) :
    Continuous (shiftScreen x i) := by
  fin_cases i
  · change Continuous (fun t : ℝ => (x.1+t,x.2))
    fun_prop
  · change Continuous (fun t : ℝ => (x.1,x.2+t))
    fun_prop

private theorem shift_screen_zero (x : ℝ×ℝ) (i : SIndices) : shiftScreen x i 0=x := by
  fin_cases i <;> simp [shiftScreen]

private theorem shift_lift_xy (p : Point) (i : SIndices) (t : ℝ) :
    (shift p (liftIndex i) t).xy=shiftScreen p.xy i t := by
  fin_cases i <;> simp [shift,liftIndex,Point.xy,shiftScreen,Fin.ext_iff]

private theorem shift_lift_u (p : Point) (i : SIndices) (t : ℝ) :
    (shift p (liftIndex i) t).u=p.u := by
  fin_cases i <;> simp [shift,liftIndex,Fin.ext_iff]

theorem actual_cartesian_pulse_laplacian_germ {f g : (ℝ×ℝ)→ℝ} {z : ℝ×ℝ}
    (h : f =ᶠ[𝓝 z] g) :
    capEuclideanLaplacian f z=capEuclideanLaplacian g z := by
  have part {x : ℝ×ℝ} (h' : f =ᶠ[𝓝 x] g) (i : SIndices) :
      partialScreen f x i=partialScreen g x i := by
    have hs : Tendsto (shiftScreen x i) (𝓝 0) (𝓝 x) := by
      simpa only [shift_screen_zero] using (shift_screen_continuous x i).continuousAt (x:=(0:ℝ)) |>.tendsto
    exact (h'.comp_tendsto hs).deriv_eq
  have outer (i : SIndices) :
      partialScreen (fun q=>partialScreen f q i) z i =
        partialScreen (fun q=>partialScreen g q i) z i := by
    have h₀ : ∀ᶠ x in 𝓝 z, f =ᶠ[𝓝 x] g := eventually_eventually_nhds.mpr h
    have h1 : (fun q=>partialScreen f q i) =ᶠ[𝓝 z] (fun q=>partialScreen g q i) :=
      h₀.mono (fun _ h' => part h' i)
    have hs : Tendsto (shiftScreen z i) (𝓝 0) (𝓝 z) := by
      simpa only [shift_screen_zero] using (shift_screen_continuous z i).continuousAt (x:=(0:ℝ)) |>.tendsto
    exact (h1.comp_tendsto hs).deriv_eq
  simp only [capEuclideanLaplacian,outer]

private def diagonalQuiet (W : (ℝ×ℝ)→ℝ) (z : ℝ×ℝ) (i j : SIndices) : ℝ :=
  if i=j then W z else 0

private theorem diagonalQuiet_sym (W : (ℝ×ℝ)→ℝ) (z : ℝ×ℝ) (i j : SIndices) :
    diagonalQuiet W z i j=diagonalQuiet W z j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp [diagonalQuiet,h,Ne.symm h]

private theorem diagonalQuiet_smooth (W : (ℝ×ℝ)→ℝ) (hW : ContDiff ℝ 2 W) (i j : SIndices) :
    ContDiff ℝ 2 (fun z=>diagonalQuiet W z i j) := by
  by_cases h : i=j
  · simpa only [diagonalQuiet,h,ite_true] using hW
  · simpa only [diagonalQuiet,h,ite_false] using
      (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ×ℝ=>(0:ℝ)))

private theorem diagonalQuiet_inv_smooth (W : (ℝ×ℝ)→ℝ) (hp : ∀ z,0<W z)
    (hW : ContDiff ℝ 2 W) (i j : SIndices) :
    ContDiff ℝ 1 (fun z=>diagonalQuiet (fun q=>(W q)⁻¹) z i j) :=
  (diagonalQuiet_smooth _ (hW.inv fun z=>(hp z).ne') i j).of_le (by norm_num)

private theorem diagonalQuiet_inv (W : (ℝ×ℝ)→ℝ) (hp : ∀ z,0<W z)
    (z : ℝ×ℝ) (i j : SIndices) :
    ∑ k,diagonalQuiet W z i k*diagonalQuiet (fun q=>(W q)⁻¹) z k j=if i=j then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases h : i=j <;> simp [diagonalQuiet,h,(hp z).ne']
  · intro k _ hk
    simp [diagonalQuiet,Ne.symm hk]
  · simp

private theorem shift_screen_smooth (x : ℝ×ℝ) (i : SIndices) (n : WithTop ℕ∞) :
    ContDiff ℝ n (shiftScreen x i) := by
  fin_cases i
  · change ContDiff ℝ n (fun t : ℝ => (x.1+t,x.2))
    fun_prop
  · change ContDiff ℝ n (fun t : ℝ => (x.1,x.2+t))
    fun_prop

def actualConformalPulseFields
    (A : ℝ→ℝ) (Apos : ∀ u,0<A u) (As : ContDiff ℝ 2 A)
    (H : ℝ×(ℝ×ℝ)→ℝ) (Hs : ContDiff ℝ 2 H)
    (W : (ℝ×ℝ)→ℝ) (Wpos : ∀ z,0<W z) (Ws : ContDiff ℝ 2 W) : Fields where
  A := A
  A_pos := Apos
  A_smooth := As
  H := fun u z=>H (u,z)
  h := diagonalQuiet W
  hi := diagonalQuiet (fun z=>(W z)⁻¹)
  h_sym := diagonalQuiet_sym W
  hi_sym := diagonalQuiet_sym _
  inv_right := diagonalQuiet_inv _ Wpos
  h_smooth := fun x d i j=>(diagonalQuiet_smooth W Ws i j).comp (shift_screen_smooth x d 2)
  hi_smooth := fun x d i j=>(diagonalQuiet_inv_smooth W Wpos Ws i j).comp (shift_screen_smooth x d 1)
  H_smooth := actual_height_C2_follows_from_joint_chart (fun u z=>H (u,z)) Hs

section
variable (A : ℝ→ℝ) (Apos : ∀ u,0<A u) (As : ContDiff ℝ 2 A)
  (H : ℝ×(ℝ×ℝ)→ℝ) (Hs : ContDiff ℝ 2 H)
  (W : (ℝ×ℝ)→ℝ) (Wpos : ∀ z,0<W z) (Ws : ContDiff ℝ 2 W)

local notation "D" => actualConformalPulseFields A Apos As H Hs W Wpos Ws

private theorem conformal_pulse_det (p : Point) : detScreen D p=(W p.xy)^2 := by
  change diagonalQuiet W p.xy 0 0*diagonalQuiet W p.xy 1 1-
    diagonalQuiet W p.xy 0 1*diagonalQuiet W p.xy 1 0=_
  norm_num [diagonalQuiet,Fin.ext_iff,pow_two]

theorem actual_conformal_pulse_tensor_laplacian (p : Point) :
    W p.xy*screenLaplacian D p=capEuclideanLaplacian (fun z=>H (p.u,z)) p.xy := by
  have hD (q : Point) : 0<detScreen D q := by
    rw [conformal_pulse_det A Apos As H Hs W Wpos Ws q]
    exact sq_pos_of_pos (Wpos _)
  have hA (q : Point) : areaDensity D q=W q.xy := by
    rw [areaDensity,conformal_pulse_det A Apos As H Hs W Wpos Ws q,Real.sqrt_sq (Wpos _).le]
  have hGrad (q : Point) (i : SIndices) :
      areaGradFlux D q i=partialScreen (fun z=>H (q.u,z)) q.xy i := by
    simp only [areaGradFlux,hA,gradH,actual_height_partial_along_screen]
    change W q.xy*s2 (fun j=>diagonalQuiet (fun z=>(W z)⁻¹) q.xy i j*
      partialScreen (fun z=>H (q.u,z)) q.xy j)=_
    fin_cases i <;> simp [s2,diagonalQuiet,Fin.ext_iff,←mul_assoc,(Wpos q.xy).ne']
  have hSmooth : ContDiff ℝ 2 ((D).H p.u) := Hs.comp (contDiff_const.prodMk contDiff_id)
  have hFlux := actual_weighted_pulse_flux_from_genuine_smooth_chart D p (hD p) hSmooth
    (diagonalQuiet_inv_smooth W Wpos Ws)
  rw [hA] at hFlux
  convert hFlux using 1
  unfold capEuclideanLaplacian
  simp only [coordDeriv,hGrad,shift_lift_u,shift_lift_xy,partialScreen]

theorem actual_conformal_pulse_tensor_equation
    (F : ℝ) (P : ℝ→(ℝ×ℝ)→ℝ) (p : Point)
    (h : -4*F*A p.u*deriv (deriv A) p.u -
      F*(capEuclideanLaplacian (fun z=>H (p.u,z)) p.xy / W p.xy)=P p.u p.xy) :
    let ρ := fun q=>2*F*quietGaussian D q
    let pulse := fun q=>P q.u q.xy
    (∀ i j, fieldEquation D F ρ pulse p i j) ∧
    (∀ j,pulseCovariantDivergence D pulse p j=0) ∧
    contraction (metric D p) (nullEll D p)=0 ∧
    (metric D p 0 0*metric D p 1 1-metric D p 0 1*metric D p 1 0= -1 ∧
      inverse D p 0 0=0) ∧
    (∀ i j,pulseStress D pulse p i j=invSquare (A p.u)*P p.u p.xy*
      metric D p i 1*metric D p j 1) ∧
    (∀ k j,christoffel D p k j 1=0) := by
  intro ρ pulse
  have hd : 0<detScreen D p := by
    rw [conformal_pulse_det A Apos As H Hs W Wpos Ws p]
    exact sq_pos_of_pos (Wpos _)
  have hL : capEuclideanLaplacian (fun z=>H (p.u,z)) p.xy / W p.xy =
      screenLaplacian D p := by
    rw [←actual_conformal_pulse_tensor_laplacian A Apos As H Hs W Wpos Ws p,mul_div_cancel_left₀ _ (Wpos _).ne']
  rw [hL] at h
  exact ⟨(actual_smooth_quiet_screen_full_local_pulse D F ρ pulse p rfl hd
      (diagonalQuiet_smooth W Ws) (diagonalQuiet_inv_smooth W Wpos Ws)).2 h,
    original_actual_pulse_covariantly_conserved D P p,original_ell_is_null D p,
    actual_axial_determinant_and_null_inverse D p, actual_pulse_covariant_rank_one D pulse p,
    parallel_null_coordinate D p⟩
end

#print axioms actual_local_cap_iso_inverse_agrees
#print axioms actual_quiet_conformal_weight_smoothAt
#print axioms actual_cartesian_pulse_laplacian_germ
#print axioms actual_conformal_pulse_tensor_laplacian
#print axioms actual_conformal_pulse_tensor_equation
end SAQG.Full.Gravity.ProductScreen
