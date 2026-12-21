import Gravity.Section27ActualQuietConformalCover
import Gravity.Section27ActualHarmonicMaximum

/-! Actual §27 classical uniqueness modulo the axial shift. The equation
is the original fixed-quiet-area contrast written in genuinely
isoradial cap, flat-sheet, signed-edge, and circular-weld coordinates,
with their exact conformal area factor. We do not assume a global Green
formula, a vanishing energy, or differentiable connecting paths. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter Topology MeasureTheory Complex InnerProductSpace Laplacian
namespace SAQG.Full.Gravity.ProductScreen

local instance classicalGaugeMeasure : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance classicalGaugeBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

def actualConformalHeight (j : ActualQuietConformalCoordinate) (U : ActualContinuousHeight) :
    (ℝ×ℝ)→ℝ := U ∘ actualConformalChartToScreen j

/-- Pointwise contrast on the exact original quiet sphere. The
normalized divergence is `Δ_h`; the second order smoothness assumed
here is regularity of the two classical solutions being compared,
not an existence assertion. -/
def ActualClassicalQuietContrast (F : ℝ) (P U : ActualContinuousHeight) : Prop :=
  ∀ j : ActualQuietConformalCoordinate,
    ContDiffOn ℝ 2 (actualConformalHeight j U) (actualConformalParameterDomain j) ∧
    ∀ q∈actualConformalParameterDomain j,
      -F*(actualConformalDivergence j (actualConformalHeight j U) q / actualConformalQuietWeight j q)=
        P (actualConformalChartToScreen j q)-quietMean actualFourCoreQuietArea P

theorem actual_quiet_classical_cartesian_equation
    (F : ℝ) (P U : ActualContinuousHeight) (h : ActualClassicalQuietContrast F P U)
    (j : ActualQuietConformalCoordinate) {q : ℝ×ℝ} (hq : q∈actualConformalParameterDomain j) :
    -F*capEuclideanLaplacian (actualConformalHeight j U) q=
      actualConformalQuietWeight j q*
        (P (actualConformalChartToScreen j q)-quietMean actualFourCoreQuietArea P) := by
  have h₀ := (h j).2 q hq
  rw [actual_quiet_conformal_divergence_is_cartesian j _ hq,←mul_div_assoc,
    div_eq_iff (actual_quiet_conformal_weight_positive j hq).ne',
    mul_comm (P (actualConformalChartToScreen j q)-quietMean actualFourCoreQuietArea P)] at h₀
  exact h₀

private theorem actual_quiet_classical_same_cartesian_laplacian
    (F : ℝ) (hF : F≠0) (P U V : ActualContinuousHeight)
    (hU : ActualClassicalQuietContrast F P U) (hV : ActualClassicalQuietContrast F P V)
    (j : ActualQuietConformalCoordinate) {q : ℝ×ℝ} (hq : q∈actualConformalParameterDomain j) :
    capEuclideanLaplacian (actualConformalHeight j U) q=
      capEuclideanLaplacian (actualConformalHeight j V) q :=
  mul_left_cancel₀ (neg_ne_zero.mpr hF)
    ((actual_quiet_classical_cartesian_equation F P U hU j hq).trans
      (actual_quiet_classical_cartesian_equation F P V hV j hq).symm)

private theorem actual_quiet_classical_difference_harmonic
    (F : ℝ) (hF : F≠0) (P U V : ActualContinuousHeight)
    (hU : ActualClassicalQuietContrast F P U) (hV : ActualClassicalQuietContrast F P V)
    (j : ActualQuietConformalCoordinate) (q : ℂ)
    (hq : Complex.equivRealProdCLM q∈actualConformalParameterDomain j) :
    HarmonicAt (fun z : ℂ=>U (actualConformalChartToScreen j (Complex.equivRealProdCLM z))-
      V (actualConformalChartToScreen j (Complex.equivRealProdCLM z))) q := by
  let C := Complex.equivRealProdCLM
  let f := actualConformalHeight j U
  let g := actualConformalHeight j V
  let Ω := actualConformalParameterDomain j
  have ho : IsOpen Ω := actual_quiet_conformal_parameter_open j
  have cf (z : ℂ) (hz : C z∈Ω) : ContDiffAt ℝ 2 f (C z) :=
    ((hU j).1 _ hz).contDiffAt (ho.mem_nhds hz)
  have cg (z : ℂ) (hz : C z∈Ω) : ContDiffAt ℝ 2 g (C z) :=
    ((hV j).1 _ hz).contDiffAt (ho.mem_nhds hz)
  have ce : ContDiff ℝ 2 C := C.contDiff
  change HarmonicAt ((f ∘ C)-(g ∘ C)) q
  constructor
  · exact ((cf q hq).comp q ce.contDiffAt).sub ((cg q hq).comp q ce.contDiffAt)
  · have hOpen : IsOpen (C ⁻¹' Ω) := ho.preimage C.continuous
    filter_upwards [hOpen.mem_nhds (show q∈C ⁻¹' Ω from hq)] with z hz
    rw [((cf z hz).comp z ce.contDiffAt).laplacian_sub ((cg z hz).comp z ce.contDiffAt),
      actual_cartesian_laplacian_eq_complex z (cf z hz),actual_cartesian_laplacian_eq_complex z (cg z hz)]
    exact sub_eq_zero.mpr (actual_quiet_classical_same_cartesian_laplacian F hF P U V hU hV j hz)

/-- On the actual compact connected quiet screen, any two classical
solutions to the same contrast equation differ by a single real
number. The proof propagates the maximum in actual conformal charts.
Weak-to-classical regularity and existence are separate statements. -/
theorem original_actual_quiet_classical_unique_mod_axial_shift
    (F : ℝ) (hF : F≠0) (P U V : ActualContinuousHeight)
    (hU : ActualClassicalQuietContrast F P U) (hV : ActualClassicalQuietContrast F P V) :
    ∃! c : ℝ,∀ x : FourCoreScreen,U x=V x+c := by
  let _ := CoverPoincare.actual_four_core_screen_compact
  let _ := CoverPoincare.actual_four_core_screen_connected
  let f : FourCoreScreen→ℝ := fun x=>U x-V x
  have hf : Continuous f := U.continuous.sub V.continuous
  obtain ⟨a,ha,hMax⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set FourCoreScreen).Nonempty)
    hf.continuousOn
  let S := {x | f x=f a}
  have hc : IsClosed S := isClosed_eq hf continuous_const
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    change f p=f a at hp
    obtain ⟨j,B,read,hB,hpB,hread,hDomain,hInv⟩ := actual_quiet_conformal_open_readback_at_every_point p
    let C := Complex.equivRealProdCLM
    let z := C.symm (read p)
    let L : ℂ→ℝ := fun w=>f (actualConformalChartToScreen j (C w))
    have hz : C z=read p := C.apply_symm_apply _
    have hq : C z∈actualConformalParameterDomain j := hz.symm ▸ hDomain hpB
    have haL : L z=f a := by
      change f (actualConformalChartToScreen j (C z))=f a
      rw [hz,hInv p hpB,hp]
    have hMaxL : IsLocalMax L z := by
      change ∀ᶠ w in 𝓝 z,L w≤L z
      exact Filter.Eventually.of_forall (fun w=>by
        rw [haL]
        exact hMax (mem_univ (actualConformalChartToScreen j (C w))))
    have hH : HarmonicAt L z :=
      actual_quiet_classical_difference_harmonic F hF P U V hU hV j z hq
    have hloc := actual_plane_harmonic_local_max_constant hH hMaxL
    have hC : ContinuousAt (C.symm ∘ read) p :=
      (C.symm.continuous.continuousAt.comp_continuousWithinAt (hread p hpB)).continuousAt (hB.mem_nhds hpB)
    have hv : ∀ᶠ q in 𝓝 p,L (C.symm (read q))=L z := hC.tendsto hloc
    filter_upwards [hv,hB.mem_nhds hpB] with q hq hqB
    change f (actualConformalChartToScreen j (C (C.symm (read q))))=L z at hq
    rw [C.apply_symm_apply,hInv q hqB,haL] at hq
    exact hq
  have hS : S=univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨a,rfl⟩
  refine ⟨f a,fun x=>?_,fun c hc=>?_⟩
  · have h : x∈S := hS.symm ▸ mem_univ x
    change U x-V x=f a at h
    linarith
  · have he := hc a
    change c=U a-V a
    linarith

/-- The original axial-coordinate gauge, now with the slice-constant
difference *derived* from the physical quiet-screen equation. For
time-dependent heights, continuity only at one physical base point
suffices to make the resulting axial shift differentiable. -/
theorem original_actual_classical_contrast_axial_coordinate_gauge
    (F : ℝ) (hF : F≠0) (P U V : ℝ→ActualContinuousHeight) (p₀ : FourCoreScreen)
    (hU : ∀ u,ActualClassicalQuietContrast F (P u) (U u))
    (hV : ∀ u,ActualClassicalQuietContrast F (P u) (V u))
    (hTemporal : Continuous (fun u=>U u p₀-V u p₀)) :
    let δ := fun u=>U u p₀-V u p₀
    let rShift := fun u=>∫ t in (0:ℝ)..u,δ t/2
    (∀ u x,U u x=V u x+δ u) ∧
    (∀ u,HasDerivAt rShift (δ u/2) u) ∧
    ∀ u x du dr,-2*du*(dr+(δ u/2)*du)+U u x*du^2=-2*du*dr+V u x*du^2 := by
  let δ := fun u=>U u p₀-V u p₀
  have hShift (u : ℝ) (x : FourCoreScreen) : U u x=V u x+δ u := by
    obtain ⟨c,hc,_⟩ := original_actual_quiet_classical_unique_mod_axial_shift F hF (P u) (U u) (V u) (hU u) (hV u)
    have he : δ u=c := by dsimp only [δ]; linarith only [hc p₀]
    rw [he]
    exact hc x
  refine ⟨hShift,fun u=>actual_any_constant_height_is_gauge δ hTemporal u,?_⟩
  intro u x du dr
  rw [hShift u x]
  simpa only [div_mul_eq_mul_div] using actual_height_shift_axial_line (V u x) (δ u) du dr

#print axioms actual_quiet_classical_cartesian_equation
#print axioms original_actual_quiet_classical_unique_mod_axial_shift
#print axioms original_actual_classical_contrast_axial_coordinate_gauge
end SAQG.Full.Gravity.ProductScreen
end
