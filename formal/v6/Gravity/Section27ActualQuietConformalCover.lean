import Gravity.Section27ActualNativeAtlasInstance
import Gravity.Section27CapIsothermalOperator
import Gravity.Section27WeldMetric

/-! Actual conformal chart germs for the original quiet screen. All
four chart types use the pre-existing original coordinates (isothermal
radial reparametrization at caps, ordinary flat and signed edge
coordinates, and the true crossing circular weld annulus). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter Topology
namespace SAQG.Full.Gravity.ProductScreen
open LocalPoincare EdgeChart

inductive ActualQuietConformalCoordinate
  | cap (v : Bool×Bool) (e : OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ))
      (isActual : (e : (ℝ×ℝ)→(ℝ×ℝ))=isothermalCapChart)
  | flat (s : Bool)
  | edge (axis side : Bool)
  | weld (v : Bool×Bool)

def actualConformalParameterDomain : ActualQuietConformalCoordinate→Set (ℝ×ℝ)
  | .cap v e _ => e.target ∩ e.symm ⁻¹' actualScalarChartDomain (.cap v)
  | .flat s => actualScalarChartDomain (.flat s)
  | .edge axis side => actualScalarChartDomain (.edge axis side)
  | .weld v => actualScalarChartDomain (.weld v)

def actualConformalChartToScreen : ActualQuietConformalCoordinate→(ℝ×ℝ)→FourCoreScreen
  | .cap v e _ => actualScalarChartToScreen (.cap v) ∘ e.symm
  | .flat s => actualScalarChartToScreen (.flat s)
  | .edge axis side => actualScalarChartToScreen (.edge axis side)
  | .weld v => actualScalarChartToScreen (.weld v)

def actualConformalQuietWeight : ActualQuietConformalCoordinate→(ℝ×ℝ)→ℝ
  | .cap _ e _ => capIsoArea e
  | .flat _ => fun _=>1
  | .edge _ _ => fun _=>1
  | .weld _ => oldWeldChartWeight

theorem actual_quiet_conformal_parameter_open (j : ActualQuietConformalCoordinate) :
    IsOpen (actualConformalParameterDomain j) := by
  cases j with
  | cap v e h =>
    exact e.continuousOn_symm.isOpen_inter_preimage e.open_target (actual_scalar_chart_domain_open (.cap v))
  | flat s => exact actual_scalar_chart_domain_open (.flat s)
  | edge k s => exact actual_scalar_chart_domain_open (.edge k s)
  | weld v => exact actual_scalar_chart_domain_open (.weld v)

theorem actual_quiet_conformal_weight_positive (j : ActualQuietConformalCoordinate)
    {z : ℝ×ℝ} (hz : z∈actualConformalParameterDomain j) :
    0<actualConformalQuietWeight j z := by
  cases j with
  | cap v e h => exact actual_cap_isothermal_area_positive e z
  | flat s => norm_num [actualConformalQuietWeight]
  | edge k s => norm_num [actualConformalQuietWeight]
  | weld v =>
    have hR : 0<cornerRad z := (sq_nonneg _ : 0≤weldAnnulusLower).trans_lt hz.1
    exact one_div_pos.mpr (mul_pos (by norm_num) hR)

/-- The normalized geometric atlas is actual, not hypothesized. At
each point its named inverse readout is continuous on an open physical
neighborhood and sends that neighborhood into the genuine conformal
parameter domain. -/
theorem actual_quiet_conformal_open_readback_at_every_point (p : FourCoreScreen) :
    ∃ j : ActualQuietConformalCoordinate,∃ U : Set FourCoreScreen,∃ read : FourCoreScreen→(ℝ×ℝ),
      IsOpen U ∧ p∈U ∧ ContinuousOn read U ∧
      MapsTo read U (actualConformalParameterDomain j) ∧
      ∀ x∈U,actualConformalChartToScreen j (read x)=x := by
  rcases original_actual_four_core_point_geometric_classification p with hc|hf|he|hw
  · obtain ⟨v,hv⟩ := hc
    let C := originalCapOpenData v
    have hp : p∈C.region := hv
    obtain ⟨e,he,hIso,_⟩ := actual_cap_isothermal_has_smooth_local_inverse (C.coord p)
    let U := C.region ∩ C.coord ⁻¹' e.source
    let read := e ∘ C.coord
    refine ⟨.cap v e hIso,U,read,C.coordContinuous.isOpen_inter_preimage C.regionOpen e.open_source,
      ⟨hp,he⟩,?_ ,?_ ,?_⟩
    · exact e.continuousOn.comp (C.coordContinuous.mono inter_subset_left) inter_subset_right
    · intro x hx
      change e (C.coord x)∈e.target ∧ e.symm (e (C.coord x))∈actualScalarChartDomain (.cap v)
      exact ⟨e.map_source hx.2,by rw [e.left_inv hx.2]; exact C.coordDomain hx.1⟩
    · intro x hx
      change actualScalarChartToScreen (.cap v) (e.symm (e (C.coord x)))=x
      rw [e.left_inv hx.2]
      exact C.coordInverse x hx.1
  · obtain ⟨s,hs⟩ := hf
    let C := originalFlatOpenData s
    exact ⟨.flat s,C.region,C.coord,C.regionOpen,hs,C.coordContinuous,C.coordDomain,C.coordInverse⟩
  · obtain ⟨axis,side,_,hW,hE⟩ := he
    let C := originalEdgeOpenData axis side
    exact ⟨.edge axis side,C.region,C.coord,C.regionOpen,⟨hW,hE⟩,
      C.coordContinuous,C.coordDomain,C.coordInverse⟩
  · obtain ⟨v,_,hW⟩ := hw
    let C := originalWeldOpenData v
    exact ⟨.weld v,C.region,C.coord,C.regionOpen,hW,C.coordContinuous,C.coordDomain,C.coordInverse⟩

/-- True area times inverse metric for the original conformal chart.
Because the screen has two dimensions, the positive conformal factor
cancels exactly from the conductivity. This also covers the weld weight
computed from the original full bilinear metric. -/
def actualConformalConductivity (j : ActualQuietConformalCoordinate) (z : ℝ×ℝ)
    (a b : Fin 2) : ℝ :=
  let W := actualConformalQuietWeight j z
  Real.sqrt (W*W)*(if a=b then W⁻¹ else 0)

theorem actual_quiet_conformal_unit_conductivity (j : ActualQuietConformalCoordinate)
    {z : ℝ×ℝ} (hz : z∈actualConformalParameterDomain j) (a b : Fin 2) :
    actualConformalConductivity j z a b=if a=b then 1 else 0 := by
  have h := actual_quiet_conformal_weight_positive j hz
  unfold actualConformalConductivity
  dsimp only
  rw [←pow_two,Real.sqrt_sq h.le]
  by_cases he : a=b <;> simp [he,h.ne']

def actualConformalDivergence (j : ActualQuietConformalCoordinate) (f : (ℝ×ℝ)→ℝ)
    (z : ℝ×ℝ) : ℝ :=
  s2 (fun a => partialScreen (fun x=>s2
    (fun b=>actualConformalConductivity j x a b*partialScreen f x b)) z a)

private theorem actual_conformal_flux_at (j : ActualQuietConformalCoordinate)
    (f : (ℝ×ℝ)→ℝ) {x : ℝ×ℝ} (hx : x∈actualConformalParameterDomain j) (a : Fin 2) :
    s2 (fun b=>actualConformalConductivity j x a b*partialScreen f x b)=partialScreen f x a := by
  fin_cases a <;> simp [s2,actual_quiet_conformal_unit_conductivity j hx]

theorem actual_quiet_conformal_divergence_is_cartesian (j : ActualQuietConformalCoordinate)
    (f : (ℝ×ℝ)→ℝ) {z : ℝ×ℝ} (hz : z∈actualConformalParameterDomain j) :
    actualConformalDivergence j f z=capEuclideanLaplacian f z := by
  have each (a : Fin 2) :
      partialScreen (fun x=>s2 (fun b=>actualConformalConductivity j x a b*partialScreen f x b)) z a=
        partialScreen (fun x=>partialScreen f x a) z a := by
    have ho := actual_quiet_conformal_parameter_open j
    have hc : Continuous (shiftScreen z a) := by
      fin_cases a
      · change Continuous (fun t : ℝ=>(z.1+t,z.2))
        fun_prop
      · change Continuous (fun t : ℝ=>(z.1,z.2+t))
        fun_prop
    have hz0 : shiftScreen z a 0=z := by fin_cases a <;> simp [shiftScreen]
    have H : ∀ᶠ t : ℝ in 𝓝 0,shiftScreen z a t∈actualConformalParameterDomain j :=
      (hc.continuousAt.tendsto) (ho.mem_nhds (hz0.symm ▸ hz))
    have E : (fun t : ℝ=>s2 (fun b=>actualConformalConductivity j (shiftScreen z a t) a b*
        partialScreen f (shiftScreen z a t) b)) =ᶠ[𝓝 0]
        (fun t : ℝ=>partialScreen f (shiftScreen z a t) a) := by
      filter_upwards [H] with x hx
      exact actual_conformal_flux_at j f hx a
    exact E.deriv_eq
  unfold actualConformalDivergence capEuclideanLaplacian
  simp only [each]

#print axioms actual_quiet_conformal_parameter_open
#print axioms actual_quiet_conformal_weight_positive
#print axioms actual_quiet_conformal_open_readback_at_every_point
#print axioms actual_quiet_conformal_unit_conductivity
#print axioms actual_quiet_conformal_divergence_is_cartesian
end SAQG.Full.Gravity.ProductScreen
end
