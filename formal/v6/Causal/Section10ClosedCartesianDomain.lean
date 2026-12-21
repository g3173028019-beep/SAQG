import Causal.Section10RadialGraphClosure
import Causal.Section10RadialJetProjection

/-! Full original planar form domain under its closed quadratic-form
construction. Approximate in the three *actual* norms: state, Cartesian
kinetic derivative, and multiplication by the physical radius. The
closed radial graph readback is derived, not included as a hypothesis.
No smoothness is assumed on the limiting planar state. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
open SAQG.Foundation.LogPolar SAQG.Foundation.FibreHilbert
namespace SAQG.Causal.Section10
set_option autoImplicit false
noncomputable section

structure SmoothEndpointEnergyForm where
  wave : (ℝ×ℝ) → ℂ
  smooth : ContDiff ℝ 1 wave
  square : MemLp wave 2 volume
  kinetic : MemLp (fderiv ℝ wave) 2 volume
  radius : MemLp (fun x => actualEndpointRadius x • wave x) 2 volume

def SmoothEndpointEnergyForm.state (u : SmoothEndpointEnergyForm) : PlanarL2 :=
  u.square.toLp u.wave
def SmoothEndpointEnergyForm.jet (u : SmoothEndpointEnergyForm) : CartesianEndpointJetL2 :=
  u.kinetic.toLp _
def SmoothEndpointEnergyForm.position (u : SmoothEndpointEnergyForm) : PlanarL2 :=
  u.radius.toLp _

/-- The finite-mean form domain obtained by closing the true initial
positive graph in the state and the two form norms. It is independent
of a spectral orientation selection. -/
def ActualCartesianEndpointClosedForm (ψ : PlanarL2) : Prop :=
  ∃ (u : ℕ→SmoothEndpointEnergyForm) (D : CartesianEndpointJetL2) (R : PlanarL2),
    Tendsto (fun n => (u n).state) atTop (𝓝 ψ) ∧
    Tendsto (fun n => (u n).jet) atTop (𝓝 D) ∧
    Tendsto (fun n => (u n).position) atTop (𝓝 R)

def ActualCylinderRayAnalytic (G : CylinderL2) : Prop :=
  ∀ᵐ φ ∂angles, ∃ K : ℝ→ℂ, Continuous K ∧ curry G φ =ᵐ[volume] K ∧ PhysicalStripMoments K

private theorem physical_logPolar_state_readback
    {f : ℝ × ℝ → ℂ} (M : MemLp f 2 volume) :
    logPolarUnitary (M.toLp f) =ᵐ[cyl] halfDensity f := by
  filter_upwards [logPolar_rep (M.toLp f),chart_pullback_ae M.coeFn_toLp] with p Y Z
  change logPolarLinear (M.toLp f) p = _
  rw [Y]
  simp only [halfDensity,Z]

private theorem physical_logPolar_position_readback (u : SmoothEndpointEnergyForm) :
    logPolarUnitary u.position =ᵐ[cyl] fun p =>
      (Real.exp p.1:ℝ) • halfDensity u.wave p := by
  filter_upwards [physical_logPolar_state_readback u.radius] with ⟨t,φ⟩ H
  change logPolarUnitary u.position (t,φ) = _ at H
  rw [H]
  simp only [halfDensity,positive_log_polar_cartesian_radius,Complex.real_smul]

private theorem physical_ray_integral_rule (u : SmoothEndpointEnergyForm) (φ a b : ℝ) :
    planarRadialState u.wave φ b - planarRadialState u.wave φ a =
      ∫ t in a..b, planarRadialDerivative u.wave (t,φ) := by
  have MC : Continuous (fderiv ℝ u.wave) := u.smooth.continuous_fderiv (by norm_num)
  have C := ((MC.comp chart_continuous).clm_apply chart_continuous).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => φ))
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => original_cartesian_radial_chain_rule u.wave u.smooth t φ) (C.intervalIntegrable a b)).symm

theorem original_entire_cartesian_closed_form_has_analytic_radial_slices
    (ψ : PlanarL2) (F : ActualCartesianEndpointClosedForm ψ) :
    ActualCylinderRayAnalytic (logPolarUnitary ψ) := by
  obtain ⟨u,D,R,us,ud,ur⟩ := F
  let g := fun n => logPolarUnitary (u n).state
  let v := fun n => actualEndpointRadialJet (u n).jet
  let w := fun n => logPolarUnitary (u n).position
  let G := logPolarUnitary ψ
  let V := actualEndpointRadialJet D
  let W := logPolarUnitary R
  have gL : Tendsto g atTop (𝓝 G) := logPolarUnitary.continuous.continuousAt.tendsto.comp us
  have vL : Tendsto v atTop (𝓝 V) := actualEndpointRadialJet.continuous.continuousAt.tendsto.comp ud
  have wL : Tendsto w atTop (𝓝 W) := logPolarUnitary.continuous.continuousAt.tendsto.comp ur
  have lift_limit (f : ℕ→CylinderL2) (x : CylinderL2) (L : Tendsto f atTop (𝓝 x)) :
      Tendsto (fun n => fibreUnitary (f n)) atTop (𝓝 (fibreUnitary x)) :=
    fibreUnitary.continuous.continuousAt.tendsto.comp L
  obtain ⟨s,sm,hs⟩ := (tendstoInMeasure_of_tendsto_Lp (lift_limit g G gL)).exists_seq_tendsto_ae
  obtain ⟨r,rm,hr⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((lift_limit v V vL).comp sm.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨j,jm,hj⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((lift_limit w W wL).comp (sm.comp rm).tendsto_atTop)).exists_seq_tendsto_ae
  let n := s ∘ r ∘ j
  have gLim : ∀ᵐ φ ∂angles, Tendsto (fun i => curry (g (n i)) φ) atTop (𝓝 (curry G φ)) :=
    hs.mono fun φ H => H.comp (rm.comp jm).tendsto_atTop
  have vLim : ∀ᵐ φ ∂angles, Tendsto (fun i => curry (v (n i)) φ) atTop (𝓝 (curry V φ)) :=
    hr.mono fun φ H => H.comp jm.tendsto_atTop
  have wLim : ∀ᵐ φ ∂angles, Tendsto (fun i => curry (w (n i)) φ) atTop (𝓝 (curry W φ)) := hj
  have Gread : ∀ᵐ φ ∂angles, ∀ i, curry (g (n i)) φ =ᵐ[volume] fun t =>
      halfDensity (u (n i)).wave (t,φ) := by
    apply ae_all_iff.2
    intro i
    filter_upwards [curry_ae_radial (g (n i)),
      ae_radial_slices (physical_logPolar_state_readback (u (n i)).square)] with φ H K
    exact H.trans K
  have Vread : ∀ᵐ φ ∂angles, ∀ i, curry (v (n i)) φ =ᵐ[volume] fun t =>
      planarRadialDerivative (u (n i)).wave (t,φ) := by
    apply ae_all_iff.2
    intro i
    filter_upwards [curry_ae_radial (v (n i)),
      ae_radial_slices (original_radial_jet_graph_readback (u (n i)).wave (u (n i)).kinetic)] with φ H K
    exact H.trans K
  have Wread : ∀ᵐ φ ∂angles, ∀ i, curry (w (n i)) φ =ᵐ[volume] fun t =>
      (Real.exp t:ℝ) • halfDensity (u (n i)).wave (t,φ) := by
    apply ae_all_iff.2
    intro i
    filter_upwards [curry_ae_radial (w (n i)),
      ae_radial_slices (physical_logPolar_position_readback (u (n i)))] with φ H K
    exact H.trans K
  filter_upwards [gLim,vLim,wLim,Gread,Vread,Wread] with φ aG aV aW bG bV bW
  let h := fun i => planarRadialState (u (n i)).wave φ
  refine original_closed_radial_graph_has_analytic_halfDensity h
    (fun i => curry (v (n i)) φ) (fun i => curry (g (n i)) φ) (fun i => curry (w (n i)) φ)
    (curry V φ) (curry G φ) (curry W φ) ?_ ?_ ?_ aG aV aW
  · intro i a b
    rw [physical_ray_integral_rule (u (n i)) φ a b]
    exact intervalIntegral.integral_congr_ae ((bV i).symm.mono fun _ H _ => H)
  · intro i
    refine (bG i).mono (fun t H => ?_)
    change curry (g (n i)) φ t =
      (Real.exp t:ℝ) • (u (n i)).wave (chart (t,φ))
    exact H
  · intro i
    exact (bW i).trans ((bG i).symm.mono fun t H => congrArg ((Real.exp t:ℝ) • ·) H)

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.original_entire_cartesian_closed_form_has_analytic_radial_slices
