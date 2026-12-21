import Quantum.RegisteredCalibration
import Quantum.OriginalDeterminant
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! The occupied strip/cylinder in cg:strip, cg:clock and cg:uniform.
The measured energy profile is a genuinely positive finite measure. The
mechanical incidence and the transfer to a face of independently measured
area are explicit physical assumptions, not deductions from the spin algebra. -/
open Filter Set MeasureTheory Matrix
open scoped BigOperators Topology ENNReal
namespace SAQG.Quantum.OccupiedStrip

noncomputable section
set_option maxHeartbeats 320000

section ReferenceFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def stripPath (base axis : ℝ → E) (rho : ℝ) (τ : ℝ) : E :=
  base τ + rho • axis τ

/-- Derive, rather than postulate, the derivative of X=X₀+ρe on a fixed
radius, with the signed source choice ė=−v u. -/
theorem strip_time_tangent (base axis : ℝ → E) (τ rho v : ℝ) (u : E)
    (hbase : HasDerivAt base u τ) (haxis : HasDerivAt axis ((-v) • u) τ) :
    HasDerivAt (stripPath base axis rho) ((1-rho*v) • u) τ := by
  unfold stripPath
  convert hbase.add (haxis.const_smul rho) using 1
  rw [smul_smul,sub_smul,one_smul,mul_neg,neg_smul,sub_eq_add_neg]

/-- In the reference normal plane the proper lapse comes from the Lorentz
norm of the actual time tangent; the rail cap chooses the positive branch. -/
theorem strip_proper_lapse (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (base axis : ℝ → E)
    (τ rho v R nu : ℝ) (u : E)
    (hbase : HasDerivAt base u τ) (haxis : HasDerivAt axis ((-v) • u) τ)
    (htu : B u u = -1) (hρ : 0 ≤ rho) (hR : rho ≤ R)
    (hν : 0 < nu) (hv : |v| < nu) (hcap : R*nu < 1) :
    0 < 1-rho*v ∧
    Real.sqrt (-(B (deriv (stripPath base axis rho) τ)
                    (deriv (stripPath base axis rho) τ))) = 1-rho*v := by
  have hp := strip_lapse_positive rho R nu v hρ hR hν hv hcap
  refine ⟨hp,?_⟩
  rw [(strip_time_tangent base axis τ rho v u hbase haxis).deriv]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,htu]
  rw [show -( (1-rho*v)*((1-rho*v)*(-1)))=(1-rho*v)^2 by ring,
    Real.sqrt_sq hp.le]

end ReferenceFrame

/-- dμ is the resolved positive energy in one copy (or one measured
bundle). It need not be Lebesgue-absolutely-continuous or atomic. -/
structure Profile (R : ℝ) where
  measure : Measure ℝ
  finite : IsFiniteMeasure measure
  radial : ∀ᵐ r ∂measure, r ∈ Icc 0 R

def Profile.energy {R : ℝ} (S : Profile R) : ℝ :=
  ∫ _ : ℝ, (1:ℝ) ∂S.measure

def Profile.lever {R : ℝ} (S : Profile R) : ℝ :=
  ∫ r : ℝ, r ∂S.measure

def Profile.clockHamiltonian {R : ℝ} (S : Profile R) (v : ℝ) : ℝ :=
  ∫ r : ℝ, (1-r*v) ∂S.measure

theorem Profile.integrable_radius {R : ℝ} (S : Profile R) :
    Integrable (fun r : ℝ => r) S.measure := by
  let := S.finite
  apply (integrable_const R).mono' measurable_id.aestronglyMeasurable
  filter_upwards [S.radial] with r hr
  exact (Real.norm_of_nonneg hr.1).trans_le hr.2

theorem Profile.energy_nonnegative {R : ℝ} (S : Profile R) : 0 ≤ S.energy := by
  exact integral_nonneg fun _ => zero_le_one

theorem Profile.lever_nonnegative {R : ℝ} (S : Profile R) : 0 ≤ S.lever := by
  apply integral_nonneg_of_ae
  exact S.radial.mono fun _ hr => hr.1

theorem Profile.lever_bound {R : ℝ} (S : Profile R) :
    |S.lever| ≤ R*S.energy := by
  let := S.finite
  rw [abs_of_nonneg S.lever_nonnegative]
  calc
    S.lever ≤ ∫ _ : ℝ, R ∂S.measure :=
      integral_mono_ae S.integrable_radius (integrable_const R) (S.radial.mono fun _ hr => hr.2)
    _ = R*S.energy := by simp [Profile.energy,integral_const,smul_eq_mul,mul_comm]

/-- Saturation is stronger than a first-moment calibration: the positive
profile must be concentrated at the outer lever almost everywhere. -/
theorem Profile.lever_bound_equality {R : ℝ} (S : Profile R) :
    S.lever = R*S.energy ↔ (∀ᵐ r ∂S.measure, r=R) := by
  let := S.finite
  have hfint : Integrable (fun r : ℝ => R-r) S.measure := (integrable_const R).sub S.integrable_radius
  have hfn : 0 ≤ᵐ[S.measure] (fun r : ℝ => R-r) :=
    S.radial.mono fun _ h => sub_nonneg.mpr h.2
  have heval : (∫ r : ℝ, (R-r) ∂S.measure) = R*S.energy-S.lever := by
    rw [integral_sub (integrable_const R) S.integrable_radius]
    simp [Profile.energy,Profile.lever,integral_const,smul_eq_mul,mul_comm]
  have hs : S.lever = R*S.energy ↔ R*S.energy-S.lever=0 := by
    rw [sub_eq_zero]
    exact eq_comm
  rw [hs,← heval,integral_eq_zero_iff_of_nonneg_ae hfn hfint]
  apply Filter.eventually_congr
  apply Eventually.of_forall
  intro r
  change R-r=0 ↔ r=R
  exact sub_eq_zero.trans eq_comm

theorem Profile.clock_evaluation {R : ℝ} (S : Profile R) (v : ℝ) :
    S.clockHamiltonian v = S.energy-v*S.lever := by
  let := S.finite
  unfold Profile.clockHamiltonian Profile.energy Profile.lever
  have hf : (fun r : ℝ => 1-r*v) = fun r => 1-v*r := by funext r; ring
  rw [hf,integral_sub (integrable_const (1:ℝ)) (S.integrable_radius.const_mul v),integral_const_mul]

/-- The derivative of the source Hamiltonian is −K; the guide action's
negative Hamiltonian contribution therefore has gain +K. The work is
absolute, not a difference-only recalibration of a reference meter. -/
theorem Profile.clock_gain {R : ℝ} (S : Profile R) (v : ℝ) :
    HasDerivAt S.clockHamiltonian (-S.lever) v ∧
      HasDerivAt (fun w => -S.clockHamiltonian w) S.lever v := by
  have hg : S.clockHamiltonian = fun w => S.energy-w*S.lever := funext S.clock_evaluation
  rw [hg]
  have h := ((hasDerivAt_id v).mul_const S.lever).const_sub S.energy
  simp only [one_mul] at h
  refine ⟨h,?_⟩
  have hEq : (fun w => -(S.energy-w*S.lever)) = fun w => w*S.lever-S.energy := by
    funext w
    ring
  rw [hEq]
  simpa only [id,one_mul] using ((hasDerivAt_id v).mul_const S.lever).sub_const S.energy

/-- The measured derivative of the lapse-integrated Hamiltonian follows
from the same source family X₀+ρe, not from a postulated −v K term in it. -/
theorem Profile.frame_clockHamiltonian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (S : Profile R) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (base axis : ℝ → E)
    (τ v nu : ℝ) (u : E) (hbase : HasDerivAt base u τ)
    (haxis : HasDerivAt axis ((-v) • u) τ) (htu : B u u = -1)
    (hν : 0 < nu) (hv : |v| < nu) (hcap : R*nu < 1) :
    (∫ r : ℝ, Real.sqrt (-(B (deriv (stripPath base axis r) τ)
          (deriv (stripPath base axis r) τ))) ∂S.measure) =
      S.energy-v*S.lever := by
  rw [← S.clock_evaluation v]
  unfold Profile.clockHamiltonian
  apply integral_congr_ae
  filter_upwards [S.radial] with r hr
  exact (strip_proper_lapse B base axis τ r v R nu u hbase haxis htu hr.1 hr.2 hν hv hcap).2

theorem Profile.distinct_radii_not_uniform (v r₁ r₂ : ℝ)
    (hv : v ≠ 0) (hr : r₁ ≠ r₂) :
    1-r₁*v ≠ 1-r₂*v := by
  intro h
  apply hr
  exact mul_right_cancel₀ hv (by linarith only [h])

/-- Opposite strip orientations reverse the signed Hamiltonian gain.
The two positive energies remain in the zero-rate Hamiltonian. -/
theorem opposite_orientations {R : ℝ} (S T : Profile R) (v : ℝ) :
    S.clockHamiltonian v+T.clockHamiltonian (-v) =
      S.energy+T.energy-v*(S.lever-T.lever) ∧
    (S.lever=T.lever → S.clockHamiltonian v+T.clockHamiltonian (-v)=S.energy+T.energy) := by
  rw [S.clock_evaluation,T.clock_evaluation]
  exact ⟨by ring,fun h => by rw [h]; ring⟩

/-- Relative opening is a different incidence from symmetric translation:
two positive readings, each sampled at half the opening, give (K₊+K₋)/2. -/
theorem two_paid_half_openings {R : ℝ} (S T : Profile R) (v : ℝ) :
    S.clockHamiltonian (v/2)+T.clockHamiltonian (v/2) =
      S.energy+T.energy-v*((S.lever+T.lever)/2) := by
  rw [S.clock_evaluation,T.clock_evaluation]
  ring

/-- A literally fresh collection pays the energy of each resolved source,
including when algebraic cancellation hides the sum of signed means. -/
theorem paid_fresh_references {A : Type*} [Fintype A] {R : ℝ}
    (meters : A → Profile R) :
    (∑ i, |(meters i).lever|) ≤ R*(∑ i, (meters i).energy) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => (meters i).lever_bound)

private theorem finite_smul_ofReal {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsFiniteMeasure μ] (q : ℝ) : IsFiniteMeasure (ENNReal.ofReal q • μ) := by
  constructor
  rw [smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top (measure_lt_top _ _)

/-- A finite measured spectrum of occupied energy contributions: q is
the nonnegative measured energy, not a frequency substituted for energy.
The mode/family attribution of a radius is part of the measured pickup. -/
def finiteSpectralPickup {N : Type*} [Fintype N] (q r : N → ℝ) (R : ℝ)
    (hr : ∀ i, r i ∈ Icc 0 R) : Profile R where
  measure := ∑ i, ENNReal.ofReal (q i) • Measure.dirac (r i)
  finite := by
    let (i : N) := finite_smul_ofReal (Measure.dirac (r i)) (q i)
    infer_instance
  radial := by
    rw [ae_finsetSum_measure_iff]
    intro i _
    apply Measure.ae_smul_measure _ (ENNReal.ofReal (q i))
    rw [ae_dirac_eq]
    exact hr i

theorem finite_spectral_pickup_moments {N : Type*} [Fintype N] (q r : N → ℝ) (R : ℝ)
    (hr : ∀ i, r i ∈ Icc 0 R) (hq : ∀ i, 0 ≤ q i) :
    (finiteSpectralPickup q r R hr).energy = ∑ i, q i ∧
    (finiteSpectralPickup q r R hr).lever = ∑ i, r i*q i := by
  change (∫ _ : ℝ, (1:ℝ) ∂(∑ i, ENNReal.ofReal (q i) • Measure.dirac (r i))) = (∑ i, q i) ∧
    (∫ y : ℝ, y ∂(∑ i, ENNReal.ofReal (q i) • Measure.dirac (r i))) = ∑ i, r i*q i
  constructor
  · rw [integral_finsetSum_measure]
    · simp [ENNReal.toReal_ofReal,hq,smul_eq_mul]
    · intro i _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · rw [integral_finsetSum_measure]
    · simp [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal,hq,smul_eq_mul,mul_comm]
    · intro i _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Model the reference strip's homogeneous density as J times actual
radial Lebesgue length. Nonhomogeneous replacements are subsequently
matched by measured first moment, not by a pointwise density claim. -/
def homogeneousStrip (r₁ r₂ J R : ℝ) (h₁ : 0 ≤ r₁) (h₂ : r₂ ≤ R) : Profile R where
  measure := ENNReal.ofReal J • volume.restrict (Ioc r₁ r₂)
  finite := finite_smul_ofReal (volume.restrict (Ioc r₁ r₂)) J
  radial := by
    apply Measure.ae_smul_measure _ (ENNReal.ofReal J)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hr
    exact ⟨h₁.trans hr.1.le,hr.2.trans h₂⟩

def annularArea (r₁ r₂ : ℝ) : ℝ := Real.pi*(r₂^2-r₁^2)

theorem homogeneous_strip_first_moment (r₁ r₂ J R : ℝ)
    (h₁ : 0 ≤ r₁) (h₂ : r₂ ≤ R) (h12 : r₁ ≤ r₂) (hJ : 0 ≤ J) :
    (homogeneousStrip r₁ r₂ J R h₁ h₂).lever = annularArea r₁ r₂*J/(2*Real.pi) := by
  unfold Profile.lever homogeneousStrip annularArea
  rw [integral_smul_measure,ENNReal.toReal_ofReal hJ,← intervalIntegral.integral_of_le h12,
    integral_id,smul_eq_mul]
  field_simp [Real.pi_ne_zero]

section Cylinder

variable {X : Type*} [MeasurableSpace X]

/-- The lateral standard uses a constant radius, but the axial energy
measure itself may be arbitrary and include finite end contributions. -/
def atUniformRadius (μ : Measure X) [IsFiniteMeasure μ] {R rho : ℝ}
    (h₀ : 0 ≤ rho) (hR : rho ≤ R) : Profile R where
  measure := μ.map (fun _ => rho)
  finite := μ.isFiniteMeasure_map _
  radial := (ae_map_iff (by fun_prop) measurableSet_Icc).mpr (Eventually.of_forall fun _ => ⟨h₀,hR⟩)

/-- Pushforward of the full measured axial Hamiltonian, not a selected
local pickup. In particular this statement still includes end energies. -/
theorem cylinder_exact_moments (μ : Measure X) [IsFiniteMeasure μ] {R rho : ℝ}
    (h₀ : 0 ≤ rho) (hR : rho ≤ R) :
    (atUniformRadius μ h₀ hR).energy = μ.real univ ∧
    (atUniformRadius μ h₀ hR).lever = rho*μ.real univ := by
  change (∫ _:ℝ, (1:ℝ) ∂μ.map (fun _ => rho)) = μ.real univ ∧
    (∫ r:ℝ, r ∂μ.map (fun _ => rho)) = rho*μ.real univ
  simp [Measure.map_const,integral_smul_measure,integral_dirac,measureReal_def,smul_eq_mul,mul_comm]

theorem cylinder_charge_from_measured_axial_energy (μ : Measure X) [IsFiniteMeasure μ]
    (M rho ell R : ℝ) (hρ : 0 < rho) (hR : rho ≤ R) (hℓ : 0 < ell) (v : ℝ) :
    let S := atUniformRadius μ hρ.le hR
    let A := 2*Real.pi*rho*ell
    let PE := M*S.lever
    PE/(2*A) = M/(4*Real.pi)*(μ.real univ/ell) ∧
      HasDerivAt (fun w => -(M*S.clockHamiltonian w)) PE v := by
  dsimp only
  constructor
  · rw [(cylinder_exact_moments μ hρ.le hR).2]
    convert uniform_calibration M rho ell (μ.real univ) Real.pi hρ.ne' hℓ.ne' Real.pi_ne_zero using 2
    ring
  · have h := (Profile.clock_gain (atUniformRadius μ hρ.le hR) v).2.const_mul M
    simpa [mul_neg] using h

/-- On a resolved finite guide, a uniform lever weights every Hamiltonian
cell by the same radius; hence the actual K commutes with Hg without
any assumption that the individual cell operators commute. -/
theorem full_guide_uniform_operator {N I : Type*} [Fintype N] [Fintype I] [DecidableEq I]
    (localEnergy : N → Matrix I I ℝ) (rho : ℝ) :
    let Hg := ∑ i, localEnergy i
    let K := ∑ i, rho • localEnergy i
    K = rho • Hg ∧ Commute Hg K := by
  dsimp only
  rw [← Finset.smul_sum]
  exact ⟨rfl,by simp only [Commute,SemiconjBy,Matrix.mul_smul,Matrix.smul_mul]⟩

end Cylinder

section Prepared

open SAQG.Full.Dynamics SAQG.Sections.Gravity
open SAQG.Foundation
universe u
variable {ι G Guide Record : Type u} [Fintype ι] [DecidableEq ι]

/-- Current energy scale used by both microscopic signed station channels
and the root face calibration. The physical guide is selected to carry
this absolute energy; generic instrument work is not identified with it. -/
def preparedGuideDensity (P : PreparedMass ι G Guide Record) : ℝ :=
  P.port.guideJ P.preparation.loads.x P.preparation.loads.a P.preparation.loads.b

theorem prepared_guide_density_nonnegative (P : PreparedMass ι G Guide Record) :
    0 ≤ preparedGuideDensity P := by
  have hx : 0 ≤ P.preparation.loads.x := by rw [P.hx]; exact mul_self_nonneg _
  have ha : 0 ≤ P.preparation.loads.a := by rw [P.ha]; exact mul_self_nonneg _
  have hb : 0 ≤ P.preparation.loads.b := by rw [P.hb]; exact mul_self_nonneg _
  unfold preparedGuideDensity SpectralPort.guideJ SpectralPort.mixedWork
  apply div_nonneg _ (by positivity)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with l hl
  have hl0 : 0 ≤ l := (show 0<l from hl).le
  let s := P.port
  change 0 ≤ Real.log (mixedRatio (s.T l) _ _ _)
  have ht : 0 ≤ s.T l := by
    rw [s.exact_positive_decomposition l hl0]
    exact Finset.sum_nonneg (fun i _ => div_nonneg (s.w_nonneg i) (by positivity))
  rw [mixedRatio_identity _ _ _ _ ht hx ha hb]
  apply Real.log_nonneg
  apply le_add_of_nonneg_right
  positivity

theorem prepared_signed_channel_real_det (P : PreparedMass ι G Guide Record)
    (c : LoadChannel) (l : ℝ) (hl : 0 ≤ l) :
    (P.channelMatrix c ^ 2+l • 1).det =
      (tensorMass P.preparation.support P.contact 0 0 0 ^ 2+l • 1).det *
        (1+channelSquaredLoad P.preparation.loads c*P.port.T l)^8 := by
  have h := original_frame_real_determinant P.preparation.support P.positive P.contact
    P.normalized P.rx (boolScalar c.A*P.ra) (boolScalar c.B*P.rb) l hl
  rw [P.load_matches c] at h
  exact h

def preparedAxialMeasure (P : PreparedMass ι G Guide Record) (ell : ℝ) : Measure ℝ :=
  ENNReal.ofReal (preparedGuideDensity P) • volume.restrict (Ioc 0 ell)

instance (P : PreparedMass ι G Guide Record) (ell : ℝ) : IsFiniteMeasure (preparedAxialMeasure P ell) := by
  exact finite_smul_ofReal (volume.restrict (Ioc 0 ell)) (preparedGuideDensity P)

theorem prepared_axial_energy (P : PreparedMass ι G Guide Record) (ell : ℝ) (hℓ : 0 ≤ ell) :
    (preparedAxialMeasure P ell).real univ = ell*preparedGuideDensity P := by
  rw [preparedAxialMeasure,measureReal_def, smul_apply,Measure.restrict_apply_univ,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (prepared_guide_density_nonnegative P)]
  simp [Real.volume_Ioc,hℓ,mul_comm]

def preparedCylinder (P : PreparedMass ι G Guide Record) (ell : ℝ) {rho R : ℝ}
    (h₀ : 0 ≤ rho) (hρ : rho ≤ R) : Profile R :=
  atUniformRadius (preparedAxialMeasure P ell) h₀ hρ

/-- The prepared first moment is derived from the actual full energy
profile. It is not inserted as the premise to registered calibration. -/
theorem prepared_cylinder_lever (P : PreparedMass ι G Guide Record) (ell : ℝ) (hℓ : 0 ≤ ell)
    {rho R : ℝ} (h₀ : 0 ≤ rho) (hR : rho ≤ R) :
    (preparedCylinder P ell h₀ hR).lever = rho*(ell*preparedGuideDensity P) := by
  rw [preparedCylinder,(cylinder_exact_moments _ h₀ hR).2,prepared_axial_energy P ell hℓ]

/-- Transfer the actual measured reference-frame charge (the derivative
of the paid, uniform-cylinder guide action) to the reference face.
Equal measured area and the authorized physical transfer are hypotheses.
Both outputs use precisely the same prepared support, signed channels,
and normalized work: neither is fed an independently chosen J. -/
theorem registered_calibration_from_occupied_source
    (P : PreparedMass ι G Guide Record) {H T : Type} [DecidableEq H]
    (mesh : Mesh (K:=ℝ) (H:=H) (T:=T)) (M ell rho R v : ℝ)
    (hρ : 0 < rho) (hR : rho ≤ R) (hℓ : 0 < ell)
    (hTransfer : mesh.charge mesh.reference =
      M*(preparedCylinder P ell hρ.le hR).lever)
    (hArea : mesh.registeredArea mesh.reference = 2*Real.pi*rho*ell) (h : H) :
    let F := mesh.charge h/(2*mesh.registeredArea h)
    let x := P.preparation.loads.x
    let a := P.preparation.loads.a
    let b := P.preparation.loads.b
    HasDerivAt (fun w => -(M*(preparedCylinder P ell hρ.le hR).clockHamiltonian w))
      (mesh.charge mesh.reference) v ∧
    F = M*preparedGuideDensity P/(4*Real.pi) ∧
      HasDerivWithinAt (pairKernelZ P.port.dynamics M x a b) F (Ioi 0) 0 := by
  constructor
  · rw [hTransfer]
    have h := (cylinder_charge_from_measured_axial_energy (preparedAxialMeasure P ell)
      M rho ell R hρ hR hℓ v).2
    exact h
  · have hq := hTransfer
    rw [prepared_cylinder_lever P ell hℓ.le hρ.le hR] at hq
    have hCharge : mesh.charge mesh.reference =
        rho*M*(ell*P.port.guideJ P.preparation.loads.x P.preparation.loads.a P.preparation.loads.b) := by
      rw [hq,preparedGuideDensity]
      ring
    exact P.registered_calibration mesh M rho ell hρ.ne' hℓ.ne' hCharge hArea h

end Prepared
end

#print axioms strip_time_tangent
#print axioms strip_proper_lapse
#print axioms Profile.lever_bound
#print axioms Profile.lever_bound_equality
#print axioms Profile.frame_clockHamiltonian
#print axioms Profile.clock_gain
#print axioms opposite_orientations
#print axioms two_paid_half_openings
#print axioms paid_fresh_references
#print axioms finite_spectral_pickup_moments
#print axioms homogeneous_strip_first_moment
#print axioms cylinder_exact_moments
#print axioms cylinder_charge_from_measured_axial_energy
#print axioms full_guide_uniform_operator
#print axioms prepared_signed_channel_real_det
#print axioms prepared_axial_energy
#print axioms prepared_cylinder_lever
#print axioms registered_calibration_from_occupied_source

end SAQG.Quantum.OccupiedStrip

