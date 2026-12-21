import Dynamics.RingSeamImages
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Actual flat quartet seam with independently fixed occupation
multiplicity and common transverse support. A global minimum is
attained at finite positive circumference. No strict Hessian,
uniqueness, extra join stress, or initial-constraint dynamics is
inserted into this variational statement. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem loaded_axialSqrtMode_positive (S : SpectralPort ι)
    (x a b k δ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    0 < axialSqrtMode S x a b k := by
  have hP : ∀ᵐ t ∂ringTime, 0 < axialModeBody S x a b k t := by
    filter_upwards [ringTime_ae] with t ht
    exact mul_pos (mul_pos (Real.sqrt_pos.2 ht)
      (axialHeat_bounds S x a b δ t ha hb ht.le hg).1) (Real.exp_pos _)
  have hi : Integrable (axialModeBody S x a b k) ringTime := by
    have H := scaledGamma_integrable (3/2) δ (by norm_num) hd
    rw [show (3/2:ℝ)-1 = 1/2 by norm_num] at H
    refine (H.const_mul (a*b)).mono' ?_ ?_
    · have hm := axialHeat_measurable S x a b
      unfold axialModeBody
      fun_prop
    · filter_upwards [ringTime_ae] with t ht
      have hp := axialHeat_bounds S x a b δ t ha hb ht.le hg
      have he : Real.exp (-t*k^2) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg k))
      unfold axialModeBody
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hp.1.le)
        (Real.exp_pos _).le)]
      calc
        _ ≤ (Real.sqrt t*axialHeat S x a b t)*1 :=
          mul_le_mul_of_nonneg_left he (mul_nonneg (Real.sqrt_nonneg _) hp.1.le)
        _ = Real.sqrt t*axialHeat S x a b t := mul_one _
        _ ≤ Real.sqrt t*((a*b)*Real.exp (-δ*t)) :=
          mul_le_mul_of_nonneg_left hp.2 (Real.sqrt_nonneg _)
        _ = _ := by
          change Real.sqrt t*((a*b)*Real.exp (-δ*t)) =
            (a*b)*(t^(1/2:ℝ)*Real.exp (-(δ*t)))
          rw [Real.sqrt_eq_rpow,neg_mul]
          ring
  have hS : Function.support (axialModeBody S x a b k) =ᵐ[ringTime] univ := by
    filter_upwards [hP] with t ht
    simp [Function.mem_support,ht.ne']
  rw [axialSqrtMode_heat S x a b k δ hx ha.le hb.le hg]
  apply mul_pos (by positivity)
  apply (integral_pos_iff_support_of_nonneg_ae (hP.mono (fun _ h => h.le)) hi).2
  rw [measure_congr hS,ringTime,Measure.restrict_apply_univ,Real.volume_Ioi]
  simp

/-- The short-side obstruction follows directly from the actual
periodic zero momentum mode and nonnegative antiperiodic modes. -/
theorem loaded_seam_short_lower_bound (S : SpectralPort ι)
    (x a b δ l : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hl : 0 < l) :
    let P := loadedAxialHeat S x a b δ ha hb hd hg
    axialSqrtMode S x a b 0/(4*l) ≤ seamMeanDensity P l := by
  intro P
  have H := periodic_loaded_square_root_hasSum S x a b δ l hx ha hb hd hg hl
  have Hπ := antiperiodic_loaded_square_root_hasSum S x a b δ l hx ha hb hd hg hl
  have hp : 0 ≤ ringImageEnergy P Real.pi l := by
    rw [← Hπ.tsum_eq]
    exact tsum_nonneg (fun n => mul_nonneg (inv_nonneg.2 hl.le)
      (loaded_axialSqrtMode_positive S x a b _ δ hx ha hb hd hg).le)
  have hzero := H.summable.le_tsum (0:ℤ) (fun n _ => mul_nonneg (inv_nonneg.2 hl.le)
    (loaded_axialSqrtMode_positive S x a b _ δ hx ha hb hd hg).le)
  rw [H.tsum_eq] at hzero
  have hmomentum : periodicAxialMomentum l 0 = 0 := by simp [periodicAxialMomentum]
  rw [hmomentum] at hzero
  unfold seamMeanDensity
  rw [show axialSqrtMode S x a b 0/(4*l) = (l⁻¹*axialSqrtMode S x a b 0)/4 by ring]
  linarith

theorem seamMeanDensity_hasDeriv (P : PositiveRingHeat) (l : ℝ) (hl : 0 < l) :
    HasDerivAt (seamMeanDensity P)
      ((deriv (ringImageEnergy P 0) l+3*deriv (ringImageEnergy P Real.pi) l)/4) l := by
  have h0 := (ringImageEnergy_hasDeriv P 0 l hl).differentiableAt.hasDerivAt
  have hπ := (ringImageEnergy_hasDeriv P Real.pi l hl).differentiableAt.hasDerivAt
  change HasDerivAt (fun r => (ringImageEnergy P 0 r+3*ringImageEnergy P Real.pi r)/4) _ l
  exact (h0.add (hπ.const_mul 3)).div_const 4

def seamAxialTension (P : PositiveRingHeat) (l : ℝ) : ℝ :=
  deriv (fun r => r*seamMeanDensity P r) l

theorem seamAxialTension_weighted (P : PositiveRingHeat) (l : ℝ) (hl : 0 < l) :
    seamAxialTension P l = (ringAxialTension P 0 l+3*ringAxialTension P Real.pi l)/4 := by
  let J₀ := ringImageEnergy P 0
  let Jπ := ringImageEnergy P Real.pi
  let d₀ := deriv J₀ l
  let dπ := deriv Jπ l
  have hJ₀ : HasDerivAt J₀ d₀ l :=
    (ringImageEnergy_hasDeriv P 0 l hl).differentiableAt.hasDerivAt
  have hJπ : HasDerivAt Jπ dπ l :=
    (ringImageEnergy_hasDeriv P Real.pi l hl).differentiableAt.hasDerivAt
  have h0 : HasDerivAt (fun r => r*J₀ r) (J₀ l+l*d₀) l := by
    simpa only [id_eq,one_mul,Pi.mul_def] using (hasDerivAt_id l).mul hJ₀
  have hπ : HasDerivAt (fun r => r*Jπ r) (Jπ l+l*dπ) l := by
    simpa only [id_eq,one_mul,Pi.mul_def] using (hasDerivAt_id l).mul hJπ
  have hM := (hasDerivAt_id l).mul (seamMeanDensity_hasDeriv P l hl)
  unfold seamAxialTension ringAxialTension
  change deriv (id * seamMeanDensity P) l =
    (deriv (fun r => r*J₀ r) l+3*deriv (fun r => r*Jπ r) l)/4
  rw [hM.deriv,h0.deriv,hπ.deriv]
  simp only [id_eq,one_mul]
  change seamMeanDensity P l + l*((d₀+3*dπ)/4) = _
  unfold seamMeanDensity J₀ Jπ
  ring

/-- Existence, not uniqueness or a strict-curvature claim. The
strict below-asymptote point is derived from the exponential
doubling estimate on the identical measured massive support. -/
theorem loaded_seam_global_minimum (S : SpectralPort ι)
    (x a b δ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    let P := loadedAxialHeat S x a b δ ha hb hd hg
    ∃ l₀ > 0, (∀ l > 0, seamMeanDensity P l₀ ≤ seamMeanDensity P l) ∧
      seamMeanDensity P l₀ < infiniteRingDensity P ∧
      seamMeanDensity P l₀ = seamAxialTension P l₀ := by
  intro P
  let L := Real.log 6/Real.sqrt δ+1
  have hL' : Real.log 6 / Real.sqrt δ < L := by unfold L; linarith
  have hL : 0 < L := by
    have hlog : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    unfold L
    positivity
  have hbelow : seamMeanDensity P L < infiniteRingDensity P :=
    loaded_seam_below_infinite S x a b δ L ha hb hd hg hL hL'
  let J0 := axialSqrtMode S x a b 0
  let B := |seamMeanDensity P L|+1
  let e := min L (J0/(4*B))
  have hJ : 0 < J0 := loaded_axialSqrtMode_positive S x a b 0 δ hx ha hb hd hg
  have hB : 0 < B := by unfold B; positivity
  have he : 0 < e := lt_min hL (by positivity)
  have heL : e ≤ L := min_le_left _ _
  have hShort (l : ℝ) (hl : 0 < l) (hle : l < e) :
      seamMeanDensity P L < seamMeanDensity P l := by
    have hlB := (lt_div_iff₀ (show 0 < 4*B by positivity)).1 (hle.trans_le (min_le_right _ _))
    have H : B < J0/(4*l) := (lt_div_iff₀ (show 0 < 4*l by positivity)).2 (by nlinarith)
    have hB' : seamMeanDensity P L < B := by unfold B; linarith [le_abs_self (seamMeanDensity P L)]
    exact hB'.trans_le (H.le.trans (loaded_seam_short_lower_bound S x a b δ l hx ha hb hd hg hl))
  have hTail : ∀ᶠ l in atTop, seamMeanDensity P L < seamMeanDensity P l :=
    (seamMeanDensity_atTop P).eventually (lt_mem_nhds hbelow)
  obtain ⟨R',hR'⟩ := eventually_atTop.1 hTail
  let R := max L R'
  have hLR : L ≤ R := le_max_left _ _
  have hCont : ContinuousOn (seamMeanDensity P) (Icc e R) := by
    intro l hl
    exact (seamMeanDensity_hasDeriv P l (he.trans_le hl.1)).continuousAt.continuousWithinAt
  obtain ⟨l₀,hl₀,hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨L,⟨heL,hLR⟩⟩ hCont
  have hl₀' : 0 < l₀ := he.trans_le hl₀.1
  have hAtL : seamMeanDensity P l₀ ≤ seamMeanDensity P L := hmin ⟨heL,hLR⟩
  have hglobal (l : ℝ) (hl : 0 < l) : seamMeanDensity P l₀ ≤ seamMeanDensity P l := by
    by_cases E : l < e
    · exact hAtL.trans (hShort l hl E).le
    by_cases Rb : l ≤ R
    · exact hmin ⟨le_of_not_gt E,Rb⟩
    exact hAtL.trans (hR' l ((le_max_right _ _).trans (le_of_not_ge Rb))).le
  have hloc : IsLocalMin (seamMeanDensity P) l₀ := by
    change ∀ᶠ l in 𝓝 l₀, seamMeanDensity P l₀ ≤ seamMeanDensity P l
    filter_upwards [Ioi_mem_nhds hl₀'] with l hl
    exact hglobal l hl
  have hzero : deriv (seamMeanDensity P) l₀ = 0 := hloc.deriv_eq_zero
  have hD : HasDerivAt (seamMeanDensity P) (deriv (seamMeanDensity P) l₀) l₀ :=
    (seamMeanDensity_hasDeriv P l₀ hl₀').differentiableAt.hasDerivAt
  refine ⟨l₀,hl₀',hglobal,hAtL.trans_lt hbelow,?_⟩
  unfold seamAxialTension
  change seamMeanDensity P l₀ = deriv (id * seamMeanDensity P) l₀
  rw [((hasDerivAt_id l₀).mul hD).deriv,hzero,mul_zero,add_zero,one_mul]

def fixedSeamPotential (P : PositiveRingHeat) (N F l : ℝ) : ℝ :=
  l*(N*seamMeanDensity P l-8*Real.pi*F)

/-- Hardware assumptions are exactly the independent fixed N=2M,
fixed normal charge per area 2F, and no additional length-dependent
actuator or join energy of the flat quartet model. Substituting the
calibration F(l) before varying would be a different prescription. -/
theorem fixedSeamPotential_minimum (P : PositiveRingHeat) (M l₀ : ℝ)
    (hM : 0 ≤ M) (hl₀ : 0 < l₀)
    (hmin : ∀ l > 0, seamMeanDensity P l₀ ≤ seamMeanDensity P l) :
    let F := M*seamMeanDensity P l₀/(4*Real.pi)
    fixedSeamPotential P (2*M) F l₀ = 0 ∧
      (∀ l > 0, 0 ≤ fixedSeamPotential P (2*M) F l) ∧
      deriv (fixedSeamPotential P (2*M) F) l₀ = 0 := by
  intro F
  have H (l : ℝ) : fixedSeamPotential P (2*M) F l =
      l*(2*M*(seamMeanDensity P l-seamMeanDensity P l₀)) := by
    unfold fixedSeamPotential F
    field_simp [Real.pi_ne_zero]
    ring
  have h0 : fixedSeamPotential P (2*M) F l₀ = 0 := by rw [H,sub_self,mul_zero,mul_zero]
  have hpos (l : ℝ) (hl : 0 < l) : 0 ≤ fixedSeamPotential P (2*M) F l := by
    rw [H]
    exact mul_nonneg hl.le (mul_nonneg (by positivity) (sub_nonneg.2 (hmin l hl)))
  refine ⟨h0,hpos,?_⟩
  have hloc : IsLocalMin (fixedSeamPotential P (2*M) F) l₀ := by
    change ∀ᶠ l in 𝓝 l₀, fixedSeamPotential P (2*M) F l₀ ≤ fixedSeamPotential P (2*M) F l
    filter_upwards [Ioi_mem_nhds hl₀] with l hl
    rw [h0]
    exact hpos l hl
  exact hloc.deriv_eq_zero

theorem varyingMatchedF_potential_flat (P : PositiveRingHeat) (M l : ℝ) :
    fixedSeamPotential P (2*M) (M*seamMeanDensity P l/(4*Real.pi)) l = 0 := by
  unfold fixedSeamPotential
  field_simp [Real.pi_ne_zero]
  ring

/-- One actual selected length and its fixed-F mechanical readout.
For positive occupation count and no additional hardware energy,
every positive length has potential at least that at the selected
length. This does not assert a strict minimum, uniqueness, or a
viable perturbation after gravitational constraints. -/
theorem loaded_seam_selected_fixedF (S : SpectralPort ι)
    (M x a b δ : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    let P := loadedAxialHeat S x a b δ ha hb hd hg
    ∃ l₀ > 0, let F := M*seamMeanDensity P l₀/(4*Real.pi)
      seamMeanDensity P l₀ < infiniteRingDensity P ∧
      seamMeanDensity P l₀ = seamAxialTension P l₀ ∧
      fixedSeamPotential P (2*M) F l₀ = 0 ∧
      (∀ l > 0, 0 ≤ fixedSeamPotential P (2*M) F l) ∧
      deriv (fixedSeamPotential P (2*M) F) l₀ = 0 := by
  intro P
  obtain ⟨l₀,hl₀,H,hbelow,ht⟩ := loaded_seam_global_minimum S x a b δ hx ha hb hd hg
  exact ⟨l₀,hl₀,hbelow,ht,fixedSeamPotential_minimum P M l₀ hM.le hl₀ H⟩

#print axioms loaded_seam_global_minimum
#print axioms loaded_seam_selected_fixedF
#print axioms fixedSeamPotential_minimum
#print axioms varyingMatchedF_potential_flat
end SAQG.Full.Dynamics
