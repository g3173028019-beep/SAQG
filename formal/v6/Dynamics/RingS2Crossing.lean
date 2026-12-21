import Dynamics.RingS2LogConcavity
import Dynamics.RingS2PressureBridge
import Dynamics.RingWeakSign

/-! The exact weak single-level seam has one stationary circle and
strictly positive log curvature there. This proves a nondegenerate
base case, not uniqueness for general loaded spectra. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SAQG.Full.Dynamics.RingS2
set_option maxHeartbeats 800000

theorem ratio_log_crossing :
    ∃! v : ℝ, ratio (Real.exp v) = 1/12 := by
  let R := fun v => ratio (Real.exp v)
  have hanti : StrictAnti R := strictAnti_of_deriv_neg (fun v => by
    obtain ⟨d,hd,H⟩ := ratio_log_hasDeriv_strict v
    rw [show deriv R v = d from H.deriv]
    exact hd)
  let P := kineticPairHeat 1 one_pos
  obtain ⟨l₀,hl₀,hmin,_⟩ := weakQuartet_global_minimum 1 one_pos
  let u₀ := Real.log l₀
  have hexp : Real.exp u₀ = l₀ := Real.exp_log hl₀
  have hloc : IsLocalMin (seamLogDensity P 1) u₀ := by
    exact Eventually.of_forall (fun u => by
      unfold seamLogDensity seamLogLength
      rw [one_mul,one_mul,hexp]
      exact hmin _ (Real.exp_pos _))
  have hh := (weak_seam_log_derivative_S2 1 1 u₀ one_pos one_pos).deriv
  rw [show kineticPairHeat 1 one_pos = P by rfl,hloc.deriv_eq_zero] at hh
  simp only [seamLogLength,one_mul,hexp] at hh
  have hh' : S2 l₀-12*S2 (2*l₀) = 0 := (mul_eq_zero.1 hh.symm).resolve_left
    (div_ne_zero (pow_ne_zero _ hl₀.ne') (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have he : R u₀ = 1/12 := by
    unfold R ratio
    rw [hexp]
    apply (div_eq_iff (S2_pos l₀ hl₀).ne').2
    linarith
  exact ⟨u₀,he,fun u hu => hanti.injective (hu.trans he.symm)⟩

theorem weak_seam_nondegenerate_strict_minimum (m : ℝ) (hm : 0 < m) :
    let D := seamLogDensity (kineticPairHeat m hm) 1
    ∃ u₀ : ℝ, deriv D u₀ = 0 ∧ 0 < deriv (deriv D) u₀ ∧
      ∀ u ≠ u₀, D u₀ < D u := by
  intro D
  obtain ⟨v,hv,-⟩ := ratio_log_crossing
  let u₀ := v-Real.log m
  let P := fun u => (Real.exp u)^2/(8*Real.pi)*S2 (m*Real.exp u)
  let R := fun u => ratio (m*Real.exp u)
  have hE (u : ℝ) : m*Real.exp u = Real.exp (u+Real.log m) := by
    rw [Real.exp_add,Real.exp_log hm,mul_comm]
  have hR0 : R u₀=1/12 := by unfold R u₀; rwa [hE,sub_add_cancel]
  have hRh (u : ℝ) : ∃ d < 0, HasDerivAt R d u := by
    obtain ⟨d,hd,H⟩ := ratio_log_hasDeriv_strict (u+Real.log m)
    have H' := H.comp u ((hasDerivAt_id u).add_const (Real.log m))
    refine ⟨d,hd,?_⟩
    simpa only [R,hE,Function.comp_def,id_eq,mul_one] using H'
  have hRanti : StrictAnti R := strictAnti_of_deriv_neg (fun u => by
    obtain ⟨d,hd,H⟩ := hRh u
    rw [H.deriv]
    exact hd)
  have hPpos (u : ℝ) : 0 < P u := by
    unfold P
    positivity [S2_pos (m*Real.exp u) (by positivity), Real.pi_pos]
  have hD (u : ℝ) : HasDerivAt D (P u*(1-12*R u)) u := by
    have H' := weak_seam_log_derivative_S2 m 1 u hm one_pos
    change HasDerivAt D _ u at H'
    convert H' using 1
    let r := m*Real.exp u
    have hq : S2 r ≠ 0 := (S2_pos r (mul_pos hm (Real.exp_pos u))).ne'
    have hCore : S2 r*(1-12*(S2 (2*r)/S2 r)) = S2 r-12*S2 (2*r) := by
      field_simp [hq] <;> ring
    simp only [P,R,ratio,seamLogLength,one_mul]
    rw [mul_assoc,show S2 (m*Real.exp u)*(1-12*(S2 (2*(m*Real.exp u))/S2 (m*Real.exp u))) =
      S2 (m*Real.exp u)-12*S2 (2*(m*Real.exp u)) from hCore]
  have hZero : deriv D u₀ = 0 := by rw [(hD u₀).deriv,hR0]; ring
  have hcD : Continuous D := continuous_iff_continuousAt.2 fun u => (hD u).continuousAt
  have hmUp : StrictMonoOn D (Ici u₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) hcD.continuousOn ?_
    intro u hu
    rw [interior_Ici] at hu
    rw [(hD u).deriv]
    have hh : R u < R u₀ := hRanti (show u₀ < u from hu)
    rw [hR0] at hh
    exact mul_pos (hPpos u) (by linarith only [hh])
  have hmDown : StrictAntiOn D (Iic u₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic _) hcD.continuousOn ?_
    intro u hu
    rw [interior_Iic] at hu
    rw [(hD u).deriv]
    have hh : R u₀ < R u := hRanti (show u < u₀ from hu)
    rw [hR0] at hh
    exact mul_neg_of_pos_of_neg (hPpos u) (by linarith only [hh])
  refine ⟨u₀,hZero,?_,?_⟩
  · obtain ⟨d,hd,Hd⟩ := hRh u₀
    have hP : DifferentiableAt ℝ P u₀ := by
      have ha : DifferentiableAt ℝ (fun u => Real.exp u^2/(8*Real.pi)) u₀ :=
        (((Real.hasDerivAt_exp u₀).pow 2).div_const _).differentiableAt
      have hb : DifferentiableAt ℝ (fun u => S2 (m*Real.exp u)) u₀ := by
        rw [show (fun u => S2 (m*Real.exp u)) = (fun u => (1/2)*Z (u+Real.log m)) from
          funext fun u => by rw [hE,Z_S2]]
        have H := ((Z_hasDeriv (u₀+Real.log m)).comp u₀
          ((hasDerivAt_id u₀).add_const (Real.log m))).const_mul (1/2:ℝ)
        exact H.differentiableAt
      exact ha.mul hb
    have H' := hP.hasDerivAt.mul (((Hd.const_mul 12).neg).const_add 1)
    have hEq : deriv D = (fun u => P u*(1-12*R u)) := funext fun u => (hD u).deriv
    have hCurv : HasDerivAt (deriv D) (-12*d*P u₀) u₀ := by
      rw [hEq]
      convert H' using 1
      change -12*d*P u₀ = deriv P u₀*(1-12*R u₀)+P u₀*(-(12*d))
      rw [hR0]
      ring
    rw [hCurv.deriv]
    exact mul_pos (by linarith) (hPpos _)
  · intro u hu
    rcases lt_or_gt_of_ne hu with hu' | hu'
    · exact hmDown hu'.le (show u₀ ∈ Iic u₀ from (le_rfl : u₀ ≤ u₀)) hu'
    · exact hmUp (show u₀ ∈ Ici u₀ from (le_rfl : u₀ ≤ u₀)) hu'.le hu'

#print axioms ratio_log_crossing
#print axioms weak_seam_nondegenerate_strict_minimum
end SAQG.Full.Dynamics.RingS2
