import Dynamics.RingSeamNullWindowSum

/-! The same thermal distance controls original static density and the
slope discrepancy. This is density itself, not the log-radius Hessian. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
namespace SAQG.Full.Dynamics
set_option maxHeartbeats 1000000

private theorem seam_weight_bound (w : ℤ) : ‖seamWindingWeight w‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_le]
  unfold seamWindingWeight
  obtain ⟨h₁,h₂⟩ := abs_le.mp (Real.abs_cos_le_one ((w:ℝ)*Real.pi))
  exact ⟨by linarith,by linarith⟩

theorem seamMeanDensity_perturbation (P Q : PositiveRingHeat) (δ ε L l : ℝ)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hL : 0 < L) (hl : L/2 < l)
    (hPQ : seamHeatDistanceBound P Q (δ/2) ε) :
    ‖seamMeanDensity P l-seamMeanDensity Q l‖ ≤ ε*ringNullWindowConstant δ L hδ := by
  let T := pointRingHeat (δ/2) (δ/2) (by positivity) le_rfl
  have hl' : 0 < l := by linarith
  let F := fun (P' : PositiveRingHeat) (w : ℤ) => seamWindingWeight w*ringImage P' w l
  let D := fun w : ℤ => F P w-F Q w
  let C := ε*(4/δ)
  have hW := (windingEnvelope_summable T L hL).mul_left C
  have hF (P' : PositiveRingHeat) : Summable (F P') := by
    refine ((windingEnvelope_summable P' l hl').mul_left (2*P'.amplitude/P'.gap)).of_norm_bounded ?_
    intro w
    unfold F
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (seam_weight_bound w)).trans
      (ringImage_norm_le P' w l l hl' (by linarith)))
  have hB (w : ℤ) : ‖ringImage P w l-ringImage Q w l‖ ≤ C*windingEnvelope T L w := by
    let G := fun t => ringImageBody P w l t-ringImageBody Q w l t
    have hI : Integrable G ringTime :=
      (ringImageBody_integrable P w l hl').sub (ringImageBody_integrable Q w l hl')
    unfold ringImage
    rw [← integral_sub (ringImageBody_integrable P w l hl') (ringImageBody_integrable Q w l hl')]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ t, ε*(ringHeatEnvelope T t*windingEnvelope T L w) ∂ringTime := by
        refine integral_mono_ae hI.norm (((ringHeatEnvelope_int T).mul_const _).const_mul ε) ?_
        filter_upwards [ringTime_ae] with t ht
        have H := mul_le_mul_of_nonneg_right (hPQ t ht) (Real.exp_pos (-ringRadius w l t)).le
        have H' := (mul_le_mul_of_nonneg_left (ringImageBody_bound T w L l t ht hL hl) hε)
        have Ha : ‖G t‖ ≤ ε*‖ringImageBody T w l t‖ := by
          unfold G ringImageBody T pointRingHeat
          dsimp only
          rw [← sub_mul,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
          exact H.trans_eq (by ring)
        exact Ha.trans H'
      _ = _ := by
        rw [integral_const_mul,integral_mul_const,ringHeatEnvelope_integral]
        unfold T pointRingHeat C
        dsimp only
        rw [show 2*(1:ℝ)/(δ/2)=4/δ by field_simp; norm_num]
        ring
  have hD (w : ℤ) : ‖D w‖ ≤ C*windingEnvelope T L w := by
    unfold D F
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (seam_weight_bound w)).trans (hB w)
  have hN : Summable (fun w => ‖D w‖) := hW.of_norm_bounded (by simpa only [norm_norm] using hD)
  have HA := (norm_tsum_le_tsum_norm hN).trans (hN.tsum_le_tsum hD hW)
  rw [tsum_mul_left] at HA
  rw [seamMeanDensity_images P l hl',seamMeanDensity_images Q l hl',← mul_sub]
  change ‖(8*Real.pi)⁻¹*((∑' w, F P w)-(∑' w, F Q w))‖ ≤ _
  rw [← (hF P).tsum_sub (hF Q),norm_mul,Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (8*Real.pi)⁻¹*(C*∑' w, windingEnvelope T L w) :=
      mul_le_mul_of_nonneg_left HA (by positivity)
    _ = _ := by unfold T C ringNullWindowConstant; ring

def ringInfiniteWindowConstant (δ : ℝ) : ℝ := (8*Real.pi)⁻¹*(2/δ)

theorem infiniteRingDensity_perturbation (P Q : PositiveRingHeat) (δ ε : ℝ)
    (hδ : 0 < δ) (hPQ : seamHeatDistanceBound P Q (δ/2) ε) :
    ‖infiniteRingDensity P-infiniteRingDensity Q‖ ≤ ε*ringInfiniteWindowConstant δ := by
  have hI (A : PositiveRingHeat) : Integrable A.H ringTime := by
    apply (ringHeatEnvelope_int A).mono' A.measurable.aestronglyMeasurable
    filter_upwards [ringTime_ae] with t ht
    obtain ⟨hpos,hb⟩ := A.bounds t ht
    rw [Real.norm_of_nonneg hpos.le]
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
      nlinarith [mul_nonneg A.gap_pos.le ht.le])) A.amplitude_pos.le)
  have hE : Integrable (fun t : ℝ => Real.exp (-(δ/2)*t)) ringTime :=
    integrableOn_exp_mul_Ioi (a := -(δ/2)) (by linarith) 0
  have H : ‖∫ t, P.H t-Q.H t ∂ringTime‖ ≤ ε*(2/δ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ t, ε*Real.exp (-(δ/2)*t) ∂ringTime :=
        integral_mono_ae ((hI P).sub (hI Q)).norm (hE.const_mul ε)
          (ringTime_ae.mono hPQ)
      _ = _ := by
        unfold ringTime
        rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -(δ/2) < 0)]
        simp only [mul_zero,Real.exp_zero]
        congr 1
        field_simp
  unfold infiniteRingDensity ringInfiniteWindowConstant
  rw [← mul_sub,← integral_sub (hI P) (hI Q),norm_mul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring)

theorem seamAxialTension_eq_of_log_stationary (P : PositiveRingHeat) (u : ℝ)
    (hstat : deriv (seamLogDensity P 1) u = 0) :
    seamAxialTension P (Real.exp u) = seamMeanDensity P (Real.exp u) := by
  let l := Real.exp u
  have hl : 0 < l := Real.exp_pos _
  let d := deriv (seamMeanDensity P) l
  have hD : HasDerivAt (seamMeanDensity P) d l :=
    (seamMeanDensity_hasDeriv P l hl).differentiableAt.hasDerivAt
  have hD' : HasDerivAt (seamMeanDensity P) d (Real.exp u) := hD
  have H : HasDerivAt (seamMeanDensity P ∘ Real.exp) (d*Real.exp u) u :=
    HasDerivAt.comp u hD' (Real.hasDerivAt_exp u)
  change HasDerivAt (fun z : ℝ => seamMeanDensity P (Real.exp z)) (d*l) u at H
  have heq : (fun z : ℝ => seamMeanDensity P (Real.exp z)) = seamLogDensity P 1 := by
    funext z
    unfold seamLogDensity seamLogLength
    rw [one_mul]
  rw [heq] at H
  have hz : d=0 := (mul_eq_zero.1 (H.deriv.symm.trans hstat)).resolve_right hl.ne'
  rw [hz] at hD
  have HA : HasDerivAt (fun z : ℝ => z*seamMeanDensity P z)
      (1*seamMeanDensity P l+l*0) l := (hasDerivAt_id l).mul hD
  change deriv (fun z : ℝ => z*seamMeanDensity P z) l = seamMeanDensity P l
  rw [HA.deriv]
  ring

#print axioms seamMeanDensity_perturbation
#print axioms infiniteRingDensity_perturbation
#print axioms seamAxialTension_eq_of_log_stationary
end SAQG.Full.Dynamics
