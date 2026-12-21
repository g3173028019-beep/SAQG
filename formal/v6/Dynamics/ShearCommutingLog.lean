import Dynamics.ShearCommutingTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! §15.4: the commuting control, with its actual compact load rectangle and every original
finite diagonal level; the bounded real-log remainder is not taken from the separate matched port. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped Topology Interval BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1150000

/-- Parameter integral with a fixed positive squared mass in the denominator. -/
def diagonalLogParameter (d z : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, (d+parameterFraction u*z)⁻¹

private def diagonalLogPrimitive (r u : ℝ) : ℝ :=
  (Real.log (r+(2*u-1))-Real.log (r-(2*u-1)))/r

private theorem diagonal_log_argument_pos {r u : ℝ} (hr : 1 < r) (hu : u ∈ Icc (0:ℝ) 1) :
    0 < r+(2*u-1) ∧ 0 < r-(2*u-1) :=
  ⟨by linarith [hu.1], by linarith [hu.2]⟩

private theorem diagonalLogPrimitive_deriv {r u : ℝ} (hr : 1 < r) (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivAt (diagonalLogPrimitive r) (4/((r+(2*u-1))*(r-(2*u-1)))) u := by
  have hp := diagonal_log_argument_pos hr hu
  have hs := ((hasDerivAt_id u).const_mul (2:ℝ)).sub_const 1
  have hl := (hs.const_add r).log hp.1.ne'
  have hg := (hs.const_sub r).log hp.2.ne'
  convert (hl.sub hg).div_const r using 1
  · rfl
  · simp only [id_eq,mul_one]
    field_simp [(show 0 < r by linarith).ne',hp.1.ne',hp.2.ne']
    ring

private theorem parameterFraction_nonneg_on {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ parameterFraction u :=
  mul_nonneg hu.1 (sub_nonneg.mpr hu.2)

private theorem diagonalLogParameter_integrable {d z : ℝ} (hd : 0 < d) (hz : 0 ≤ z) :
    IntervalIntegrable (fun u => (d+parameterFraction u*z)⁻¹) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  have hc : Continuous (fun u : ℝ => d+(u*(1-u))*z) := by fun_prop
  exact hc.continuousOn.inv₀ (fun u hu =>
    (add_pos_of_pos_of_nonneg hd (mul_nonneg (parameterFraction_nonneg_on hu) hz)).ne')

def diagonalLogRoot (d z : ℝ) : ℝ := Real.sqrt (1+4*d/z)

private theorem diagonalLogRoot_gt_one {d z : ℝ} (hd : 0 < d) (hz : 0 < z) :
    1 < diagonalLogRoot d z := by
  unfold diagonalLogRoot
  apply (Real.lt_sqrt zero_le_one).mpr
  have h : 0 < 4*d/z := by positivity
  linarith

/-- The exact endpoint expression. This is the logarithmic form of the
usual inverse hyperbolic tangent formula, valid for positive d and z. -/
theorem diagonal_log_parameter_exact {d z : ℝ} (hd : 0 < d) (hz : 0 < z) :
    z*diagonalLogParameter d z = 2/diagonalLogRoot d z*
      Real.log ((diagonalLogRoot d z+1)/(diagonalLogRoot d z-1)) := by
  let r := diagonalLogRoot d z
  have hr : 1 < r := diagonalLogRoot_gt_one hd hz
  have h4 : 0 < 4*d/z := by positivity
  have hsq : r^2 = 1+4*d/z := Real.sq_sqrt (by linarith)
  have hder (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (diagonalLogPrimitive r) (z*(d+parameterFraction u*z)⁻¹) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have h := diagonalLogPrimitive_deriv hr hu
    have hpos : 0 < d+parameterFraction u*z :=
      add_pos_of_pos_of_nonneg hd (mul_nonneg (parameterFraction_nonneg_on hu) hz.le)
    have hmul : (r+(2*u-1))*(r-(2*u-1)) = 4*(d+parameterFraction u*z)/z := by
      calc
        _ = r^2-(2*u-1)^2 := by ring
        _ = _ := by
          rw [hsq]
          unfold parameterFraction
          field_simp [hz.ne']
          ring
    rw [hmul] at h
    convert h using 1
    field_simp [hz.ne',hpos.ne']
  have hi := (diagonalLogParameter_integrable hd hz.le).const_mul z
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  unfold diagonalLogParameter
  rw [← intervalIntegral.integral_const_mul,hFTC]
  have he₁ : diagonalLogPrimitive r 1 = (Real.log (r+1)-Real.log (r-1))/r := by norm_num [diagonalLogPrimitive]
  have he₀ : diagonalLogPrimitive r 0 = (Real.log (r-1)-Real.log (r+1))/r := by norm_num [diagonalLogPrimitive,sub_eq_add_neg]
  rw [he₁,he₀]
  change (Real.log (r+1)-Real.log (r-1))/r -
    (Real.log (r-1)-Real.log (r+1))/r = 2/r*Real.log ((r+1)/(r-1))
  rw [Real.log_div (by linarith) (by linarith)]
  ring

private def diagonalLogRemainder (δ U : ℝ) : ℝ :=
  8*U+2*(|Real.log (1/U)|+|Real.log ((Real.sqrt (1+4*U)+1)^2/(4*δ))|)

private theorem diagonal_scalar_log_remainder {δ U d z : ℝ}
    (hδ : 0<δ) (hl : δ≤d) (hu : d≤U) (hz : 1≤z) :
    |z*diagonalLogParameter d z-2*Real.log z|≤diagonalLogRemainder δ U := by
  have hd := hδ.trans_le hl
  have hU := hd.trans_le hu
  have hz0 : 0<z := by linarith
  let r := diagonalLogRoot d z
  let R := Real.sqrt (1+4*U)
  let E := (r+1)^2/(4*d)
  have hr : 1<r := diagonalLogRoot_gt_one hd hz0
  have r0 : 0<r := by linarith
  have rr : r≤R := by
    apply Real.sqrt_le_sqrt
    have q : d/z≤U := (div_le_iff₀ hz0).2 (hu.trans (by nlinarith [mul_nonneg hU.le (sub_nonneg.2 hz)]))
    rw [mul_div_assoc]
    linarith
  have hsq : r^2=1+4*d/z := Real.sq_sqrt (by positivity)
  have hprod : (r-1)*(r+1)=4*d/z := by nlinarith
  have hE : 0<E := by dsimp only [E]; positivity
  have hc : (r+1)/(r-1)=z*E := by
    have hEeq : z/(4*d) = ((r-1)*(r+1))⁻¹ := by rw [hprod,inv_div]
    calc
      _ = ((r-1)*(r+1))⁻¹*(r+1)^2 := by
        field_simp [show r-1 ≠ 0 by linarith, show r+1 ≠ 0 by linarith]
      _ = _ := by rw [← hEeq]; unfold E; ring
  have el : 1/U≤E := by
    dsimp only [E]
    apply (div_le_div_iff₀ hU (show 0<4*d by positivity)).2
    have A : 4≤(r+1)^2 := by nlinarith
    nlinarith only [hu,mul_le_mul_of_nonneg_left A hU.le]
  have eu : E≤(R+1)^2/(4*δ) := by
    dsimp only [E]
    have A : (r+1)^2≤(R+1)^2 := by
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    exact (div_le_div_of_nonneg_right A (by positivity)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
  have eLog : |Real.log E|≤|Real.log (1/U)|+|Real.log ((R+1)^2/(4*δ))| := by
    have L := Real.log_le_log (show 0<1/U by positivity) el
    have H := Real.log_le_log hE eu
    exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log (1/U)),abs_nonneg (Real.log ((R+1)^2/(4*δ)))],
      by linarith [le_abs_self (Real.log ((R+1)^2/(4*δ))),abs_nonneg (Real.log (1/U))]⟩
  have C : 0≤2/r := by positivity
  have C' : 2/r≤2 := (div_le_iff₀ r0).2 (by linarith)
  rw [diagonal_log_parameter_exact hd hz0]
  change |2/r*Real.log ((r+1)/(r-1))-2*Real.log z|≤_
  rw [hc,Real.log_mul hz0.ne' hE.ne']
  have hfac : 2-2/r=8*d/(z*r*(r+1)) := by
    have J := hprod
    field_simp [hz0.ne'] at J
    field_simp [r0.ne',hz0.ne',show r+1≠0 by linarith]
    nlinarith only [J]
  have rlog : 0≤Real.log z := Real.log_nonneg hz
  have rlogB : Real.log z≤z := (Real.log_le_sub_one_of_pos hz0).trans (by linarith)
  have p : 0<z*r*(r+1) := by positivity
  have h1 : |(2/r-2)*Real.log z|≤8*U := by
    rw [abs_mul,abs_of_nonneg rlog,abs_of_nonpos (sub_nonpos.2 C'),neg_sub,hfac]
    have A : 8*d/(z*r*(r+1))≤8*U/z := by
      apply (div_le_div_iff₀ p hz0).2
      have J : 1≤r*(r+1) := by nlinarith
      have L : 8*d*z≤8*U*z := mul_le_mul_of_nonneg_right (by linarith) hz0.le
      have H : 8*U*z≤(8*U*z)*(r*(r+1)) :=
        le_mul_of_one_le_right (by positivity) J
      exact L.trans (H.trans_eq (by ring))
    calc
      _ ≤ 8*U/z*Real.log z := mul_le_mul_of_nonneg_right A rlog
      _ ≤ 8*U/z*z := mul_le_mul_of_nonneg_left rlogB (by positivity)
      _ = _ := div_mul_cancel₀ _ hz0.ne'
  have h2 : |(2/r)*Real.log E|≤2*(|Real.log (1/U)|+|Real.log ((R+1)^2/(4*δ))|) := by
    rw [abs_mul,abs_of_nonneg C]
    exact mul_le_mul C' eLog (abs_nonneg _) (by norm_num)
  have eq : 2/r*(Real.log z+Real.log E)-2*Real.log z=
    (2/r-2)*Real.log z+(2/r)*Real.log E := by ring
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

variable {ι : Type*} [Fintype ι]

private theorem commuting_diagonal_parameter_measured (y z : ℝ) :
    diagonalLogParameter y z=(∫ u, (y+parameterFraction u*z)⁻¹ ∂parameterMeasure) := by
  unfold diagonalLogParameter parameterMeasure
  rw [intervalIntegral.integral_of_le zero_le_one]

private theorem commuting_exposure_real_volume {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (exposureMeasure a b).real univ=a*b := by
  rw [measureReal_def,exposureMeasure,←univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul,
    Measure.restrict_apply_univ,Measure.restrict_apply_univ,Real.volume_Ioc,Real.volume_Ioc,
    sub_zero,sub_zero,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]

private theorem commuting_actual_log_readback (m : ι→ℝ) (M x a b δ z : ℝ)
    (hM : 0≤M) (hx : 0≤x) (hd : 0<δ) (hm : ∀ i,δ≤m i) (hz : 0≤z) :
    (commutingPhysicalShear m M x a b δ hM hx hd hm).response z =
      commutingCM M*∑ i,∫ q,diagonalLogParameter (commutingControlMass m x i q) z ∂exposureMeasure a b := by
  classical
  rw [commuting_physical_transfer m M x a b δ z hM hx hd hm hz]
  unfold commutingGuideF
  rw [integral_const_mul]
  congr 1
  let _ : IsFiniteMeasure (commutingSamples a b) := by
    unfold commutingSamples exposureMeasure parameterMeasure
    infer_instance
  have J (i : ι) : Integrable (fun q : CommutingSample =>
      (commutingControlMass m x i q.1+parameterFraction q.2*z)⁻¹) (commutingSamples a b) := by
    refine (integrable_const δ⁻¹).mono' (by unfold commutingControlMass parameterFraction; fun_prop) ?_
    filter_upwards [commuting_samples_ae a b] with q H
    have hf : 0≤parameterFraction q.2 := mul_nonneg H.2.2.1.le (sub_nonneg.2 H.2.2.2.le)
    have hB : δ≤commutingControlMass m x i q.1+parameterFraction q.2*z := by
      unfold commutingControlMass
      linarith [hm i,H.1.1,H.2.1.1,mul_nonneg hf hz]
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.2 (hd.trans_le hB))]
    exact inv_anti₀ hd hB
  have I (i : ι) : Integrable
      (fun u => ∫ q,(commutingControlMass m (x+parameterFraction u*z) i q)⁻¹ ∂exposureMeasure a b)
      parameterMeasure := by
    apply (J i).swap.integral_prod_left.congr
    exact Eventually.of_forall fun u => integral_congr_ae (Eventually.of_forall fun q => by
      change (commutingControlMass m x i q+parameterFraction u*z)⁻¹=(_ : ℝ)
      congr 1; unfold commutingControlMass; ring)
  rw [integral_finsetSum _ (fun i _ => I i)]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∫ u, ∫ q,(commutingControlMass m x i q+parameterFraction u*z)⁻¹ ∂exposureMeasure a b
        ∂parameterMeasure := integral_congr_ae (Eventually.of_forall fun u =>
          integral_congr_ae (Eventually.of_forall fun q => by
            congr 1; unfold commutingControlMass; ring))
    _ = ∫ q : CommutingSample,
          (commutingControlMass m x i q.1+parameterFraction q.2*z)⁻¹ ∂commutingSamples a b :=
        (integral_prod_symm _ (J i)).symm
    _ = _ := by rw [commutingSamples,integral_prod _ (J i)]
                simp_rw [commuting_diagonal_parameter_measured]

/-- Uniform eventually bounded remainder with the source coefficient and an arbitrary
positive reference scale. No fitted normalizing mass is inserted. -/
theorem actual_commuting_logarithmic_remainder (m : ι→ℝ) (M x a b δ Λ2 : ℝ)
    (hM : 0≤M) (hx : 0≤x) (hd : 0<δ) (hm : ∀ i,δ≤m i)
    (ha : 0≤a) (hb : 0≤b) (hΛ : 0<Λ2) :
    ∃ C≥0, ∀ z≥1,
      |z*(commutingPhysicalShear m M x a b δ hM hx hd hm).response z-
        2*commutingCM M*(Fintype.card ι:ℝ)*a*b*Real.log (z/Λ2)|≤C := by
  classical
  let U := δ+(∑ i, m i)+x+a+b
  let r := diagonalLogRemainder δ U
  let c := commutingCM M
  let L : ℝ := Fintype.card ι
  have M0 : 0≤c := by unfold c commutingCM; positivity
  have U0 : 0<U := by
    have H : 0≤∑ i,m i := Finset.sum_nonneg (fun i _ => hd.le.trans (hm i))
    dsimp only [U]; linarith
  have r0 : 0≤r := by unfold r diagonalLogRemainder; positivity
  refine ⟨c*L*a*b*(r+2*|Real.log Λ2|),by positivity,?_⟩
  intro z hz
  have hz0 : 0<z := by linarith
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  have H (i : ι) : ∀ᵐ q ∂exposureMeasure a b,
      |z*diagonalLogParameter (commutingControlMass m x i q) z-2*Real.log (z/Λ2)| ≤ r+2*|Real.log Λ2| := by
    filter_upwards [exposure_support_inner a b] with q HQ
    have ql : δ≤commutingControlMass m x i q := by unfold commutingControlMass; linarith [hm i,HQ.1.1,HQ.2.1]
    have iU : m i≤∑ j,m j := Finset.single_le_sum (fun j _ => hd.le.trans (hm j)) (Finset.mem_univ i)
    have qu : commutingControlMass m x i q≤U := by
      dsimp only [U,commutingControlMass]
      linarith [iU,HQ.1.2,HQ.2.2]
    have E := diagonal_scalar_log_remainder hd ql qu hz
    rw [Real.log_div hz0.ne' hΛ.ne']
    have S : z*diagonalLogParameter (commutingControlMass m x i q) z-2*(Real.log z-Real.log Λ2) =
        (z*diagonalLogParameter (commutingControlMass m x i q) z-2*Real.log z)+2*Real.log Λ2 := by ring
    rw [S]
    exact (abs_add_le _ _).trans (add_le_add E (by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]))
  let A := fun i q => z*diagonalLogParameter (commutingControlMass m x i q) z-2*Real.log (z/Λ2)
  have IA (i : ι) : Integrable (A i) (exposureMeasure a b) := by
    refine (integrable_const (r+2*|Real.log Λ2|)).mono' ?_ ?_
    · unfold A
      simp_rw [commuting_diagonal_parameter_measured]
      have G : Measurable (fun q : (ℝ×ℝ)×ℝ =>
          (commutingControlMass m x i q.1+parameterFraction q.2*z)⁻¹) := by unfold commutingControlMass parameterFraction; fun_prop
      exact ((G.stronglyMeasurable.integral_prod_right').measurable.const_mul _ |>.sub measurable_const).aestronglyMeasurable
    · simpa only [A,Real.norm_eq_abs] using H i
  have I (i : ι) : Integrable (fun q=>z*diagonalLogParameter (commutingControlMass m x i q) z) (exposureMeasure a b) := by
    apply ((IA i).add (integrable_const (2*Real.log (z/Λ2)))).congr
    exact Eventually.of_forall fun q => by
      change A i q+2*Real.log (z/Λ2)=_
      unfold A
      ring
  have AI (i : ι) : (∫ q,A i q ∂exposureMeasure a b)=
      z*(∫ q,diagonalLogParameter (commutingControlMass m x i q) z ∂exposureMeasure a b)-
        2*a*b*Real.log (z/Λ2) := by
    unfold A
    rw [integral_sub (I i) (integrable_const _),integral_const_mul,integral_const,
      commuting_exposure_real_volume ha hb,smul_eq_mul]
    ring
  have P (i : ι) : |∫ q,A i q ∂exposureMeasure a b|≤a*b*(r+2*|Real.log Λ2|) := by
    calc
      _ ≤ ∫ q, ‖A i q‖ ∂exposureMeasure a b := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ×ℝ,r+2*|Real.log Λ2| ∂exposureMeasure a b :=
        integral_mono_ae (IA i).norm (integrable_const _) (by
          filter_upwards [H i] with q Q
          change ‖A i q‖≤_
          simpa only [A,Real.norm_eq_abs] using Q)
      _ = _ := by rw [integral_const,commuting_exposure_real_volume ha hb,smul_eq_mul]
  rw [commuting_actual_log_readback _ _ _ _ _ _ _ hM hx hd hm hz0.le]
  have AA :
      z*(commutingCM M*∑ i, ∫ q, diagonalLogParameter (commutingControlMass m x i q) z ∂exposureMeasure a b)-
        2*commutingCM M*↑(Fintype.card ι)*a*b*Real.log (z/Λ2)=
      c*∑ i,∫ q,A i q ∂exposureMeasure a b := by
    simp_rw [AI]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold c
    ring
  rw [AA,abs_mul,abs_of_nonneg M0]
  have Final : |∑ i,∫ q,A i q ∂exposureMeasure a b|≤L*a*b*(r+2*|Real.log Λ2|) := by
    calc
      _ ≤ ∑ i,|∫ q,A i q ∂exposureMeasure a b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι,a*b*(r+2*|Real.log Λ2|) := Finset.sum_le_sum (fun i _ => P i)
      _ = L*a*b*(r+2*|Real.log Λ2|) := by simp only [L,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  exact (mul_le_mul_of_nonneg_left Final M0).trans_eq (by ring)

private theorem commuting_log_positive_strength (M : ℝ) (H : 0<M) : 0<commutingCM M := by
  unfold commutingCM
  positivity

/-- Divergence of the actual positive physical commuting K(z) for every
nondegenerate finite diagonal preparation. -/
theorem actual_commuting_kernel_atTop [Nonempty ι]
    (m : ι→ℝ) (M x a b δ : ℝ) (hM : 0<M) (hx : 0≤x) (hd : 0<δ) (hm : ∀ i,δ≤m i)
    (ha : 0<a) (hb : 0<b) :
    let P := commutingPhysicalShear m M x a b δ hM.le hx hd hm
    Tendsto (fun z => z*P.response z) atTop atTop := by
  let P := commutingPhysicalShear m M x a b δ hM.le hx hd hm
  let c := 2*commutingCM M*(Fintype.card ι:ℝ)*a*b
  have L : 0<(Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have C0 := commuting_log_positive_strength M hM
  have c0 : 0<c := by unfold c; positivity
  obtain ⟨C,_,J⟩ := actual_commuting_logarithmic_remainder m M x a b δ 1 hM.le hx hd hm ha.le hb.le (by norm_num)
  have H : Tendsto (fun z => z*P.response z) atTop atTop := by
    apply tendsto_atTop.2
    intro R
    filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_atTop.1 Real.tendsto_log_atTop) ((R+C)/c)] with z hz K
    have E := J z hz
    rw [div_one] at E
    change |z*P.response z-c*Real.log z|≤C at E
    have B := (div_le_iff₀ c0).1 K
    linarith [(abs_le.1 E).1]
  exact H

/-- No instantaneous compliance on the same original physical kernel. -/
theorem actual_commuting_compliance_limit_zero [Nonempty ι]
    (m : ι→ℝ) (M x a b δ : ℝ) (hM : 0<M) (hx : 0≤x) (hd : 0<δ) (hm : ∀ i,δ≤m i)
    (ha : 0<a) (hb : 0<b) :
    let P := commutingPhysicalShear m M x a b δ hM.le hx hd hm
    Tendsto (fun z => (z*P.response z)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (actual_commuting_kernel_atTop m M x a b δ hM hx hd hm ha hb)

#print axioms actual_commuting_kernel_atTop
#print axioms actual_commuting_compliance_limit_zero
#print axioms actual_commuting_logarithmic_remainder
end
end SAQG.Full.Dynamics
