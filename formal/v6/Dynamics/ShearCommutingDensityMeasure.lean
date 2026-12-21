import Dynamics.ShearCommutingDensity

/-! Actual positive diagonal pole pushforward, reconstructed as one Lebesgue
density. The evaluator in ShearCommutingDensity is on the same equal-leg
Källén pair, and there is no point mass at the pair threshold. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 700000

def commutingPairDensity (M y s : ℝ) : ℝ≥0∞ :=
  if 4*y<s then 2*oneBranchPairDensity (Real.sqrt y) (Real.sqrt y) (commutingCM M) s else 0

private theorem commuting_pair_density_measurable (M : ℝ) :
    Measurable (fun q : ℝ×ℝ => commutingPairDensity M q.1 q.2) := by
  unfold commutingPairDensity oneBranchPairDensity pairDiscriminant
  apply Measurable.ite
  · exact measurableSet_lt (by fun_prop) measurable_snd
  · fun_prop
  · exact measurable_const

private theorem commuting_parameter_same_legs (y : ℝ) (Y : 0<y) (u : ℝ) :
    pairParameter (Real.sqrt y) (Real.sqrt y) u=y := by
  unfold pairParameter mix
  rw [Real.sq_sqrt Y.le]
  ring

private theorem commuting_fixed_pair_density (M y : ℝ) (Y : 0<y)
    (g : ℝ→ℝ≥0∞) (hG : Measurable g) :
    (∫⁻ u, ENNReal.ofReal (commutingCM M/y)*g (y/parameterFraction u) ∂parameterMeasure) =
      ∫⁻ s,commutingPairDensity M y s*g s := by
  let m := Real.sqrt y
  let W := commutingCM M
  have hm : 0<m := Real.sqrt_pos.2 Y
  have p (u : ℝ) : pairPole m m u=y/parameterFraction u := by
    unfold pairPole
    rw [commuting_parameter_same_legs y Y]
  have d (u : ℝ) : pairWeightDensity m m W u = ENNReal.ofReal (W/y) := by
    unfold pairWeightDensity
    rw [commuting_parameter_same_legs y Y]
  calc
    _ = ∫⁻ s,g s ∂pairSpectrumMeasure m m W := by
      have hG' : Measurable (fun u=>g (pairPole m m u)) := hG.comp (pair_pole_measurable m m)
      rw [pairSpectrumMeasure,pairParameterMass,lintegral_map hG (pair_pole_measurable m m),
        lintegral_withDensity_eq_lintegral_mul _ (pair_density_measurable m m W) hG']
      apply lintegral_congr
      intro u
      change ENNReal.ofReal (W/y)*g (y/parameterFraction u)=pairWeightDensity m m W u*g (pairPole m m u)
      rw [p,d]
    _ = _ := by
      have hD : Measurable (fun s=>2*oneBranchPairDensity m m W s) :=
        measurable_const.mul (one_branch_pair_density_measurable m m W)
      rw [pair_spectrum_density m m W hm hm,
        lintegral_withDensity_eq_lintegral_mul _ hD hG,←lintegral_indicator measurableSet_Ioi]
      have e : (m+m)^2=4*y := by dsimp only [m]; nlinarith [Real.sq_sqrt Y.le]
      rw [e]
      apply lintegral_congr
      intro s
      by_cases H : 4*y<s <;> simp [commutingPairDensity,H,m,W]

theorem commuting_pair_density_literal_rho (M y s : ℝ) (M0 : 0≤M) (Y : 0<y) :
    2*Real.pi*s^2*(commutingPairDensity M y s).toReal =
      (M/(8*Real.pi))*commutingDensityElement s y := by
  unfold commutingPairDensity commutingDensityElement
  by_cases H : 4*y<s
  · rw [ite_eq_left H,ite_eq_left H]
    let m := Real.sqrt y
    have hm : 0<m := Real.sqrt_pos.2 Y
    have s0 : 0<s := by linarith
    have hM : 0≤commutingCM M := by unfold commutingCM; positivity
    have E : (m+m)^2=4*y := by dsimp only [m]; nlinarith [Real.sq_sqrt Y.le]
    have T : (m+m)^2<s := by rw [E]; exact H
    rw [clamped_pair_density _ _ _ _ hm hm hM T]
    unfold pairDiscriminant
    rw [E,sub_self,zero_pow (by decide : (2:ℕ)≠0),sub_zero]
    have R : (s-4*y)*s=s^2*(1-4*y/s) := by field_simp [s0.ne']
    rw [R,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq s0.le,commutingCM]
    have L : 0<Real.sqrt (1-4*y/s) := by
      apply Real.sqrt_pos.2
      have K : 4*y/s<1 := (div_lt_one s0).2 H
      linarith
    field_simp [s0.ne',Real.pi_ne_zero,L.ne']
    ring
  · simp [H]

variable {ι : Type*} [Fintype ι]

def actualCommutingDensity (m : ι→ℝ) (M x a b : ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∑ i, ∫⁻ q,commutingPairDensity M (commutingControlMass m x i q) s ∂exposureMeasure a b

omit [Fintype ι] in
private theorem commuting_pair_load_measurable (m : ι→ℝ) (M x : ℝ) (i : ι) :
    Measurable (fun p : (ℝ×ℝ)×ℝ => commutingPairDensity M (commutingControlMass m x i p.1) p.2) := by
  have M' : Measurable (fun p : (ℝ×ℝ)×ℝ => (commutingControlMass m x i p.1,p.2)) := by
    unfold commutingControlMass
    fun_prop
  exact (commuting_pair_density_measurable M).comp M' 

omit [Fintype ι] in
private theorem commuting_integral_exact_density (m : ι→ℝ) (M x a b δ : ℝ) (i : ι)
    (X : 0≤x) (D : 0<δ) (MI : δ≤m i) (g : ℝ→ℝ≥0∞) (G : Measurable g) :
    (∫⁻ s,g s ∂commutingSingleMeasure m M x a b i) =
      ∫⁻ s,(∫⁻ q, commutingPairDensity M (commutingControlMass m x i q) s ∂exposureMeasure a b)*g s := by
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  let _ : IsFiniteMeasure parameterMeasure := by unfold parameterMeasure; infer_instance
  have P : Measurable (commutingShelledPole m x i) := by
    unfold commutingShelledPole commutingControlMass parameterFraction; fun_prop
  have W : Measurable (commutingSampleDensity m M x i) := by
    unfold commutingSampleDensity commutingControlMass; fun_prop
  have GP : Measurable (fun q => g (commutingShelledPole m x i q)) := G.comp P
  have WGP : Measurable (fun q => commutingSampleDensity m M x i q*g (commutingShelledPole m x i q)) :=
    W.mul GP
  rw [commutingSingleMeasure,lintegral_map G P,lintegral_withDensity_eq_lintegral_mul _ W GP,
    commutingSamples]
  change (∫⁻ q : CommutingSample, commutingSampleDensity m M x i q*g (commutingShelledPole m x i q)
    ∂(exposureMeasure a b).prod parameterMeasure)=_
  rw [lintegral_prod _ WGP.aemeasurable]
  have F : Measurable (fun p : (ℝ×ℝ)×ℝ =>
      commutingPairDensity M (commutingControlMass m x i p.1) p.2*g p.2) :=
    (commuting_pair_load_measurable m M x i).mul (G.comp measurable_snd)
  have Pp (s : ℝ) : Measurable (fun q => commutingPairDensity M (commutingControlMass m x i q) s) :=
    (commuting_pair_load_measurable m M x i).comp (measurable_id.prodMk measurable_const)
  have swap :
      (∫⁻ q, (∫⁻ s, commutingPairDensity M (commutingControlMass m x i q) s*g s) ∂exposureMeasure a b) =
       ∫⁻ s,∫⁻ q, commutingPairDensity M (commutingControlMass m x i q) s*g s ∂exposureMeasure a b :=
    lintegral_lintegral_swap
      (f:=fun (q : ℝ×ℝ) (s : ℝ) => commutingPairDensity M (commutingControlMass m x i q) s*g s) F.aemeasurable
  simp_rw [←lintegral_mul_const _ (Pp _)]
  rw [←swap]
  apply lintegral_congr_ae
  filter_upwards [exposure_support_inner a b] with q H
  have Y : 0<commutingControlMass m x i q := by unfold commutingControlMass; linarith [H.1.1,H.2.1]
  exact commuting_fixed_pair_density M _ Y g G

/-- The same commuting Hessian pushed forward in §15.2 has this global
Lebesgue density, built from the actual continuum of rectangular load labels. -/
theorem actual_commuting_same_measure_density (m : ι→ℝ) (M x a b δ : ℝ)
    (hM : 0≤M) (hx : 0≤x) (hd : 0<δ) (hm : ∀ i,δ≤m i) :
    (commutingPhysicalShear m M x a b δ hM hx hd hm).mu =
      volume.withDensity (actualCommutingDensity m M x a b) := by
  classical
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  ext A hA
  let g := A.indicator (1:ℝ→ℝ≥0∞)
  have G : Measurable g := measurable_const.indicator hA
  change (∑ i,commutingSingleMeasure m M x a b i) A = _
  rw [←lintegral_indicator_one hA,lintegral_finsetSum_measure,withDensity_apply _ hA,
    ←lintegral_indicator hA]
  change (∑ i,∫⁻ s,g s ∂commutingSingleMeasure m M x a b i) =
    ∫⁻ s,A.indicator (actualCommutingDensity m M x a b) s
  have H (i : ι) := commuting_integral_exact_density m M x a b δ i hx hd (hm i) g G
  simp_rw [H]
  let W (i : ι) (s : ℝ) := (∫⁻ q, commutingPairDensity M (commutingControlMass m x i q) s ∂exposureMeasure a b)*g s
  have WM (i : ι) : Measurable (W i) :=
    (((commuting_pair_load_measurable m M x i).comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right').mul G
  calc
    _ = ∫⁻ s,∑ i,W i s := (lintegral_finsetSum (f:=W) Finset.univ (fun i _=>WM i)).symm
    _ = _ := ?_
  apply lintegral_congr
  intro s
  unfold actualCommutingDensity W
  rw [←Finset.sum_mul]
  by_cases J : s∈A <;> simp [g,J]

/-- Every truly open loaded diagonal threshold gives nonzero actual
clamped absorption on the original load rectangle (positive area near
its lower corner). This is a statement about the actual density, not
a pointwise extrapolation or a boundary analytic continuation claim. -/
theorem actual_commuting_density_pos_after_true_edge (m : ι→ℝ) (M x a b s : ℝ) (i : ι)
    (M0 : 0<M) (A : 0<a) (B : 0<b) (Y : 0<m i+x) (E : 4*(m i+x)<s) :
    0<actualCommutingDensity m M x a b s := by
  classical
  let ε := min (min a b) ((s-4*(m i+x))/16)
  have eps0 : 0<ε := lt_min (lt_min A B) (div_pos (sub_pos.2 E) (by norm_num))
  have ea : ε≤a := (min_le_left _ _).trans (min_le_left _ _)
  have eb : ε≤b := (min_le_left _ _).trans (min_le_right _ _)
  have es : ε≤(s-4*(m i+x))/16 := min_le_right _ _
  let Z := Ioc (0:ℝ) ε ×ˢ Ioc (0:ℝ) ε
  let f := fun q : ℝ×ℝ => commutingPairDensity M (commutingControlMass m x i q) s
  have M' : Measurable f := (commuting_pair_load_measurable m M x i).comp (measurable_id.prodMk measurable_const)
  have L : Z⊆Function.support f := by
    intro q Q
    change q.1∈Ioc (0:ℝ) ε ∧ q.2∈Ioc (0:ℝ) ε at Q
    let y := commutingControlMass m x i q
    have y0 : 0<y := by unfold y commutingControlMass; linarith [Q.1.1,Q.2.1]
    have K : 4*y<s := by unfold y commutingControlMass; linarith [Q.1.2,Q.2.2,eps0]
    have s0 : 0<s := by linarith
    have Rd : pairDiscriminant (Real.sqrt y) (Real.sqrt y) s=(s-4*y)*s := by
      unfold pairDiscriminant
      have U : (Real.sqrt y+Real.sqrt y)^2=4*y := by nlinarith [Real.sq_sqrt y0.le]
      rw [U,sub_self,zero_pow (by decide : (2:ℕ)≠0),sub_zero]
    have RC : 0<Real.sqrt (pairDiscriminant (Real.sqrt y) (Real.sqrt y) s) := by
      rw [Rd]
      exact Real.sqrt_pos.2 (mul_pos (sub_pos.2 K) s0)
    change commutingPairDensity M y s≠0
    rw [commutingPairDensity,ite_eq_left K]
    apply (ENNReal.mul_pos_iff.2 ⟨by norm_num,ENNReal.ofReal_pos.2 ?_⟩).ne'
    unfold commutingCM
    exact div_pos (by positivity) (mul_pos s0 RC)
  have P : 0<exposureMeasure a b Z := by
    unfold exposureMeasure Z
    rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_right ea),inter_eq_left.mpr (Ioc_subset_Ioc_right eb),
      Real.volume_Ioc,sub_zero]
    exact ENNReal.mul_pos_iff.2 ⟨ENNReal.ofReal_pos.2 eps0,ENNReal.ofReal_pos.2 eps0⟩
  have Q : 0<∫⁻ q,f q ∂exposureMeasure a b :=
    (lintegral_pos_iff_support M').2 (P.trans_le (measure_mono L))
  change 0 < ∑ j,∫⁻ q, commutingPairDensity M (commutingControlMass m x j q) s ∂exposureMeasure a b
  exact Q.trans_le (Finset.single_le_sum (f:=fun j=>∫⁻ q,commutingPairDensity M (commutingControlMass m x j q) s ∂exposureMeasure a b)
    (fun _ _=>bot_le) (Finset.mem_univ i))

#print axioms actual_commuting_density_pos_after_true_edge
#print axioms commuting_pair_density_literal_rho
#print axioms actual_commuting_same_measure_density
end
end SAQG.Full.Dynamics
