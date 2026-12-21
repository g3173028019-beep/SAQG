import Dynamics.ShearCommutingSingletonBridge
import Dynamics.ShearCommutingPrintedTail
import Dynamics.ShearCommutingBoundaryRegular
import Release.MeasuredRealBoundary
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Exact original diagonal timelike asymptotic. The complex response
is added before taking its reciprocal: the independently measured L
mass levels each have a genuine one-level representation, proved by
equality of the original positive inertia measures. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum SAQG.Release
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredRealBoundary
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1150000

variable {ι : Type*} [Fintype ι]

private def levelPort (m : ι→ℝ) (δ : ℝ) (D : 0<δ) (G : ∀ i,δ≤m i) (i : ι) : SpectralPort Unit :=
  commutingOneLevel (m i) (D.trans_le (G i))

omit [Fintype ι] in
private theorem levelPort_gap (m : ι→ℝ) (δ : ℝ) (D : 0<δ) (G : ∀ i,δ≤m i) (i : ι) :
    ∀ j,δ≤(levelPort m δ D G i).mass j^2 := fun _=>by
  simpa [levelPort,commutingOneLevel,Real.sq_sqrt (D.trans_le (G i)).le] using G i

private theorem lower_compact_integrable (P : PositiveShearMeasure) (s ε : ℝ) (E : 0<ε) :
    let z := Boundary.denominator s ε 0
    Integrable (fun y : ℝ=>z*((y:ℂ)/((y:ℂ)+z))) P.mu := by
  intro z
  let _ := P.finite
  have M : Measurable (fun y : ℝ=>z*((y:ℂ)/((y:ℂ)+z))) := by fun_prop
  refine (integrable_const (‖z‖*(1+‖z‖/ε))).mono' M.aestronglyMeasurable (.of_forall fun y=>?_ )
  have H : ((y:ℂ)+z).im=-ε := by
    simp [z,Boundary.denominator,Complex.add_im,Complex.sub_im,Complex.mul_im]
  have N : ε≤‖(y:ℂ)+z‖ := by
    simpa only [H,abs_neg,abs_of_pos E] using Complex.abs_im_le_norm ((y:ℂ)+z)
  have T : (y:ℂ)+z≠0 := fun h=>by
    have S := E.trans_le N
    rw [h,norm_zero] at S
    exact lt_irrefl _ S
  have R : (y:ℂ)/((y:ℂ)+z)=1-z/((y:ℂ)+z) := by field_simp [T]; ring
  rw [norm_mul,R]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _≤1+‖z/((y:ℂ)+z)‖ := by simpa only [norm_one] using norm_sub_le (1:ℂ) _
    _≤_ := by
      rw [norm_div]
      gcongr

private theorem clamped_response_is_exact_sum (m : ι→ℝ) (M x a b δ s ε : ℝ)
    (M0 : 0≤M) (X : 0≤x) (D : 0<δ) (G : ∀ i,δ≤m i) (H : 0<ε) :
    let P := commutingPhysicalShear m M x a b δ M0 X D G
    let z := Boundary.denominator s ε 0
    let Si := levelPort m δ D G
    let Qi i := mixedExposureShearMeasure (Si i) x a b δ X D (levelPort_gap m δ D G i)
    commutingClampedComplex P z=∑ i,clampedComplex (Qi i) M z := by
  classical
  intro P z Si Qi
  have W : 0≤commutingCM M := by unfold commutingCM; positivity
  have Rh : P.mu=∑ i,ENNReal.ofReal (commutingCM M) • (Qi i).mu := by
    change (∑ i,commutingSingleMeasure m M x a b i)=_
    exact Finset.sum_congr rfl (fun i _=>actual_commuting_level_eq_measured_singleton m M x a b δ i M0 X D (G i))
  let f : ℝ→ℂ := fun y=>z*((y:ℂ)/((y:ℂ)+z))
  have I (i : ι) : Integrable f (Qi i).mu := lower_compact_integrable (Qi i) s ε H
  have Is (i : ι) : Integrable f (ENNReal.ofReal (commutingCM M) • (Qi i).mu) :=
    (I i).smul_measure ENNReal.ofReal_ne_top
  have CC := show (32*Real.pi^2:ℝ)/(32*Real.pi^2)=1 from div_self (by positivity)
  unfold commutingClampedComplex pairResponseComplex clampedComplex
  rw [CC,Complex.ofReal_one,mul_one,Rh,←integral_const_mul]
  change (∫ y,f y ∂(∑ i,ENNReal.ofReal (commutingCM M) • (Qi i).mu))=_
  rw [integral_finsetSum_measure (fun i _=>Is i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure,ENNReal.toReal_ofReal W,Complex.real_smul]
  rfl

private def oneLevelLip (m : ι→ℝ) (M x a b δ : ℝ)
    (X : 0≤x) (D : 0<δ) (G : ∀ i,δ≤m i) (i : ι) (s : ℝ) : ℂ :=
  let S := levelPort m δ D G i
  let Q := mixedExposureShearMeasure S x a b δ X D (levelPort_gap m δ D G i)
  fullLip Q (actualSamples S x a b) (MixedKernelLog.ceilingMass S (x+a+b)) M s

variable [Nonempty ι]

omit [Nonempty ι] in
theorem actual_commuting_timelike_log_coefficient (m : ι→ℝ) (M x a b δ Λ : ℝ) (i₀ : ι)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (G : ∀ i,δ≤m i) (T : 0<Λ) :
    let p := printedCommutingRep m M x a b
    let lo := 4*(m i₀+x)
    let lip (s : ℝ) := pairLipValue p (32*Real.pi^2) s ((s-lo)/2)
    Tendsto (fun s=>(lip s).re/Real.log (s/Λ)) atTop
      (𝓝 ((Fintype.card ι:ℝ)*M*a*b/(16*Real.pi^2))) := by
  intro p lo lip
  let P := commutingPhysicalShear m M x a b δ M0.le X D G
  let Si := levelPort m δ D G
  let Qi i := mixedExposureShearMeasure (Si i) x a b δ X D (levelPort_gap m δ D G i)
  let U i := MixedKernelLog.ceilingMass (Si i) (x+a+b)
  let f := oneLevelLip m M x a b δ X D G
  have L : 0<lo := by unfold lo; linarith [G i₀]
  have Ui (i : ι) : 0≤U i := by
    unfold U MixedKernelLog.ceilingMass
    positivity [show 0≤x+a+b by positivity]
  have T_i (i : ι) : Tendsto (fun s=>(f i s).re/Real.log (s/Λ)) atTop (𝓝 (M*a*b/(16*Real.pi^2))) :=
    physical_real_lip_log_coefficient (Si i) M x a b δ Λ M0.le X A.le B.le D (levelPort_gap m δ D G i) T
  have S := tendsto_finsetSum Finset.univ (fun i (_ : i∈Finset.univ)=>T_i i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at S
  rw [show (Fintype.card ι:ℝ)*(M*a*b/(16*Real.pi^2))=(Fintype.card ι:ℝ)*M*a*b/(16*Real.pi^2) by ring] at S
  apply S.congr'
  filter_upwards [eventually_gt_atTop (max lo (16*∑ i,U i))] with s H
  have lo_s := (le_max_left _ _).trans_lt H
  have ss : 0<s := L.trans lo_s
  have H_i (i : ι) : 16*U i<s := by
    have Umax : U i≤∑ j,U j := Finset.single_le_sum (fun j _=>Ui j) (Finset.mem_univ i)
    exact (mul_le_mul_of_nonneg_left Umax (by norm_num)).trans_lt ((le_max_right _ _).trans_lt H)
  let r := (s-lo)/2
  have E : Tendsto (fun ε=>commutingClampedComplex P (Boundary.denominator s ε 0))
      (𝓝[>] (0:ℝ)) (𝓝 (lip s)) :=
    (actual_commuting_lower_lip m M x a b δ s r M0 X A.le B.le D G
      (half_pos (sub_pos.2 lo_s)) (by unfold r; linarith)).1
  have K (i : ι) : Tendsto (fun ε=>clampedComplex (Qi i) M (Boundary.denominator s ε 0))
      (𝓝[>] (0:ℝ)) (𝓝 (f i s)) :=
    physical_full_high_lowerLip (Si i) M x a b δ s X A.le B.le D (levelPort_gap m δ D G i) (H_i i)
  have W : Tendsto (fun ε=>commutingClampedComplex P (Boundary.denominator s ε 0))
      (𝓝[>] (0:ℝ)) (𝓝 (∑ i,f i s)) := by
    apply (tendsto_finsetSum Finset.univ (fun i _=>K i)).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε h
    exact (clamped_response_is_exact_sum m M x a b δ s ε M0.le X D G h).symm
  have CL : lip s=∑ i,f i s := tendsto_nhds_unique E W
  rw [CL,Complex.re_sum,Finset.sum_div]

/-- The physically released diagonal tail is the quotient of the
whole-spectrum clamped density by the norm square of the genuine
total complex lower lip. It is not the sum of the individual released
responses. -/
def printedCommutingReleasedDensity (m : ι→ℝ) (M x a b lo s : ℝ) : ℝ :=
  printedCommutingRho m M x a b s /
    (2*Real.pi*Complex.normSq (pairLipValue (printedCommutingRep m M x a b) (32*Real.pi^2) s ((s-lo)/2)))

theorem actual_commuting_physical_released_density_tail (m : ι→ℝ) (M x a b δ Λ : ℝ) (i₀ : ι)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (G : ∀ i,δ≤m i) (T : 0<Λ) :
    let lo := 4*(m i₀+x)
    Tendsto (fun s=>Real.log (s/Λ)^2*printedCommutingReleasedDensity m M x a b lo s) atTop
      (𝓝 (16*Real.pi^2/((Fintype.card ι:ℝ)*M*a*b))) := by
  intro lo
  let p := printedCommutingRep m M x a b
  let K (s : ℝ) := pairLipValue p (32*Real.pi^2) s ((s-lo)/2)
  let C := (Fintype.card ι:ℝ)*M*a*b/(16*Real.pi^2)
  let R := (Fintype.card ι:ℝ)*M*a*b/(8*Real.pi)
  have Lo : 0<lo := by unfold lo; linarith [G i₀]
  have card : (0:ℝ)<Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have C0 : 0<C := by unfold C; positivity
  have HR : Tendsto (printedCommutingRho m M x a b) atTop (𝓝 R) :=
    actual_printed_commuting_clamped_tail m M x a b A.le B.le (fun i=>by linarith [G i])
  have Re := actual_commuting_timelike_log_coefficient m M x a b δ Λ i₀ M0 X A B D G T
  have Im : Tendsto (fun s=>(K s).im) atTop (𝓝 (-R/2)) := by
    apply (HR.neg.div_const 2).congr'
    filter_upwards [eventually_gt_atTop lo] with s S
    have h := (actual_commuting_lower_lip m M x a b δ s ((s-lo)/2) M0 X A.le B.le D G
      (half_pos (sub_pos.2 S)) (by linarith)).2
    change -2*(K s).im=printedCommutingRho m M x a b s at h
    linarith
  have Log := Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const T)
  have Im0 := Im.div_atTop Log
  have Q : Tendsto (fun s=>2*Real.pi*(((K s).re/Real.log (s/Λ))^2+
      ((K s).im/Real.log (s/Λ))^2)) atTop (𝓝 (2*Real.pi*C^2)) := by
    simpa [C,K,p,lo] using ((Re.pow 2).add (Im0.pow 2)).const_mul (2*Real.pi)
  have W := HR.div Q (by positivity)
  have q : R/(2*Real.pi*C^2)=16*Real.pi^2/((Fintype.card ι:ℝ)*M*a*b) := by
    unfold R C
    field_simp [Real.pi_ne_zero,card.ne',M0.ne',A.ne',B.ne']
    ring
  rw [q] at W
  apply W.congr
  intro s
  let ℓ := Real.log (s/Λ)
  unfold printedCommutingReleasedDensity
  change printedCommutingRho m M x a b s/(2*Real.pi*(((K s).re/ℓ)^2+((K s).im/ℓ)^2))=
      ℓ^2*(printedCommutingRho m M x a b s/(2*Real.pi*Complex.normSq (K s)))
  have hNs : (K s).re^2+(K s).im^2=Complex.normSq (K s) := by
    simp [Complex.normSq_apply,pow_two]
  rw [div_pow,div_pow,←add_div,hNs,←mul_div_assoc,div_div_eq_mul_div]
  ring

private theorem fixedCommutingLip_measurable (p : ℝ → ℝ) (hp : Measurable p) (M lo : ℝ) :
    Measurable (fun s => pairLipValue p M s ((s-lo)/2)) := by
  let w := weightedSpectralDensity p
  have hw : Measurable w := measurable_id.mul hp
  let r := fun s : ℝ => (s-lo)/2
  have hr : Measurable r := by unfold r; fun_prop
  have hc : Measurable (fun x : ℝ×ℝ =>
      PrincipalValue.constantCore x.1 (r x.1) (w x.1) x.2) := by
    unfold PrincipalValue.constantCore PrincipalValue.window
    simp_rw [Set.indicator,Set.mem_ofPred_eq]
    exact (hw.comp measurable_fst).ite (measurableSet_lt (by fun_prop)
      (hr.comp measurable_fst)) measurable_const
  have hv : Measurable (fun s : ℝ => PrincipalValue.principalValue w s (r s)) := by
    unfold PrincipalValue.principalValue
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (((hw.comp measurable_snd).sub hc).div (measurable_snd.sub measurable_fst)).stronglyMeasurable
  have hC := Complex.continuous_ofReal.measurable
  have hi : Measurable (fun s : ℝ => (↑(Real.pi*w s):ℂ)*Complex.I) :=
    (hC.comp (measurable_const.mul hw)).mul measurable_const
  exact ((hC.comp measurable_id).neg.mul measurable_const).mul ((hC.comp hv).add hi)

/-- The actual commuting optical density divided by s+z is integrable
in the high tail, by the literal ∫ds/(s log² s) comparison. -/
theorem actual_commuting_released_high_tail_integrable (m : ι→ℝ) (M x a b δ z : ℝ) (i₀ : ι)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (G : ∀ i,δ≤m i) (Z : 0<z) :
    let lo := 4*(m i₀+x)
    ∃ r>max 1 lo, IntegrableOn (fun s=>printedCommutingReleasedDensity m M x a b lo s/(s+z)) (Ioi r) := by
  intro lo
  let N := printedCommutingReleasedDensity m M x a b lo
  let T := 16*Real.pi^2/((Fintype.card ι:ℝ)*M*a*b)
  have card : (0:ℝ)<Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have T0 : 0<T := by unfold T; positivity
  have J : Tendsto (fun s=>Real.log s^2*N s) atTop (𝓝 T) := by
    simpa only [div_one,N,lo,T] using
      actual_commuting_physical_released_density_tail m M x a b δ 1 i₀ M0 X A B D G zero_lt_one
  obtain ⟨r,R⟩ := eventually_atTop.1 ((tendsto_order.1 J).2 (T+1) (by linarith))
  let r' := max r (max 2 (lo+1))
  have R0 : max 1 lo<r' := by
    unfold r'
    exact max_lt_iff.2
      ⟨(by norm_num : (1:ℝ)<2).trans_le ((le_max_left _ _).trans (le_max_right _ _)),
        (by linarith : lo<lo+1).trans_le ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine ⟨r',R0,?_⟩
  have Hr : 1<r' := (le_max_left _ _).trans_lt R0
  have V := (integrableOn_inv_div_log_sq_Ioi Hr).const_mul (T+1)
  have MeasN : Measurable N := by
    unfold N printedCommutingReleasedDensity
    have Pm := printed_commuting_rep_measurable m M x a b
    have Fm := fixedCommutingLip_measurable _ Pm (32*Real.pi^2) lo
    have rhoM : Measurable (printedCommutingRho m M x a b) := by
      unfold printedCommutingRho commutingThreeHalves
      fun_prop
    exact rhoM.div (measurable_const.mul (Complex.continuous_normSq.measurable.comp Fm))
  apply V.mono' (MeasN.div (measurable_id.add measurable_const)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (s:=Ioi r') measurableSet_Ioi] with s S
  have ss : 1<s := Hr.trans S
  have L : 0<Real.log s := Real.log_pos ss
  have ls : lo<s := (le_max_right _ _).trans_lt (R0.trans S)
  have P : 0≤N s := by
    have K := printed_commuting_density_strict_open m M x a b s i₀ M0 A B (zero_lt_one.trans ss) ls
    unfold printedCommutingRep at K
    rw [ite_eq_left (zero_lt_one.trans ss)] at K
    have ss' : 0<s := zero_lt_one.trans ss
    have Q := (div_pos_iff_of_pos_right (show 0<2*Real.pi*s^2 by positivity)).1 K
    unfold N printedCommutingReleasedDensity
    exact div_nonneg Q.le (mul_nonneg (by positivity) (Complex.normSq_nonneg _))
  have Bnd := R s ((le_max_left _ _).trans S.le)
  have sp : 0<s+z := add_pos (zero_lt_one.trans ss) Z
  change ‖N s/(s+z)‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg P sp.le)]
  have U : N s≤(T+1)/(Real.log s)^2 := (le_div_iff₀ (sq_pos_of_pos L)).2 (by linarith [Bnd])
  have W : (s+z)⁻¹≤s⁻¹ := inv_anti₀ (zero_lt_one.trans ss) (by linarith)
  rw [div_eq_mul_inv]
  calc
    _≤((T+1)/(Real.log s)^2)*s⁻¹ := mul_le_mul U W (by positivity) (by positivity)
    _=(T+1)*(s⁻¹/(Real.log s)^2) := by ring

#print axioms actual_commuting_timelike_log_coefficient
#print axioms actual_commuting_physical_released_density_tail
#print axioms actual_commuting_released_high_tail_integrable
end
end SAQG.Full.Dynamics
