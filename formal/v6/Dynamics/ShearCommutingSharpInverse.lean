import Dynamics.ShearCommutingOptical

/-! Restore the actual physical threshold on the released inverse by
shifting the offset into each recorded diagonal mass. The underlying
original physical measure and K are identical, not just equivalent
after a fitted choice of inertia. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter SAQG.Release SAQG.Release.MeasuredTimelike
open SAQG.Release.ReleasedMeasureUnique
open SAQG.Full.Dynamics.ShearOpticalGeneric
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 720000

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem actual_commuting_released_from_true_edge (m : ι→ℝ) (M x a b δ : ℝ) (i₀ : ι)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (G : ∀ i,δ≤m i)
    (I : ∀ i,m i₀≤m i) :
    let P := commutingPhysicalShear m M x a b δ M0.le X D G
    let F := commutingGuideF m M x a b
    0<F ∧ ∃ N : Measure ℝ, (∀ᵐ s ∂N,4*(m i₀+x)≤s) ∧
      RetardedPresentation P (32*Real.pi^2) F N := by
  intro P F
  let m' := fun i=>m i+x
  let e := m i₀+x
  have E : 0<e := by unfold e; linarith [G i₀]
  have G' : ∀ i,e≤m' i := fun i=>by unfold e m'; linarith [I i]
  let P' := commutingPhysicalShear m' M 0 a b e M0.le le_rfl E G'
  have CM (i : ι) (q : ℝ×ℝ) : commutingControlMass m' 0 i q=commutingControlMass m x i q := by
    simp [commutingControlMass,m']
  have EQ : P'.mu=P.mu := by
    change (∑ i,commutingSingleMeasure m' M 0 a b i)=(∑ i,commutingSingleMeasure m M x a b i)
    apply Finset.sum_congr rfl
    intro i _
    have DD : commutingSampleDensity m' M 0 i=commutingSampleDensity m M x i := by
      funext q
      unfold commutingSampleDensity
      rw [CM]
    have PP : commutingShelledPole m' 0 i=commutingShelledPole m x i := by
      funext q
      unfold commutingShelledPole
      rw [CM]
    unfold commutingSingleMeasure
    rw [DD,PP]
  have FF : commutingGuideF m' M 0 a b=F := by
    unfold F commutingGuideF
    simp_rw [CM]
  obtain ⟨F0,N,NG,H⟩ := actual_commuting_positive_retarded m' M 0 a b e M0 le_rfl A B E G'
  rw [FF] at F0 H
  refine ⟨F0,N,NG,H.1,fun z T=>?_⟩
  obtain ⟨i,h⟩ := H.2 z T
  refine ⟨i,?_⟩
  unfold clampedComplex at h ⊢
  rw [←EQ]
  exact h

omit [Nonempty ι] in
private theorem commuting_rep_silent_through_edge (m : ι→ℝ) (M x a b s : ℝ) (i₀ : ι)
    (A : 0≤a) (B : 0≤b) (I : ∀ i,m i₀≤m i) (S : s≤4*(m i₀+x)) :
    printedCommutingRep m M x a b s=0 := by
  by_cases ss : 0<s
  · rw [printedCommutingRep,ite_eq_left ss,printedCommutingRho]
    have H (y : ℝ) (Y : m i₀+x≤y) : commutingThreeHalves s y=0 := by
      unfold commutingThreeHalves
      have he : 1-4*y/s≤0 := sub_nonpos.2 ((one_le_div ss).2 (by linarith))
      rw [max_eq_left he,Real.zero_rpow (by norm_num : (3/2:ℝ)≠0),mul_zero]
    have J (i : ι) :
        commutingThreeHalves s (m i+x+a+b)+commutingThreeHalves s (m i+x)-
          commutingThreeHalves s (m i+x+a)-commutingThreeHalves s (m i+x+b)=0 := by
      rw [H _ (by linarith [I i]),H _ (by linarith [I i]),H _ (by linarith [I i]),H _ (by linarith [I i])]
      ring
    simp_rw [J]
    simp
  · simp [printedCommutingRep,ss]

omit [Nonempty ι] in
theorem actual_commuting_edge_lip_nonzero (m : ι→ℝ) (M x a b δ : ℝ) (i₀ : ι)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (G : ∀ i,δ≤m i)
    (I : ∀ i,m i₀≤m i) :
    let lo := 4*(m i₀+x)
    let p := printedCommutingRep m M x a b
    let K := pairLipValue p (32*Real.pi^2) lo (lo/2)
    K.re<0 ∧ K.im=0 := by
  intro lo p K
  let w := weightedSpectralDensity p
  let P := commutingPhysicalShear m M x a b δ M0.le X D G
  have L : 0<lo := by unfold lo; linarith [G i₀]
  have R : 0<lo/2 := half_pos L
  have P0 : p lo=0 := commuting_rep_silent_through_edge m M x a b lo i₀ A.le B.le I le_rfl
  have W0 : w lo=0 := by unfold w weightedSpectralDensity; rw [P0,mul_zero]
  have PM := printed_commuting_rep_measurable m M x a b
  have WM : Measurable w := measurable_id.mul PM
  obtain ⟨C,H⟩ := printed_commuting_weight_locally_lipschitz m M x a b (lo-lo/2) (lo+lo/2) (by linarith)
  have HL (s : ℝ) (S : |s-lo|<lo/2) : |w s-w lo|≤(C:ℝ)*|s-lo| := by
    have Q := abs_lt.1 S
    have Q₁ : s∈Icc (lo-lo/2) (lo+lo/2) := ⟨by linarith [Q.1],by linarith [Q.2]⟩
    have Q₂ : lo∈Icc (lo-lo/2) (lo+lo/2) := ⟨by linarith,by linarith⟩
    simpa [w,p,Real.dist_eq] using H.dist_le_mul s Q₁ lo Q₂
  have REP := (printed_commuting_rn_representative m M x a b δ M0 X A.le B.le D G).2
  have Int := PrincipalValue.remainder_integrable w lo (lo/2) C R C.coe_nonneg WM HL
    (weightedSpectralDensity_integrable_tail P p REP)
  have E (t : ℝ) : PrincipalValue.remainder w lo (lo/2) t=w t/(t-lo) := by
    have Z : PrincipalValue.constantCore lo (lo/2) (w lo) t=0 := by
      unfold PrincipalValue.constantCore
      by_cases T : t∈PrincipalValue.window lo (lo/2) <;> simp [T,W0]
    unfold PrincipalValue.remainder
    rw [Z,sub_zero]
  have rpos (t : ℝ) (T : lo<t) : 0<PrincipalValue.remainder w lo (lo/2) t := by
    have H := printed_commuting_density_strict_open m M x a b t i₀ M0 A B (L.trans T) T
    rw [E]
    unfold w weightedSpectralDensity
    exact div_pos (mul_pos (L.trans T) H) (sub_pos.2 T)
  have rp (t : ℝ) : 0≤PrincipalValue.remainder w lo (lo/2) t := by
    by_cases T : lo<t
    · exact (rpos t T).le
    · have H : p t=0 := commuting_rep_silent_through_edge m M x a b t i₀ A.le B.le I (le_of_not_gt T)
      rw [E]
      unfold w weightedSpectralDensity
      rw [H,mul_zero,zero_div]
  have PV : 0<PrincipalValue.principalValue w lo (lo/2) := by
    unfold PrincipalValue.principalValue
    rw [integral_pos_iff_support_of_nonneg_ae (.of_forall rp) Int]
    have J : Ioo lo (lo+1)⊆Function.support (PrincipalValue.remainder w lo (lo/2)) :=
      fun t T => (rpos t T.1).ne'
    have E : 0<(volume : Measure ℝ) (Ioo lo (lo+1)) := by
      rw [Real.volume_Ioo]
      apply ENNReal.ofReal_pos.2
      linarith
    exact E.trans_le (measure_mono J)
  have KK : K=(-lo*PrincipalValue.principalValue w lo (lo/2):ℝ) := by
    unfold K pairLipValue
    change _*_*((PrincipalValue.principalValue w lo (lo/2):ℂ)+
      (↑(Real.pi*w lo):ℂ)*Complex.I)=_
    rw [W0,mul_zero,Complex.ofReal_zero,zero_mul,add_zero,
      div_self (show (32*Real.pi^2:ℝ)≠0 by positivity),Complex.ofReal_one,mul_one]
    push_cast
    ring
  rw [KK,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨mul_neg_of_neg_of_pos (neg_lt_zero.2 L) PV,rfl⟩

/-- Source §15.4 optical formula for the *whole released measure*, not
only its restrictions away from the first threshold. The true lower
edge of N is used, and its endpoint atom is excluded by the actual
boundary value, not by assuming absolute continuity of N. -/
theorem actual_commuting_complete_released_optical_measure (m : ι→ℝ) (M x a b δ : ℝ) (i₀ : ι)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (G : ∀ i,δ≤m i)
    (I : ∀ i,m i₀≤m i) :
    let P := commutingPhysicalShear m M x a b δ M0.le X D G
    let F := commutingGuideF m M x a b
    let lo := 4*(m i₀+x)
    let p := printedCommutingRep m M x a b
    let K (s : ℝ) := pairLipValue p (32*Real.pi^2) s ((s-lo)/2)
    let N : Measure ℝ := (volume.restrict (Ioi lo)).withDensity
      (fun s=>ENNReal.ofReal (printedCommutingRho m M x a b s/(2*Real.pi*Complex.normSq (K s))))
    0<F ∧ RetardedPresentation P (32*Real.pi^2) F N := by
  intro P F lo p K N
  obtain ⟨F0,J,Jgap,JR⟩ := actual_commuting_released_from_true_edge m M x a b δ i₀ M0 X A B D G I
  have L : 0<lo := by unfold lo; linarith [G i₀]
  have lip := (actual_commuting_lower_lip m M x a b δ lo (lo/2) M0 X A.le B.le D G
    (half_pos L) (by linarith)).1
  have sig := (actual_commuting_edge_lip_nonzero m M x a b δ i₀ M0 X A B D G I).1
  change (pairLipValue p (32*Real.pi^2) lo (lo/2)).re<0 at sig
  have nz : pairLipValue p (32*Real.pi^2) lo (lo/2)≠0 := fun E=>by
    rw [E,Complex.zero_re] at sig
    exact lt_irrefl _ sig
  have same (z : ℂ) : clampedComplex P (32*Real.pi^2) z=commutingClampedComplex P z := by
    unfold clampedComplex commutingClampedComplex pairResponseComplex
    rw [integral_const_mul]
    ring
  have V := lip.congr' (.of_forall fun ε=>(same (Boundary.denominator lo ε 0)).symm)
  have i1 : Integrable (fun y : ℝ=>(y+1)⁻¹) J := by
    have H := (JR.2 1 (Or.inl (by norm_num))).1.re
    refine H.congr (.of_forall fun y=>?_ )
    change (((y:ℂ)+1)⁻¹).re=(y+1)⁻¹
    push_cast [←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_inv]
    rfl
  have N0 := no_atom_of_lip_tendsto P (32*Real.pi^2) F J F0 JR.1 i1 JR.2 lo _
    (Complex.continuous_im.continuousAt.tendsto.comp (V.inv₀ nz))
  have neq : ∀ᵐ s ∂J,s≠lo := by simpa [ae_iff] using N0
  have E : J.restrict (Ioi lo)=J :=
    Measure.restrict_eq_self_of_ae_mem (by
      filter_upwards [Jgap,neq] with s a b
      exact lt_of_le_of_ne a (Ne.symm b))
  have JN : J=N := E.symm.trans
    (actual_commuting_physical_full_open_cut m M x a b δ i₀ M0 X A B D G J F0 JR)
  exact ⟨F0,JN ▸ JR⟩

#print axioms actual_commuting_released_from_true_edge
#print axioms actual_commuting_edge_lip_nonzero
#print axioms actual_commuting_complete_released_optical_measure
end
end SAQG.Full.Dynamics
