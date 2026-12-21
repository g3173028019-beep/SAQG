import Dynamics.MixedPairResidue
import Dynamics.Moments

/-! §15.4, dsp:measure, exact strict comparison on the true measured
pair response. The tangent remainder is integrated on the same positive
non-atomic measure; no normalized surrogate is introduced. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter SAQG.Quantum
open scoped Topology
noncomputable section
set_option maxHeartbeats 420000

private theorem shear_strict_positive_integral (P : PositiveShearMeasure) (hP : P.mu≠0)
    (f : ℝ→ℝ) (hI : Integrable f P.mu) (H : ∀ᵐ s ∂P.mu, 0<f s) :
    0<∫ s, f s ∂P.mu := by
  have A : Function.support f =ᵐ[P.mu] univ := by
    filter_upwards [H] with s h
    simp [Function.mem_support,h.ne']
  rw [integral_pos_iff_support_of_nonneg_ae (H.mono fun _ h => h.le) hI,measure_congr A]
  exact Measure.measure_univ_pos.2 hP

private theorem shear_inverse_integrable (P : PositiveShearMeasure) :
    Integrable (fun s : ℝ => s⁻¹) P.mu := by
  let _ := P.finite
  refine (integrable_const P.minGap⁻¹).mono' (by fun_prop) ?_
  filter_upwards [P.gap] with s h
  have d := P.gap_pos.trans_le h
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr d)]
  exact inv_anti₀ P.gap_pos h

private theorem shear_reduced_ratio_integrable (P : PositiveShearMeasure) (z : ℝ) (hz : 0<z) :
    Integrable (fun s => s/(s+z)) P.mu := by
  let _ := P.finite
  have M : Measurable (fun s : ℝ => s/(s+z)) := measurable_id.div (measurable_id.add measurable_const)
  refine (integrable_const (1:ℝ)).mono' M.aestronglyMeasurable ?_
  filter_upwards [P.gap] with s h
  have sp := P.gap_pos.trans_le h
  have p : 0<s+z := add_pos sp hz
  rw [Real.norm_eq_abs,abs_of_pos (div_pos sp p)]
  exact (div_le_one p).2 (le_add_of_nonneg_right hz.le)

private theorem shear_jensen_gap (z r m : ℝ) (h : 0<1+z*r) (hm : 0<1+z*m) :
    (1+z*r)⁻¹-((1+z*m)⁻¹-z/(1+z*m)^2*(r-m))=
      z^2*(r-m)^2/((1+z*r)*(1+z*m)^2) := by
  field_simp [h.ne',hm.ne']
  ring

private theorem shear_aeeq_inverse_nonconstant (P : PositiveShearMeasure)
    (H : P.mu≪(volume : Measure ℝ)) (m : ℝ) :
    ∀ᵐ s ∂P.mu, s⁻¹≠m := by
  rw [ae_iff]
  have E : {s : ℝ | ¬ s⁻¹≠m}={m⁻¹} := by
    ext s
    simp only [Set.mem_ofPred_eq,not_not,Set.mem_singleton_iff]
    constructor
    · intro e
      simpa only [inv_inv] using congrArg Inv.inv e
    · intro e
      rw [e,inv_inv]
  rw [E]
  exact H (by simp)

theorem actual_positive_shear_spacelike_bracket (P : PositiveShearMeasure)
    (hμ : P.mu≠0) (hAc : P.mu≪(volume : Measure ℝ)) (z : ℝ) (hz : 0<z) :
    let L := P.inverseMoment 1/P.mass
    0<L ∧ 1 < P.mass/P.response z ∧ P.mass/P.response z < 1+L*z := by
  let _ := P.finite
  let F := P.mass
  let r := fun s : ℝ => s⁻¹
  let m := P.inverseMoment 1/F
  let q := fun s : ℝ => s/(s+z)
  let b := 1+z*m
  let T := fun s => b⁻¹-z/b^2*(r s-m)
  have Fp : 0<F := ENNReal.toReal_pos (Measure.measure_univ_pos.2 hμ).ne' (measure_lt_top _ _).ne
  have I : Integrable r P.mu := shear_inverse_integrable P
  have I1 : ∫ s, r s ∂P.mu=P.inverseMoment 1 := by simp [r,PositiveShearMeasure.inverseMoment]
  have mp : 0<m := by
    apply div_pos _ Fp
    rw [← I1]
    exact shear_strict_positive_integral P hμ r I
      (P.gap.mono fun s hs => inv_pos.mpr (P.gap_pos.trans_le hs))
  have bp : 0<b := by unfold b; positivity
  have Q : Integrable q P.mu := shear_reduced_ratio_integrable P z hz
  have T0 : Integrable T P.mu := (integrable_const _).sub ((I.sub (integrable_const _)).const_mul _)
  have E : ∫ s, T s ∂P.mu=F/b := by
    unfold T
    have U : Integrable (fun s=>r s-m) P.mu := I.sub (integrable_const m)
    have V : Integrable (fun s=>z/b^2*(r s-m)) P.mu := U.const_mul (z/b^2)
    rw [integral_sub (integrable_const b⁻¹) V,integral_const_mul,
      integral_sub I (integrable_const m),I1,integral_const,integral_const]
    change F*b⁻¹-z/b^2*(P.inverseMoment 1-F*m)=F/b
    unfold m
    rw [div_eq_mul_inv]
    field_simp [Fp.ne',bp.ne']
    ring
  have Qp : 0<P.response z := by
    exact shear_strict_positive_integral P hμ q Q
      (P.gap.mono fun s h => div_pos (P.gap_pos.trans_le h) (add_pos (P.gap_pos.trans_le h) hz))
  have Qlt : P.response z<F := by
    have G : Integrable (fun s => 1-q s) P.mu := (integrable_const _).sub Q
    have H : ∀ᵐ s ∂P.mu, 0<1-q s := by
      filter_upwards [P.gap] with s hs
      exact sub_pos.2 ((div_lt_one (add_pos (P.gap_pos.trans_le hs) hz)).2 (lt_add_of_pos_right _ hz))
    have L := shear_strict_positive_integral P hμ _ G H
    rw [integral_sub (integrable_const _) Q,integral_const] at L
    change 0<F*1-P.response z at L
    linarith
  have qT : F/b<P.response z := by
    have J : Integrable (fun s => q s-T s) P.mu := Q.sub T0
    have K : ∀ᵐ s ∂P.mu, 0<q s-T s := by
      filter_upwards [P.gap,shear_aeeq_inverse_nonconstant P hAc m] with s hs hn
      have sp := P.gap_pos.trans_le hs
      have L : 0<1+z*r s := by unfold r; positivity
      have L' : q s=(1+z*r s)⁻¹ := by
        simp only [q,r]
        field_simp [sp.ne',(add_pos sp hz).ne']
      rw [L']
      change 0<(1+z*r s)⁻¹-(b⁻¹-z/b^2*(r s-m))
      rw [shear_jensen_gap z (r s) m L bp]
      exact div_pos (mul_pos (sq_pos_of_pos hz) (sq_pos_of_ne_zero (sub_ne_zero.2 hn)))
        (mul_pos L (sq_pos_of_pos bp))
    have H := shear_strict_positive_integral P hμ _ J K
    rw [integral_sub Q T0,E] at H
    exact sub_pos.1 H
  refine ⟨mp,(lt_div_iff₀ Qp).2 ?_,(div_lt_iff₀ Qp).2 ?_⟩
  · simpa only [one_mul] using Qlt
  · have H := (div_lt_iff₀ bp).1 qT
    simpa only [b,mul_comm z m,mul_comm (P.response z)] using H

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def fifteenCM (M : ℝ) : ℝ := M/(32*Real.pi^2)

private theorem fifteenCM_positive (M : ℝ) (hM : 0<M) : 0<fifteenCM M := by unfold fifteenCM; positivity

private theorem fifteen_mixed_mass_nonzero (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ) (hg : ∀ i,δ≤S.mass i^2) :
    (mixedExposureShearMeasure S x a b δ hx hd hg).mu≠0 := by
  have H := physical_pair_static_positive S x a b δ hx ha hb hd hg
  rw [pair_zero_static S.dynamics x a b δ hx ha.le hb.le hd (S.dynamics_gap δ hg)] at H
  have hJ : 0<guideWorkJ S.dynamics x a b := by
    unfold guideWorkJ
    exact div_pos (pos_of_mul_pos_right H Real.pi_pos.le) (by positivity)
  have hμ := mixed_exposure_mass_eq_guide S x a b δ hx ha.le hb.le hd hg
  intro h
  have hz : 8*Real.pi*guideWorkJ S.dynamics x a b=0 := by
    simpa [h,Measure.real_def] using hμ.symm
  exact (mul_pos (by positivity : 0<8*Real.pi) hJ).ne' hz

theorem actual_measured_pair_spacelike_amplification (S : SpectralPort ι) (M x a b δ z : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (hz : 0<z) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := M*guideWorkJ S.dynamics x a b/(4*Real.pi)
    let L := P.inverseMoment 1/P.mass
    0<L ∧ 1<F*z/(pairKernelZ S.dynamics M x a b z) ∧
      F*z/(pairKernelZ S.dynamics M x a b z)<1+L*z := by
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  have E := actual_positive_shear_spacelike_bracket P
    (fifteen_mixed_mass_nonzero S x a b δ hx ha hb hd hg)
    (mixedExposure_ac S x a b δ hx hd hg) z hz
  have B : M*guideWorkJ S.dynamics x a b/(4*Real.pi)=(fifteenCM M)*P.mass := by
    change _=fifteenCM M*P.mu.real univ
    rw [mixed_exposure_mass_eq_guide S x a b δ hx ha.le hb.le hd hg]
    unfold fifteenCM
    field_simp [Real.pi_ne_zero]
    ring
  have Pn : P.response z≠0 := by
    intro n
    have L := E.2.1
    change 1<P.mass/P.response z at L
    norm_num [n] at L
  have J : (M*guideWorkJ S.dynamics x a b/(4*Real.pi))*z/(pairKernelZ S.dynamics M x a b z) =
      P.mass/P.response z := by
    rw [pairKernel_single_shear_measure S M x a b δ z hx hd hg hz.le,B]
    change (fifteenCM M*P.mass)*z/(z*fifteenCM M*P.response z)=_
    field_simp [hz.ne',(fifteenCM_positive M hM).ne',Pn]
  dsimp only
  rw [J]
  exact E

#print axioms actual_positive_shear_spacelike_bracket
#print axioms actual_measured_pair_spacelike_amplification
end
end SAQG.Full.Dynamics
