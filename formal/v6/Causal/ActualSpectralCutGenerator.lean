import Causal.ActualHeightMeshNorm
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The source's reduced cut transport derivative on its actual Fourier
P² domain. Lebesgue domination is in wave norm, not pointwise inversion
of an undamped Fresnel kernel. -/
namespace SAQG.Causal
open MeasureTheory Filter Complex
open scoped Topology
noncomputable section
set_option maxHeartbeats 630000

def squareGeneratorRate (ħ : ℝ) : ℂ := -Complex.I/(2*(ħ:ℂ))

private theorem phase_has_rate (ħ t k : ℝ) :
    HasDerivAt (fun r => phase ħ r k)
      (squareGeneratorRate ħ*(momentumSquareWeight ħ k:ℂ)*phase ħ t k) t := by
  let d : ℝ := -momentumSquareWeight ħ k/(2*ħ)
  have D : HasDerivAt (fun r : ℝ => r*d) (1*d) t := (hasDerivAt_id t).mul_const d
  have E := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t D).mul_const Complex.I).cexp
  have R : (fun r : ℝ => Complex.exp (Complex.ofRealCLM (r*d)*Complex.I))=(fun r => phase ħ r k) := by
    funext r
    change Complex.exp (Complex.ofReal (r*d)*Complex.I)=_
    unfold phase d momentumSquareWeight
    congr 1
    push_cast
    ring
  change HasDerivAt (fun r : ℝ => Complex.exp (Complex.ofRealCLM (r*d)*Complex.I))
    (Complex.exp (Complex.ofRealCLM (t*d)*Complex.I)*(Complex.ofRealCLM (1*d)*Complex.I)) t at E
  rw [R] at E
  have B : Complex.ofRealCLM (1*d)*Complex.I=squareGeneratorRate ħ*(momentumSquareWeight ħ k:ℂ) := by
    change Complex.ofReal (1*d)*Complex.I=_
    unfold d squareGeneratorRate
    push_cast
    ring
  rw [B,congrFun R t,mul_comm (phase ħ t k)] at E
  exact E

private theorem wave_norm_sq_integral_generator (f : Wave) : ‖f‖^2 = ∫ k, ‖f k‖^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) f
  rw [MeasureTheory.L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  exact h.symm

abbrev FourierSquareDomain (ħ : ℝ) (f : Wave) : Prop :=
  MemLp (fun k : ℝ => (momentumSquareWeight ħ k:ℂ)*f k) 2

def FourierSquare (ħ : ℝ) (f : Wave) (H : FourierSquareDomain ħ f) : Wave :=
  H.toLp (fun k => (momentumSquareWeight ħ k:ℂ)*f k)

theorem fourier_step_square_domain (ħ t : ℝ) (f : Wave) (H : FourierSquareDomain ħ f) :
    FourierSquareDomain ħ (fourierStep ħ t f) := by
  have E : (fun k => (momentumSquareWeight ħ k:ℂ)*fourierStep ħ t f k)=ᵐ[volume]
      ⇑(fourierStep ħ t (FourierSquare ħ f H)) := by
    filter_upwards [fourierStep_ae ħ t f,fourierStep_ae ħ t (FourierSquare ħ f H),H.coeFn_toLp] with k j l m
    change _=phase ħ t k*(FourierSquare ħ f H) k at l
    change (FourierSquare ħ f H) k=(momentumSquareWeight ħ k:ℂ)*f k at m
    rw [j,l,m]
    ring
  exact (memLp_congr_ae E).2 (Lp.memLp _)

theorem fourier_step_has_square_generator (ħ t : ℝ) (hh : 0<ħ) (f : Wave) (H : FourierSquareDomain ħ f) :
    HasDerivAt (fun r => fourierStep ħ r f)
      (squareGeneratorRate ħ • fourierStep ħ t (FourierSquare ħ f H)) t := by
  let z := FourierSquare ħ f H
  let d := squareGeneratorRate ħ
  let g := d•fourierStep ħ t z
  let w (k : ℝ) := momentumSquareWeight ħ k
  let M (k : ℝ) := w k*‖f k‖
  let v (s : ℝ) := s⁻¹•(fourierStep ħ (t+s) f-fourierStep ħ t f)
  let a (s k : ℝ) := s⁻¹•((phase ħ (t+s) k-phase ħ t k)*f k)
  let b (k : ℝ) := d * (w k:ℂ) * phase ħ t k * f k
  let E (s k : ℝ) := ‖a s k-b k‖^2
  have hz : ∀ᵐ k ∂volume, z k=(w k:ℂ)*f k := H.coeFn_toLp
  have hg : ∀ᵐ k ∂volume, g k=b k := by
    filter_upwards [Lp.coeFn_smul d (fourierStep ħ t z),fourierStep_ae ħ t z,hz] with k e q h
    change g k=d•fourierStep ħ t z k at e
    rw [e,q,h]
    simp only [b,smul_eq_mul]
    ring
  have hv (s : ℝ) : ∀ᵐ k ∂volume, v s k=a s k := by
    filter_upwards [Lp.coeFn_smul s⁻¹ (fourierStep ħ (t+s) f-fourierStep ħ t f),
      Lp.coeFn_sub (fourierStep ħ (t+s) f) (fourierStep ħ t f),
      fourierStep_ae ħ (t+s) f,fourierStep_ae ħ t f] with k j l q r
    change v s k=s⁻¹•(fourierStep ħ (t+s) f-fourierStep ħ t f) k at j
    rw [j,l]
    change s⁻¹•(fourierStep ħ (t+s) f k-fourierStep ħ t f k)=_
    rw [q,r,← sub_mul]
  have hnorm (s : ℝ) : ‖v s-g‖^2=∫ k, E s k := by
    rw [wave_norm_sq_integral_generator]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (v s) g,hv s,hg] with k j l q
    rw [j]
    change ‖v s k-g k‖^2=E s k
    rw [l,q]
  have hmeas (s : ℝ) : AEStronglyMeasurable (E s) volume := by
    apply AEStronglyMeasurable.congr (f:=fun k => ‖(v s-g) k‖^2)
    · exact ((Lp.aestronglyMeasurable (v s-g)).norm).pow 2
    · filter_upwards [Lp.coeFn_sub (v s) g,hv s,hg] with k j l q
      rw [j]
      change ‖v s k-g k‖^2=E s k
      rw [l,q]
  have Md : ∀ᵐ k ∂volume, ‖z k‖=M k := by
    filter_upwards [hz] with k h
    rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤w k from sq_nonneg _)]
  have hbi : Integrable (fun k => (2*‖d‖*M k)^2) := by
    have I := ((Lp.memLp z : MemLp (fun k => z k) 2 volume).norm.integrable_sq).const_mul ((2*‖d‖)^2)
    apply I.congr
    filter_upwards [Md] with k h
    rw [h]
    ring
  have hd : ‖d‖=(2*ħ)⁻¹ := by
    simp [d,squareGeneratorRate,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,div_eq_mul_inv]
  have nb (k : ℝ) : ‖b k‖=‖d‖*M k := by
    simp only [b,M,norm_mul,phase_norm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0≤w k from sq_nonneg _),mul_assoc,one_mul]
  have na (s k : ℝ) (hs : s≠0) : ‖a s k‖≤‖d‖*M k := by
    have P := phase_lipschitz_on_momentum_square ħ (t+s) t k hh
    rw [add_sub_cancel_left] at P
    simp only [a,norm_smul,norm_mul,Real.norm_eq_abs,abs_inv]
    calc
      _ ≤ |s|⁻¹*((|s|/(2*ħ))*w k*‖f k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right P (norm_nonneg _)) (inv_nonneg.2 (abs_nonneg _))
      _ = _ := by
        rw [hd]
        unfold M
        field_simp [abs_ne_zero.2 hs,hh.ne']
  have J : Tendsto (fun s => ∫ k, E s k) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := by
    have nep : ∀ᶠ s : ℝ in 𝓝[≠] 0, s≠0 := self_mem_nhdsWithin
    have bound : ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ᵐ k ∂volume, ‖E s k‖≤(2*‖d‖*M k)^2 := by
      filter_upwards [nep] with s hs
      filter_upwards [] with k
      have Q := (norm_sub_le (a s k) (b k)).trans (add_le_add (na s k hs) (nb k).le)
      have L : ‖a s k-b k‖≤2*‖d‖*M k := by linarith
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) L 2
    have al : ∀ᵐ k ∂volume, Tendsto (fun s => E s k) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := by
      filter_upwards [] with k
      have A := ((phase_has_rate ħ t k).mul_const (f k)).tendsto_slope_zero
      have Z : (fun s => s⁻¹•(phase ħ (t+s) k*f k-phase ħ t k*f k))=(fun s => a s k) := by
        funext s
        rw [← sub_mul]
      rw [Z] at A
      change Tendsto (fun s => a s k) (𝓝[≠] (0:ℝ)) (𝓝 (b k)) at A
      change Tendsto (fun s => ‖a s k-b k‖^2) _ _
      simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using (A.sub_const (b k)).norm.pow 2
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (fun k => (2*‖d‖*M k)^2) (Eventually.of_forall hmeas) bound hbi al
  apply hasDerivAt_iff_tendsto_slope_zero.2
  change Tendsto v (𝓝[≠] 0) (𝓝 g)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 J (ε^2) (sq_pos_of_pos hε)] with s hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),← hnorm] at hs
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hs

theorem reduced_unitary_has_square_generator (ħ t : ℝ) (hh : 0<ħ)
    (f : Wave) (D : MomentumSquareDomain ħ f) :
    HasDerivAt (fun r => reducedUnitary ħ r f)
      (squareGeneratorRate ħ • reducedUnitary ħ t (physicalMomentumSquare ħ f D)) t := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  have H := fourier_step_has_square_generator ħ t hh (F f) D
  let J := F.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have CJ : (J : Wave→Wave)=(F.symm : Wave→Wave) := by
    simp only [J,ContinuousLinearMap.coe_restrictScalars',LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
  have E := J.hasFDerivAt.comp_hasDerivAt t H
  have JE : J (squareGeneratorRate ħ•fourierStep ħ t (FourierSquare ħ (F f) D))=
      squareGeneratorRate ħ•reducedUnitary ħ t (physicalMomentumSquare ħ f D) := by
    rw [congrFun CJ,map_smul]
    congr 1
    change F.symm _=F.symm (fourierStep ħ t (F (F.symm (FourierSquare ħ (F f) D))))
    rw [F.apply_symm_apply]
  have EJ : ((J : Wave→Wave) ∘ fun r => fourierStep ħ r (F f))=(fun r => reducedUnitary ħ r f) := by
    funext r
    rw [Function.comp_apply,congrFun CJ]
    rfl
  rw [JE,EJ] at E
  exact E

theorem fourier_step_commutes_square (ħ t : ℝ) (f : Wave) (D : FourierSquareDomain ħ f) :
    FourierSquare ħ (fourierStep ħ t f) (fourier_step_square_domain ħ t f D) =
      fourierStep ħ t (FourierSquare ħ f D) := by
  apply Lp.ext
  filter_upwards [(fourier_step_square_domain ħ t f D).coeFn_toLp,
    fourierStep_ae ħ t (FourierSquare ħ f D),D.coeFn_toLp,fourierStep_ae ħ t f] with k j q m l
  change FourierSquare ħ (fourierStep ħ t f) (fourier_step_square_domain ħ t f D) k=
     (momentumSquareWeight ħ k:ℂ)*fourierStep ħ t f k at j
  change (FourierSquare ħ f D) k=(momentumSquareWeight ħ k:ℂ)*f k at m
  rw [j,q,m,l]
  ring

private theorem reduced_unitary_fourier_read (ħ t : ℝ) (f : Wave) :
    Lp.fourierTransformₗᵢ ℝ ℂ (reducedUnitary ħ t f) =
      fourierStep ħ t (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  change (Lp.fourierTransformₗᵢ ℝ ℂ) ((Lp.fourierTransformₗᵢ ℝ ℂ).symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem reduced_unitary_square_domain (ħ t : ℝ) (f : Wave) (D : MomentumSquareDomain ħ f) :
    MomentumSquareDomain ħ (reducedUnitary ħ t f) := by
  unfold MomentumSquareDomain
  rw [reduced_unitary_fourier_read]
  exact fourier_step_square_domain ħ t _ D

theorem reduced_unitary_commutes_square (ħ t : ℝ) (f : Wave) (D : MomentumSquareDomain ħ f) :
    physicalMomentumSquare ħ (reducedUnitary ħ t f) (reduced_unitary_square_domain ħ t f D)=
      reducedUnitary ħ t (physicalMomentumSquare ħ f D) := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  apply F.injective
  rw [reduced_unitary_fourier_read]
  change F (F.symm (FourierSquare ħ (F (reducedUnitary ħ t f)) _)) =
    fourierStep ħ t (F (F.symm (FourierSquare ħ (F f) D)))
  simp only [F.apply_symm_apply]
  apply Lp.ext
  filter_upwards [(reduced_unitary_square_domain ħ t f D).coeFn_toLp,
    (fourier_step_square_domain ħ t (F f) D).coeFn_toLp] with k A B
  rw [← (fourier_step_commutes_square ħ t (F f) D)]
  change FourierSquare ħ (F (reducedUnitary ħ t f)) _ k=
    (momentumSquareWeight ħ k:ℂ)*F (reducedUnitary ħ t f) k at A
  change FourierSquare ħ (fourierStep ħ t (F f)) _ k=
    (momentumSquareWeight ħ k:ℂ)*fourierStep ħ t (F f) k at B
  rw [A,B]
  rw [show F (reducedUnitary ħ t f)=fourierStep ħ t (F f) from reduced_unitary_fourier_read ħ t f]

namespace FacetTransport

theorem actual_refined_cut_has_time_generator (ħ c x p : ℝ) (hh : 0<ħ) (hc : 0<c)
    (X : 0<x) (P : 0<p) (f : Wave) (D : MomentumSquareDomain ħ f) :
    let C := actualRefinementClockCoeff c hc
    let E := (sourceReferenceEquatorRat:ℝ)
    let Z := (sourceReferencePolesRat:ℝ)
    let u := fun y => reducedUnitary ħ (refinedInterval C heightMetricA E Z x y) f
    let t := refinedInterval C heightMetricA E Z x p
    HasDerivAt u (heightRate C heightMetricA E Z p •
      (squareGeneratorRate ħ • physicalMomentumSquare ħ (u p) (reduced_unitary_square_domain ħ t f D))) p := by
  let C := actualRefinementClockCoeff c hc
  let E := (sourceReferenceEquatorRat:ℝ)
  let Z := (sourceReferencePolesRat:ℝ)
  let t := refinedInterval C heightMetricA E Z x p
  have a : 0<heightMetricA := height_metric_a_pos
  have e : 0<E := (sourceReferenceStep c hc).equator_pos
  have K := refined_tangent (C:=C) (a:=heightMetricA) (E:=E) (Z:=Z) a e X P
  have J := (reduced_unitary_has_square_generator ħ t hh f D).scomp p K
  change HasDerivAt (fun y => reducedUnitary ħ (refinedInterval C heightMetricA E Z x y) f)
    (heightRate C heightMetricA E Z p •
      (squareGeneratorRate ħ • physicalMomentumSquare ħ (reducedUnitary ħ t f) (reduced_unitary_square_domain ħ t f D))) p
  rw [reduced_unitary_commutes_square]
  exact J

theorem actual_refined_cut_schrodinger_equation (ħ c x p : ℝ) (hh : 0<ħ) (hc : 0<c)
    (X : 0<x) (P : 0<p) (f : Wave) (D : MomentumSquareDomain ħ f) :
    let C := actualRefinementClockCoeff c hc
    let E := (sourceReferenceEquatorRat:ℝ)
    let Z := (sourceReferencePolesRat:ℝ)
    let u := fun y => reducedUnitary ħ (refinedInterval C heightMetricA E Z x y) f
    let t := refinedInterval C heightMetricA E Z x p
    let v := physicalMomentumSquare ħ (u p) (reduced_unitary_square_domain ħ t f D)
    (-Complex.I*(ħ:ℂ)) • deriv u p+
      (((heightRate C heightMetricA E Z p)/2:ℝ):ℂ)•v=0 := by
  let C := actualRefinementClockCoeff c hc
  let E := (sourceReferenceEquatorRat:ℝ)
  let Z := (sourceReferencePolesRat:ℝ)
  let u := fun y => reducedUnitary ħ (refinedInterval C heightMetricA E Z x y) f
  let t := refinedInterval C heightMetricA E Z x p
  let r := heightRate C heightMetricA E Z p
  let v := physicalMomentumSquare ħ (u p) (reduced_unitary_square_domain ħ t f D)
  have J : HasDerivAt u (r • (squareGeneratorRate ħ • v)) p :=
    actual_refined_cut_has_time_generator ħ c x p hh hc X P f D
  change (-Complex.I*(ħ:ℂ)) • deriv u p+((r/2:ℝ):ℂ)•v=0
  rw [J.deriv,← algebraMap_smul ℂ r]
  simp only [← mul_smul,← add_smul,mul_assoc]
  have Q : (-Complex.I*(ħ:ℂ))*squareGeneratorRate ħ=-(1/2:ℂ) := by
    unfold squareGeneratorRate
    rw [← mul_div_assoc]
    apply (div_eq_iff (show 2*(ħ:ℂ)≠0 from mul_ne_zero (by norm_num) (by exact_mod_cast hh.ne'))).2
    calc
      _ = (ħ:ℂ)*Complex.I^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have G : (-Complex.I*(ħ:ℂ)) *
      ((algebraMap ℝ ℂ r)*squareGeneratorRate ħ)+((r/2:ℝ):ℂ)=0 := by
    simp only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.coe_algebraMap]
    calc
      _ = (r:ℂ)*((-Complex.I*(ħ:ℂ))*squareGeneratorRate ħ+1/2) := by ring
      _ = _ := by rw [Q]; ring
  simp only [mul_assoc] at G
  rw [G,zero_smul]

#print axioms actual_refined_cut_has_time_generator
#print axioms actual_refined_cut_schrodinger_equation
end FacetTransport

#print axioms fourier_step_square_domain
#print axioms fourier_step_has_square_generator
#print axioms reduced_unitary_has_square_generator
end
end SAQG.Causal
