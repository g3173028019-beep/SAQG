import Quantum.MicroscopicHeat
import Quantum.AnalyticBridge
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.Star.Real

open Matrix Filter Set MeasureTheory Metric
open scoped BigOperators Matrix Kronecker Topology Matrix.Norms.Operator

namespace SAQG.Quantum.CurvatureProperTime

noncomputable section
set_option maxHeartbeats 300000

/-- Field inputs: common scalar Laplace-type normalization and the trace of the
endomorphism measured in units of R. The local a₁ law is the standard geometric
input, not a heat-kernel expansion derived from the ribbon dynamics. -/
def laplaceA1 (rank endoTrace : ℝ) : ℝ := rank/6-endoTrace
def scalarA1 : ℝ := laplaceA1 1 0
def oneFormA1 : ℝ := laplaceA1 4 1
def diracSquareA1 : ℝ := laplaceA1 4 (4/4)
def procaA1 : ℝ := oneFormA1-scalarA1
def signedDiracA1 : ℝ := -diracSquareA1

/-- Scalar; de Rham one-form (tr Ric=R); Proca after its scalar subtraction;
Dirac square (Lichnerowicz term R/4); and Dirac after the Grassmann sign. -/
theorem minimal_operator_weights :
    scalarA1=1/6 ∧ oneFormA1= -(1/3) ∧ diracSquareA1= -(1/3) ∧
      procaA1= -(1/2) ∧ signedDiracA1=1/3 := by
  norm_num [scalarA1,oneFormA1,diracSquareA1,procaA1,signedDiracA1,laplaceA1]

def scalarA0 : ℝ := 1
def procaA0 : ℝ := 4-1
def signedDiracA0 : ℝ := -4

theorem six_physical_heat_weights :
    scalarA0=1 ∧ procaA0=3 ∧ signedDiracA0= -4 ∧
    scalarA1=1/6 ∧ procaA1= -(1/2) ∧ signedDiracA1=1/3 := by
  rcases minimal_operator_weights with ⟨hs,_,_,hp,hd⟩
  exact ⟨rfl,by norm_num [procaA0],rfl,hs,hp,hd⟩

def bothRowFlat (p : ℝ) : ℝ := p*scalarA0+signedDiracA0
def singleRowFlat (p : ℝ) : ℝ := p*procaA0+(p-1)*signedDiracA0
def bothRowCurvature (p : ℝ) : ℝ := p*scalarA1+signedDiracA1
def singleRowCurvature (p : ℝ) : ℝ := p*procaA1+(p-1)*signedDiracA1

theorem row_weights (p : ℝ) :
    bothRowFlat p=p-4 ∧ singleRowFlat p=4-p ∧
      bothRowCurvature p=p/6+1/3 ∧ singleRowCurvature p= -p/2+(p-1)/3 := by
  rcases minimal_operator_weights with ⟨hs,_,_,hp,hd⟩
  simp only [bothRowFlat,singleRowFlat,bothRowCurvature,singleRowCurvature,hs,hp,hd,
    scalarA0,procaA0,signedDiracA0]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem four_arm_weights :
    bothRowFlat 4=0 ∧ singleRowFlat 4=0 ∧
      bothRowCurvature 4=1 ∧ singleRowCurvature 4= -1 := by
  rcases row_weights 4 with ⟨h0,h1,h2,h3⟩
  norm_num at h0 h1 h2 h3
  exact ⟨h0,h1,h2,h3⟩

open SAQG.Quantum.MicroscopicHeat

/-- Per same pole law, at four arms the curve coefficient multiplies the
heat orientation (0,A,B,AB)=(+,-,-,+), not the opposite log orientation. -/
theorem four_arm_curvature_trace (f : ℝ → ℝ → ℝ) (a b : ℝ) :
    bothRowCurvature 4*(f 0 0+f a b)+singleRowCurvature 4*(f a 0+f 0 b) =
      fourArm f a b := by
  obtain ⟨_,_,h0,h1⟩ := four_arm_weights
  rw [h0,h1]
  unfold fourArm
  ring

section Analysis

private theorem integrable_head_tail {f : ℝ → ℝ} (hf : Measurable f)
    {L : ℝ} (hL : Tendsto f (𝓝[>] 0) (𝓝 L))
    (hTail : ∀ c > 0, IntegrableOn f (Ioi c)) :
    IntegrableOn f (Ioi 0) := by
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), dist (f t) L < 1 :=
    hL.eventually (Metric.ball_mem_nhds L zero_lt_one)
  rw [Filter.Eventually,mem_nhdsWithin_iff] at hb
  obtain ⟨c,hc,hsub⟩ := hb
  let d := c/2
  have hd : 0 < d := by dsimp [d]; positivity
  rw [← Ioc_union_Ioi_eq_Ioi hd.le,integrableOn_union]
  refine ⟨?_,hTail d hd⟩
  have hcst : IntegrableOn (fun _ : ℝ => |L|+1) (Ioc 0 d) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine hcst.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ d := ht.2
  have h := hsub (show t ∈ Metric.ball 0 c ∩ Ioi (0:ℝ) from
    ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht0]; dsimp [d] at ht1; linarith,ht0⟩)
  change dist (f t) L < 1 at h
  rw [Real.dist_eq] at h
  rw [Real.norm_eq_abs]
  calc |f t| = |f t-L+L| := by ring_nf
      _ ≤ |f t-L|+|L| := abs_add_le _ _
      _ ≤ |L|+1 := by linarith

private abbrev expPair (a b t : ℝ) : ℝ := t⁻¹*(Real.exp (-a*t)-Real.exp (-b*t))

private theorem expPair_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (expPair a b) (Ioi 0) := by
  have hm : Measurable (expPair a b) := by unfold expPair; fun_prop
  have hda : HasDerivAt (fun t : ℝ => Real.exp (-a*t)) (-a) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul (-a)).exp)
  have hdb : HasDerivAt (fun t : ℝ => Real.exp (-b*t)) (-b) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul (-b)).exp)
  have hL : Tendsto (expPair a b) (𝓝[>] 0) (𝓝 (-a-(-b))) := by
    change Tendsto (fun t => t⁻¹*(Real.exp (-a*t)-Real.exp (-b*t))) _ _
    simpa [smul_eq_mul,neg_mul] using (hda.fun_sub hdb).tendsto_slope_zero_right
  refine integrable_head_tail hm hL fun c hc => ?_
  have h1 := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) c).add
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) c)
  refine (h1.const_mul c⁻¹).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans hc ht
  rw [expPair,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr ht0)]
  apply mul_le_mul (inv_anti₀ hc ht.le) _ (abs_nonneg _) (inv_nonneg.mpr hc.le)
  change |Real.exp (-a*t)-Real.exp (-b*t)| ≤ Real.exp (-a*t)+Real.exp (-b*t)
  simpa [sub_eq_add_neg,abs_of_pos (Real.exp_pos (-a*t)),abs_of_pos (Real.exp_pos (-b*t))] using
    (abs_add_le (Real.exp (-a*t)) (-Real.exp (-b*t)))

private theorem integral_expPair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioi 0, expPair a b t) = Real.log b-Real.log a := by
  have hloc : LocallyIntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hzero : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    have h := ((Real.continuous_exp.comp continuous_neg).continuousAt (x:=0)).tendsto
    simpa [Function.comp_def] using h.mono_left nhdsWithin_le_nhds
  have hinfty : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hint : IntegrableOn (fun x : ℝ => x⁻¹ • (Real.exp (-(a*x))-Real.exp (-(b*x)))) (Ioi 0) := by
    change IntegrableOn (fun x : ℝ => x⁻¹ * (Real.exp (-(a*x))-Real.exp (-(b*x)))) (Ioi 0)
    have h : IntegrableOn (fun x : ℝ => x⁻¹ * (Real.exp (-a*x)-Real.exp (-b*x))) (Ioi 0) :=
      expPair_integrable ha hb
    simpa only [neg_mul] using h
  have h := Frullani.integral_Ioi_eq hloc ha hb hzero hinfty hint
  change (∫ t in Ioi 0, t⁻¹*(Real.exp (-a*t)-Real.exp (-b*t))) = _
  simpa [neg_mul,smul_eq_mul,Real.log_div hb.ne' ha.ne'] using h

/-- Weighted proper-time kernel on positive t and positive auxiliary l. -/
def heatLaplaceKernel (heat : ℝ → ℝ) (t l : ℝ) : ℝ :=
  (heat t/t)*Real.exp (-t*l)

/-- Fubini with absolute integrability. Assumption is only the integrability of
the already-subtracted heat at t⁻², not the desired signed identity. -/
theorem proper_time_fubini (heat : ℝ → ℝ) (hm : Measurable heat)
    (hHeat : IntegrableOn (fun t => heat t/t^2) (Ioi 0)) :
    let μ : Measure ℝ := volume.restrict (Ioi 0)
    Integrable (Function.uncurry (heatLaplaceKernel heat)) (μ.prod μ) ∧
    (∫ l in Ioi 0, (∫ t in Ioi 0, heatLaplaceKernel heat t l)) =
      ∫ t in Ioi 0, heat t/t^2 := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let K := heatLaplaceKernel heat
  have hK : Measurable (Function.uncurry K) := by
    unfold K heatLaplaceKernel Function.uncurry
    fun_prop
  have hIntExp (t : ℝ) (ht : 0 < t) : (∫ l, Real.exp (-t*l) ∂μ)=t⁻¹ := by
    change (∫ l in Ioi 0, Real.exp (-t*l))=_
    rw [integral_exp_mul_Ioi (neg_neg_of_pos ht)]
    simp [div_eq_mul_inv]
  have hOuter : (fun t => ∫ l, ‖K t l‖ ∂μ) =ᵐ[μ] (fun t => ‖heat t/t^2‖) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    simp only [K,heatLaplaceKernel,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [integral_const_mul,hIntExp t ht0,← Real.norm_of_nonneg (inv_nonneg.mpr ht0.le),← norm_mul]
    rw [div_eq_mul_inv,div_eq_mul_inv,pow_two,mul_inv]
    ring_nf
  have hProd : Integrable (Function.uncurry K) (μ.prod μ) := by
    apply (integrable_prod_iff hK.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      change Integrable (fun y => (heat t/t)*Real.exp (-t*y)) μ
      exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos (show 0<t from ht)) 0).const_mul _
    · exact hHeat.norm.congr hOuter.symm
  refine ⟨hProd,?_⟩
  change (∫ l, (∫ t, K t l ∂μ) ∂μ) = ∫ t, heat t/t^2 ∂μ
  rw [← integral_integral_swap hProd]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  change (∫ l, heat t/t*Real.exp (-t*l) ∂μ)=_
  rw [integral_const_mul,hIntExp t ht,div_eq_mul_inv,div_eq_mul_inv,pow_two,mul_inv]
  ring

end Analysis

section Matrix
open NormedSpace

variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem finiteHeat_spectral (A : Matrix J J ℝ) (hA : A.IsHermitian) (t : ℝ) :
    finiteHeat A t = ∑ i, Real.exp (-hA.eigenvalues i*t) := by
  let U := hA.eigenvectorUnitary
  let W : Matrix J J ℝ := U
  let E : Matrix J J ℝ := diagonal (fun i => hA.eigenvalues i)
  have hA' : A=W*E*star W := by
    simpa [E,W,U,Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hW : IsUnit W := Unitary.isUnit_coe
  have hw : W⁻¹ = star W := by
    exact Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self U)
  have ht : t • (-A)=W*(t • (-E))*W⁻¹ := by
    rw [hw,hA']
    simp only [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [finiteHeat,ht,Matrix.exp_conj _ _ hW,hw,Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self U,Matrix.one_mul]
  rw [show t • (-E)=diagonal (fun i => -hA.eigenvalues i*t) by
      ext i j
      by_cases hij : i=j
      · subst j; simp [E,smul_eq_mul,mul_comm]
      · simp [E,hij],
    Matrix.exp_diagonal,Matrix.trace_diagonal]
  simp [Real.exp_eq_exp_ℝ]

private theorem shiftDet_spectral (A : Matrix J J ℝ) (hA : A.IsHermitian) (l : ℝ) :
    (A+l • 1).det = ∏ i, (hA.eigenvalues i+l) := by
  let U := hA.eigenvectorUnitary
  let W : Matrix J J ℝ := U
  let E : Matrix J J ℝ := diagonal (fun i => hA.eigenvalues i)
  have hA' : A=W*E*star W := by
    simpa [E,W,U,Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hW : W*star W=1 := Unitary.coe_mul_star_self U
  have heq : A+l • 1=W*(E+l • 1)*star W := by
    rw [hA',Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hW]
  rw [heq,Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,hW,Matrix.det_one,one_mul]
  have hd : E+l • (1:Matrix J J ℝ)=diagonal (fun i => hA.eigenvalues i+l) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [E]
    · simp [E,hij]
  rw [hd,Matrix.det_diagonal]

/-- For four genuine positive finite squared operators, the opposite-sign
relative log is the 0−A−B+AB heat Laplace transform, pointwise in l≥0. -/
theorem finite_four_heat_log (S₀ Sₐ Sᵦ Sₐᵦ : Matrix J J ℝ)
    (h₀ : S₀.PosDef) (hₐ : Sₐ.PosDef) (hᵦ : Sᵦ.PosDef) (hₐᵦ : Sₐᵦ.PosDef)
    (l : ℝ) (hl : 0 ≤ l) :
    let Δ := fun t => finiteHeat S₀ t-finiteHeat Sₐ t-finiteHeat Sᵦ t+finiteHeat Sₐᵦ t
    (∫ t in Ioi 0, heatLaplaceKernel Δ t l) =
      Real.log (((Sₐ+l • 1).det*(Sᵦ+l • 1).det)/((S₀+l • 1).det*(Sₐᵦ+l • 1).det)) := by
  let a₀ := h₀.isHermitian.eigenvalues
  let aₐ := hₐ.isHermitian.eigenvalues
  let aᵦ := hᵦ.isHermitian.eigenvalues
  let aₐᵦ := hₐᵦ.isHermitian.eigenvalues
  have hp₀ i : 0 < a₀ i+l := add_pos_of_pos_of_nonneg (h₀.eigenvalues_pos i) hl
  have hpₐ i : 0 < aₐ i+l := add_pos_of_pos_of_nonneg (hₐ.eigenvalues_pos i) hl
  have hpᵦ i : 0 < aᵦ i+l := add_pos_of_pos_of_nonneg (hᵦ.eigenvalues_pos i) hl
  have hpₐᵦ i : 0 < aₐᵦ i+l := add_pos_of_pos_of_nonneg (hₐᵦ.eigenvalues_pos i) hl
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F := fun i t => expPair (a₀ i+l) (aₐ i+l) t+expPair (aₐᵦ i+l) (aᵦ i+l) t
  have hF (i) : Integrable (F i) μ :=
    (expPair_integrable (hp₀ i) (hpₐ i)).add (expPair_integrable (hpₐᵦ i) (hpᵦ i))
  have hEq (t : ℝ) :
      heatLaplaceKernel
        (fun t => finiteHeat S₀ t-finiteHeat Sₐ t-finiteHeat Sᵦ t+finiteHeat Sₐᵦ t) t l =
        ∑ i, F i t := by
    rw [heatLaplaceKernel, finiteHeat_spectral S₀ h₀.isHermitian,finiteHeat_spectral Sₐ hₐ.isHermitian,
      finiteHeat_spectral Sᵦ hᵦ.isHermitian,finiteHeat_spectral Sₐᵦ hₐᵦ.isHermitian]
    dsimp only [a₀,aₐ,aᵦ,aₐᵦ,F,expPair]
    simp_rw [show ∀ m : ℝ, -(m+l)*t = -m*t+(-t*l) by intro m; ring,Real.exp_add]
    simp only [mul_sub, Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
    rw [div_eq_mul_inv]
    ring
  change (∫ t in Ioi 0, heatLaplaceKernel
      (fun t => finiteHeat S₀ t-finiteHeat Sₐ t-finiteHeat Sᵦ t+finiteHeat Sₐᵦ t) t l) = _
  simp_rw [hEq]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => hF i)]
  have hFi (i : J) : (∫ t, F i t ∂μ) =
      Real.log (aₐ i+l)-Real.log (a₀ i+l)+(Real.log (aᵦ i+l)-Real.log (aₐᵦ i+l)) := by
    dsimp only [F]
    rw [integral_add (expPair_integrable (hp₀ i) (hpₐ i)) (expPair_integrable (hpₐᵦ i) (hpᵦ i)),
      integral_expPair (hp₀ i) (hpₐ i),integral_expPair (hpₐᵦ i) (hpᵦ i)]
  simp_rw [hFi]
  rw [shiftDet_spectral S₀ h₀.isHermitian,shiftDet_spectral Sₐ hₐ.isHermitian,
    shiftDet_spectral Sᵦ hᵦ.isHermitian,shiftDet_spectral Sₐᵦ hₐᵦ.isHermitian]
  change _ = Real.log (((∏ i, (aₐ i+l))*(∏ i, (aᵦ i+l)))/((∏ i, (a₀ i+l))*(∏ i, (aₐᵦ i+l))))
  have n₀ : (∏ i, (a₀ i+l)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hp₀ i).ne'
  have nₐ : (∏ i, (aₐ i+l)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hpₐ i).ne'
  have nᵦ : (∏ i, (aᵦ i+l)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hpᵦ i).ne'
  have nₐᵦ : (∏ i, (aₐᵦ i+l)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hpₐᵦ i).ne'
  rw [Real.log_div (mul_ne_zero nₐ nᵦ) (mul_ne_zero n₀ nₐᵦ),Real.log_mul nₐ nᵦ,Real.log_mul n₀ nₐᵦ,
    Real.log_prod (fun i _ => (hpₐ i).ne'),Real.log_prod (fun i _ => (hpᵦ i).ne'),
    Real.log_prod (fun i _ => (hp₀ i).ne'),Real.log_prod (fun i _ => (hpₐᵦ i).ne')]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

end Matrix


section RealSupport
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem tensorMass_realHermitian (H : Matrix ι ι ℝ) (h : H.IsHermitian) (e : ι → ℝ)
    (x a b : ℝ) : (tensorMass H e x a b).IsHermitian := by
  have h0 : (G0 : Matrix Copy Copy ℝ)ᴴ=G0 := by simp [G0]
  have hg : (Gr x a b : Matrix Copy Copy ℝ)ᴴ=Gr x a b := by
    ext i j
    cases i <;> cases j <;> simp [Gr,Matrix.conjTranspose_apply]
  have hp : (vecMulVec e e)ᴴ=vecMulVec e e := by
    ext i j
    simp [Matrix.vecMulVec_apply,mul_comm]
  change (tensorMass H e x a b)ᴴ=_
  rw [tensorMass,Matrix.conjTranspose_add,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker,h.eq,h0,hp,hg]

/-- No common eigenframe is assumed: positivity of each individual loaded
square follows from the frozen original-frame determinant at l=0. -/
theorem actual_loaded_square_posDef (H : Matrix ι ι ℝ) (hH : H.PosDef) (e : ι → ℝ)
    (he : ∑ i, e i^2=1) (x a b : ℝ) :
    (tensorMass H e x a b ^ 2).PosDef := by
  let D := tensorMass H e x a b
  let s := SpectralPort.fromSupport H hH e he
  have hs : (D^2).PosSemidef := by
    simpa only [D,(tensorMass_realHermitian H hH.isHermitian e x a b).eq,pow_two] using
      (posSemidef_conjTranspose_mul_self D)
  apply hs.posDef_iff_det_ne_zero.mpr
  have h0 : (tensorMass H e 0 0 0 ^ 2+(0:ℝ) • 1).det ≠ 0 := by
    rw [original_frame_shifted_square_det H hH e he,massAt_zero_load]
    have hd : freeAt s.mass 0 ^ 2+(0:ℝ) • 1 =
        diagonal (fun z : ι×Copy => s.mass z.1^2) := by
      rw [freeAt,pow_two,diagonal_mul_diagonal,zero_smul,add_zero]
      ext ⟨i,c⟩ ⟨j,d⟩
      by_cases h : (i,c)=(j,d)
      · cases h
        cases c <;> simp [grading,pow_two]
      · simp [h]
    change (freeAt s.mass 0 ^ 2+(0:ℝ) • 1).det ≠ 0
    rw [hd,det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro z _
    have := s.positive z.1
    positivity
  have ht : 0 ≤ s.T 0 := by
    rw [s.exact_positive_decomposition 0 le_rfl]
    exact Finset.sum_nonneg fun i _ => div_nonneg (s.w_nonneg i) (by positivity)
  have hload : 0 ≤ signedNormSq x a b := by unfold signedNormSq; positivity
  have hf := original_frame_real_determinant H hH e he x a b 0 le_rfl
  have hh : (tensorMass H e x a b ^ 2+(0:ℝ) • 1).det ≠ 0 := by
    rw [hf]
    exact mul_ne_zero h0 (pow_ne_zero _ (by positivity : (1+signedNormSq x a b*s.T 0) ≠ 0))
  simpa [D] using hh

private theorem finiteHeat_measurable {J : Type*} [Fintype J] [DecidableEq J]
    (S : Matrix J J ℝ) : Measurable (finiteHeat S) :=
  (continuous_iff_continuousAt.mpr fun t => (finiteHeat_hasDeriv S t).continuousAt).measurable

private theorem finiteHeat_bound {J : Type*} [Fintype J] [DecidableEq J]
    (S : Matrix J J ℝ) (hS : S.PosDef) (t : ℝ) (ht : 0 < t) :
    ‖finiteHeat S t‖ ≤ (Fintype.card J : ℝ) := by
  rw [finiteHeat_spectral S hS.isHermitian,Real.norm_eq_abs,abs_of_nonneg
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)]
  calc ∑ i, Real.exp (-hS.isHermitian.eigenvalues i*t)
      ≤ ∑ _ : J, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Real.exp_zero,Real.exp_le_exp]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hS.eigenvalues_pos i).le) ht.le
    _ = _ := by simp

private theorem mixedHeat_measurable (H : Matrix ι ι ℝ) (e : ι → ℝ) (x a b : ℝ) :
    Measurable (microscopicMixedHeat H e x a b) := by
  unfold microscopicMixedHeat fourArm
  exact (((finiteHeat_measurable _).sub (finiteHeat_measurable _)).sub
    (finiteHeat_measurable _)).add (finiteHeat_measurable _)

private theorem four_term_norm_bound (q r s u C : ℝ)
    (hq : ‖q‖ ≤ C) (hr : ‖r‖ ≤ C) (hs : ‖s‖ ≤ C) (hu : ‖u‖ ≤ C) :
    ‖q-r-s+u‖ ≤ 4*C := by
  calc
    ‖q-r-s+u‖ ≤ ‖q-r-s‖+‖u‖ := norm_add_le _ _
    _ ≤ ‖q-r‖+‖s‖+‖u‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ‖q‖+‖r‖+‖s‖+‖u‖ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    _ ≤ C+C+C+C := add_le_add (add_le_add (add_le_add hq hr) hs) hu
    _ = 4*C := by ring

theorem microscopic_heat_over_sq_integrable (H : Matrix ι ι ℝ) (hH : H.PosDef) (e : ι → ℝ)
    (he : ∑ i, e i^2=1) (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntegrableOn (fun t => microscopicMixedHeat H e x a b t/t^2) (Ioi 0) := by
  have hmeas := (mixedHeat_measurable H e x a b).div (measurable_id.pow_const 2)
  refine integrable_head_tail hmeas (microscopicMixedHeat_coefficient H e he x a b hx ha hb)
    (fun c hc => ?_)
  let C : ℝ := Fintype.card (ι×Copy)
  have hi : IntegrableOn (fun t : ℝ => t⁻¹ ^ 2) (Ioi c) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hc).congr_fun ?_ measurableSet_Ioi
    intro t _
    simp
  refine (hi.const_mul (4*C)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans hc ht
  have hB (u v : ℝ) := finiteHeat_bound _ (actual_loaded_square_posDef H hH e he
    (Real.sqrt x) (Real.sqrt u) (Real.sqrt v)) t ht0
  have hheat : ‖microscopicMixedHeat H e x a b t‖ ≤ 4*C :=
    four_term_norm_bound _ _ _ _ C (hB 0 0) (hB a 0) (hB 0 b) (hB a b)
  rw [norm_div,Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖microscopicMixedHeat H e x a b t‖/t^2 ≤ 4*C/t^2 :=
    div_le_div_of_nonneg_right hheat (sq_nonneg _)
  _ = 4*C*t⁻¹^2 := by rw [div_eq_mul_inv,inv_pow]

/-- Direct density identity and genuine absolute integrability at both ends. -/
theorem actual_curvature_proper_time (H : Matrix ι ι ℝ) (hH : H.PosDef) (e : ι → ℝ)
    (he : ∑ i, e i^2=1) (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let s := SpectralPort.fromSupport H hH e he
    let Δ := microscopicMixedHeat H e x a b
    IntegrableOn (mixedLog s x a b) (Ioi 0) ∧
      IntegrableOn (fun t => Δ t/8/t^2) (Ioi 0) ∧
      s.mixedWork x a b = (∫ t in Ioi 0, Δ t/8/t^2) ∧
      s.mixedWork x a b = -(∫ t in Ioi 0, (-Δ t)/8/t^2) := by
  let s := SpectralPort.fromSupport H hH e he
  let Δ := microscopicMixedHeat H e x a b
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hHeat := microscopic_heat_over_sq_integrable H hH e he x a b hx ha hb
  obtain ⟨hProd,hFubini⟩ := proper_time_fubini Δ (mixedHeat_measurable H e x a b) hHeat
  have hpoint l (hl : 0 < l) : (∫ t in Ioi 0, heatLaplaceKernel Δ t l) =
      8*mixedLog s x a b l := by
    rw [← realMixedRelativeLog_bridge H hH e he x a b l hx ha hb hl.le]
    exact finite_four_heat_log _ _ _ _
      (actual_loaded_square_posDef H hH e he _ _ _)
      (actual_loaded_square_posDef H hH e he _ _ _)
      (actual_loaded_square_posDef H hH e he _ _ _)
      (actual_loaded_square_posDef H hH e he _ _ _) l hl.le
  have hAE : (fun l => ∫ t in Ioi 0, heatLaplaceKernel Δ t l) =ᵐ[μ]
      (fun l => 8*mixedLog s x a b l) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with l hl
    exact hpoint l hl
  have h8 : Integrable (fun l => 8*mixedLog s x a b l) μ :=
    hProd.swap.integral_prod_left.congr hAE
  have hlog : IntegrableOn (mixedLog s x a b) (Ioi 0) := by
    have heq : (fun l => (1/8:ℝ)*(8*mixedLog s x a b l)) = mixedLog s x a b := by
      funext l
      ring
    change Integrable (mixedLog s x a b) μ
    rw [← heq]
    exact h8.const_mul (1/8:ℝ)
  have hn : (fun t => Δ t/8/t^2) = fun t => (1/8:ℝ)*(Δ t/t^2) := by
    funext t
    ring
  have hHeatN : IntegrableOn (fun t => Δ t/8/t^2) (Ioi 0) := by
    rw [hn]
    exact hHeat.const_mul _
  have hh := (integral_congr_ae hAE).symm.trans hFubini
  change (∫ l in Ioi 0, 8*mixedLog s x a b l) = ∫ t in Ioi 0, Δ t/t^2 at hh
  rw [integral_const_mul] at hh
  have hPos : s.mixedWork x a b = (∫ t in Ioi 0, Δ t/8/t^2) := by
    rw [hn,integral_const_mul]
    change (∫ l in Ioi 0, mixedLog s x a b l) = _
    linarith
  refine ⟨hlog,hHeatN,hPos,?_⟩
  have hNeg : (fun t => (-Δ t)/8/t^2) = fun t => -(Δ t/8/t^2) := by
    funext t
    ring
  rw [hNeg,integral_neg,neg_neg,hPos]

/-- The Gaussian four-dimensional factor, single curvature insertion t,
per-copy division by 8, and common determinant prefactor ℏ/2. -/
def bulkCurvatureDensity (H : Matrix ι ι ℝ) (e : ι → ℝ) (x a b t : ℝ) : ℝ :=
  let f := fun u v => finiteHeat (tensorMass H e (Real.sqrt x) (Real.sqrt u) (Real.sqrt v)^2) t
  (bothRowCurvature 4*(f 0 0+f a b)+singleRowCurvature 4*(f a 0+f 0 b))/8 *
      t*(((∫ k : Momentum4, Real.exp (-t*radiusSq4 k))/(2*Real.pi)^4)/t)

theorem curvature_density_normalized (H : Matrix ι ι ℝ) (e : ι → ℝ)
    (x a b t : ℝ) (ht : 0 < t) :
    bulkCurvatureDensity H e x a b t =
      (1/(16*Real.pi^2))*(microscopicMixedHeat H e x a b t/8/t^2) := by
  unfold bulkCurvatureDensity
  dsimp only
  rw [four_arm_curvature_trace
    (fun u v => finiteHeat (tensorMass H e (Real.sqrt x) (Real.sqrt u) (Real.sqrt v)^2) t)
    a b,gaussian4_heat_measure t ht]
  change microscopicMixedHeat H e x a b t/8*t*(1/(16*Real.pi^2*t^3))=_
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [ht.ne',hp]

theorem physical_curvature_calibration (H : Matrix ι ι ℝ) (hH : H.PosDef) (e : ι → ℝ)
    (he : ∑ i, e i^2=1) (M hbar x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let s := SpectralPort.fromSupport H hH e he
    IntegrableOn (bulkCurvatureDensity H e x a b) (Ioi 0) ∧
    M*hbar/2*(∫ t in Ioi 0, bulkCurvatureDensity H e x a b t) =
      M*hbar/(32*Real.pi^2)*s.mixedWork x a b ∧
    M*hbar/2*(∫ t in Ioi 0, bulkCurvatureDensity H e x a b t) =
      M*(hbar*s.guideJ x a b)/(4*Real.pi) := by
  let s := SpectralPort.fromSupport H hH e he
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  obtain ⟨_,hInt,hW,_⟩ := actual_curvature_proper_time H hH e he x a b hx ha hb
  have hAE : bulkCurvatureDensity H e x a b =ᵐ[μ]
      (fun t => (1/(16*Real.pi^2))*(microscopicMixedHeat H e x a b t/8/t^2)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact curvature_density_normalized H e x a b t ht
  have hDens := (hInt.const_mul (1/(16*Real.pi^2))).congr hAE.symm
  refine ⟨hDens,?_,?_⟩
  · rw [integral_congr_ae hAE,integral_const_mul,← hW]
    ring
  · rw [integral_congr_ae hAE,integral_const_mul,← hW,SpectralPort.guideJ]
    have hp := Real.pi_pos.ne'
    field_simp
    ring

end RealSupport
end

#print axioms minimal_operator_weights
#print axioms six_physical_heat_weights
#print axioms four_arm_weights
#print axioms four_arm_curvature_trace
#print axioms proper_time_fubini
#print axioms finite_four_heat_log
#print axioms actual_loaded_square_posDef
#print axioms microscopic_heat_over_sq_integrable
#print axioms actual_curvature_proper_time
#print axioms curvature_density_normalized
#print axioms physical_curvature_calibration

end SAQG.Quantum.CurvatureProperTime

