import Release.WeightedVolterraEstimate
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! A joint, bounded-profile Picard contraction on one prescribed
compact time slab. The parameter space itself may be noncompact and
the operator norms may grow unboundedly there. The weight is chosen
continuously parameter-by-parameter so the contraction stays 1/2. -/
namespace SAQG.Release.WeightedVolterra
open Set MeasureTheory BoundedContinuousFunction
open scoped Interval Topology NNReal
noncomputable section
set_option maxHeartbeats 1600000

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : ℝ}

structure SlabData (P E : Type*) [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) where
  time_nonneg : 0≤T
  coeff : C(P × Icc (0:ℝ) T,E→L[ℝ]E)
  majorant : C(P,ℝ)
  majorant_pos : ∀ p, 0<majorant p
  coeff_bound : ∀ z, ‖coeff z‖≤majorant z.1

namespace SlabData

variable (D : SlabData P E T)

def clip (z : P × ℝ) : P × Icc (0:ℝ) T :=
  (z.1,projIcc 0 T D.time_nonneg z.2)

theorem continuous_clip : Continuous D.clip :=
  continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)

def input (F : (P × Icc (0:ℝ) T) →ᵇ E) (z : P × ℝ) : E :=
  D.coeff (D.clip z) (Real.exp (2*D.majorant z.1*z.2) • F (D.clip z))

theorem continuous_input (F : (P × Icc (0:ℝ) T) →ᵇ E) : Continuous (D.input F) := by
  unfold input
  apply (D.coeff.continuous.comp D.continuous_clip).clm_apply
  have hc : Continuous (fun z : P×ℝ => 2*D.majorant z.1*z.2) := by fun_prop
  exact (Real.continuous_exp.comp hc).smul (F.continuous.comp D.continuous_clip)

abbrev Profile (P E : Type*) [TopologicalSpace P] [NormedAddCommGroup E] (T : ℝ) :=
  (P × Icc (0:ℝ) T) →ᵇ E

def linearRaw (F : Profile P E T) (z : P × Icc (0:ℝ) T) : E :=
  Real.exp (-(2*D.majorant z.1*(z.2:ℝ))) • ∫ s in 0..(z.2:ℝ), D.input F (z.1,s)

theorem raw_norm_le (F : Profile P E T) (z : P × Icc (0:ℝ) T) :
    ‖D.linearRaw F z‖≤‖F‖/2 := by
  apply weighted_integral_half (D.majorant z.1) ‖F‖ (z.2:ℝ)
    (D.majorant_pos _) (norm_nonneg _) z.2.2.1
  intro s _
  let Y := D.clip (z.1,s)
  let e := Real.exp (2*D.majorant z.1*s)
  have he : 0≤e := (Real.exp_pos _).le
  have hM : 0≤D.majorant z.1 := (D.majorant_pos _).le
  change ‖D.coeff Y (e • F Y)‖≤D.majorant z.1*‖F‖*e
  calc
    _ ≤ ‖D.coeff Y‖*‖e • F Y‖ := (D.coeff Y).le_opNorm _
    _ = ‖D.coeff Y‖*(e*‖F Y‖) := by rw [norm_smul,Real.norm_of_nonneg he]
    _ ≤ D.majorant z.1*(e*‖F‖) :=
      mul_le_mul (D.coeff_bound Y) (mul_le_mul_of_nonneg_left (F.norm_coe_le_norm Y) he)
        (mul_nonneg he (norm_nonneg _)) hM
    _ = _ := by ring

variable [FirstCountableTopology P] [LocallyCompactSpace P] [CompleteSpace E]

theorem continuous_raw (F : Profile P E T) : Continuous (D.linearRaw F) := by
  have ht : Continuous (fun z : P × Icc (0:ℝ) T => (z.1,(z.2:ℝ))) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hc := (continuous_primitive (D.input F) (D.continuous_input F)).comp ht
  unfold linearRaw
  have h : Continuous (fun z : P×Icc (0:ℝ) T =>
      -(2*D.majorant z.1*(z.2:ℝ))) := by fun_prop
  exact (Real.continuous_exp.comp h).smul hc

def linearStep (F : Profile P E T) : Profile P E T :=
  mkOfBound ⟨D.linearRaw F,D.continuous_raw F⟩ (2*(‖F‖/2))
    (dist_le_two_norm' (D.raw_norm_le F))

theorem linearStep_norm (F : Profile P E T) : ‖D.linearStep F‖≤‖F‖/2 :=
  (BoundedContinuousFunction.norm_le (by positivity)).2 (D.raw_norm_le F)

theorem step_sub (F G : Profile P E T) : D.linearStep F-D.linearStep G=D.linearStep (F-G) := by
  ext z
  change D.linearRaw F z-D.linearRaw G z=D.linearRaw (F-G) z
  have hf (R : Profile P E T) : IntervalIntegrable (fun s=>D.input R (z.1,s)) volume 0 z.2 :=
    ((D.continuous_input R).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  unfold linearRaw
  rw [← smul_sub,← intervalIntegral.integral_sub (hf F) (hf G)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp [input,smul_sub]

def offsetRaw (x : E) (z : P × Icc (0:ℝ) T) : E :=
  Real.exp (-(2*D.majorant z.1*(z.2:ℝ))) • x

omit [FirstCountableTopology P] [LocallyCompactSpace P] [CompleteSpace E] in
theorem offset_norm_le (x : E) (z : P × Icc (0:ℝ) T) : ‖D.offsetRaw x z‖≤‖x‖ := by
  unfold offsetRaw
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (by linarith [D.majorant_pos z.1]) z.2.2.1))

def offset (x : E) : Profile P E T :=
  mkOfBound ⟨D.offsetRaw x, by unfold offsetRaw; fun_prop⟩ (2*‖x‖)
    (dist_le_two_norm' (D.offset_norm_le x))

def iterateProfile (x : E) (F : Profile P E T) : Profile P E T :=
  D.offset x + D.linearStep F

theorem half_contracts (x : E) :
    ContractingWith (1/2 : ℝ≥0) (D.iterateProfile x) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro F G
  rw [dist_eq_norm,dist_eq_norm]
  have he : D.iterateProfile x F-D.iterateProfile x G=D.linearStep F-D.linearStep G := by
    unfold iterateProfile
    abel
  rw [he,D.step_sub]
  simpa [div_eq_mul_inv,mul_comm] using D.linearStep_norm (F-G)

theorem joint_linear_slab (x : E) :
    ∃ U : P × ℝ→E, Continuous U ∧ (∀ p, U (p,0)=x) ∧
      ∀ p t (ht : t∈Icc (0:ℝ) T),
        HasDerivAt (fun s => U (p,s))
          (D.coeff (p,⟨t,ht⟩) (U (p,t))) t := by
  let F := ContractingWith.fixedPoint (D.iterateProfile x) (D.half_contracts x)
  have hF : D.iterateProfile x F=F := (D.half_contracts x).fixedPoint_isFixedPt
  let U := fun z : P×ℝ => x + ∫ s in 0..z.2, D.input F (z.1,s)
  have hc : Continuous U := continuous_const.add (continuous_primitive _ (D.continuous_input F))
  have hU (p : P) (t : ℝ) (ht : t∈Icc (0:ℝ) T) :
      D.input F (p,t) = D.coeff (p,⟨t,ht⟩) (U (p,t)) := by
    have hP := congrArg (fun R : Profile P E T => R (p,⟨t,ht⟩)) hF
    change D.offsetRaw x (p,⟨t,ht⟩)+D.linearRaw F (p,⟨t,ht⟩)=F (p,⟨t,ht⟩) at hP
    have hP' : Real.exp (-(2*D.majorant p*t)) • U (p,t)=F (p,⟨t,ht⟩) := by
      dsimp only [U,offsetRaw,linearRaw] at *
      rw [smul_add]
      exact hP
    unfold input
    have hclip : D.clip (p,t)=(p,⟨t,ht⟩) := by simp [clip,projIcc_of_mem D.time_nonneg ht]
    rw [hclip,← hP',smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  refine ⟨U,hc,fun p => by simp [U],?_⟩
  intro p t ht
  have hf : Continuous (fun s => D.input F (p,s)) :=
    (D.continuous_input F).comp (continuous_const.prodMk continuous_id)
  have H := (hf.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x
  rwa [hU p t ht] at H

#print axioms half_contracts
#print axioms joint_linear_slab
end SlabData
end
end SAQG.Release.WeightedVolterra
