import Dynamics.MovingShearUVScalar
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Genuine timelike cutoff primitive of the original normalized
two-mass phase space. The threshold Jacobian is proved using cosh,
without assuming the improper endpoint integral. -/
namespace SAQG.Full.Dynamics.MovingShearUVPrimitive
open SAQG.Release.MeasuredAllTimelike MeasureTheory Filter Set
open MovingShearUVScalar
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 780000

private theorem pair_disc_rewrite (m n s : ℝ) :
    pairDiscriminant m n s=(s-(m^2+n^2))^2-(2*m*n)^2 := by
  unfold pairDiscriminant
  ring

def pairNormalizedCutoff (m n U : ℝ) : ℝ :=
  if (m+n)^2<U then Real.arcosh ((U-(m^2+n^2))/(2*m*n)) else 0

theorem original_pair_cutoff_primitive (m n U : ℝ) (M : 0<m) (N : 0<n) :
    (∫ s in Ioo (0:ℝ) U, measuredNormalizedPair m n s/s)=pairNormalizedCutoff m n U := by
  let d := m^2+n^2
  let g := 2*m*n
  let A := (m+n)^2
  have G : 0<g := by unfold g; positivity
  have A0 : 0<A := sq_pos_of_pos (add_pos M N)
  have hA : A=d+g := by unfold A d g; ring
  by_cases p : A<U
  · let r := Real.arcosh ((U-d)/g)
    have hU : 1<(U-d)/g := (lt_div_iff₀ G).2 (by linarith)
    have hr : 0<r := Real.arcosh_pos hU
    let f := fun t : ℝ => d+g*Real.cosh t
    have SM : StrictMonoOn f (Ici (0:ℝ)) := by
      intro x hx y hy h
      exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left (Real.cosh_strictMonoOn hx hy h) G)
    have X : f '' Ioo 0 r=Ioo A U := by
      have L : f 0=A := by simp [f,hA]
      have R : f r=U := by
        unfold f r
        rw [Real.cosh_arcosh hU.le]
        field_simp [G.ne']
        ring
      ext s
      constructor
      · rintro ⟨t,ht,rfl⟩
        rw [← L,← R]
        exact ⟨SM (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.1.le) ht.1,
          SM (mem_Ici.mpr ht.1.le) (mem_Ici.mpr hr.le) ht.2⟩
      · intro hs
        obtain ⟨t,ht,he⟩ := intermediate_value_Icc hr.le
          (show ContinuousOn f (Icc 0 r) from (show Continuous f by unfold f; fun_prop).continuousOn)
          (show s∈Icc (f 0) (f r) by rw [L,R]; exact Ioo_subset_Icc_self hs)
        refine ⟨t,⟨?_,?_⟩,he⟩
        · apply ht.1.lt_of_ne
          intro k
          rw [← k] at he
          exact hs.1.ne (L.symm.trans he)
        · apply ht.2.lt_of_ne
          intro k
          rw [k] at he
          exact hs.2.ne (he.symm.trans R)
    have DF (t : ℝ) (_ : t∈Ioo 0 r) :
        HasDerivWithinAt f (g*Real.sinh t) (Ioo 0 r) t := by
      exact (((Real.hasDerivAt_cosh t).const_mul g).const_add d).hasDerivWithinAt
    have IN : InjOn f (Ioo 0 r) := (SM.mono
      (show Ioo (0:ℝ) r ⊆ Ici 0 from fun _ h=>h.1.le)).injOn
    have J := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo DF IN
      (fun s : ℝ=>(Real.sqrt (pairDiscriminant m n s))⁻¹)
    rw [X] at J
    have R : (∫ s in Ioo A U, (Real.sqrt (pairDiscriminant m n s))⁻¹)=r := by
      rw [J]
      have H : (∫ t in Ioo 0 r, |g*Real.sinh t| •
            (Real.sqrt (pairDiscriminant m n (f t)))⁻¹) =
          ∫ _ in Ioo 0 r, (1:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        have Z : 0<g*Real.sinh t := mul_pos G (Real.sinh_pos_iff.2 ht.1)
        have H' : pairDiscriminant m n (f t)=(g*Real.sinh t)^2 := by
          rw [pair_disc_rewrite]
          change (d+g*Real.cosh t-d)^2-g^2=(g*Real.sinh t)^2
          rw [add_sub_cancel_left]
          calc
            (g*Real.cosh t)^2-g^2=g^2*(Real.cosh t^2-1) := by ring
            _=g^2*(Real.sinh t)^2 := by rw [show Real.cosh t^2-1=Real.sinh t^2
                by linarith [Real.cosh_sq_sub_sinh_sq t]]
            _=(g*Real.sinh t)^2 := by ring
        change |g*Real.sinh t| • (Real.sqrt (pairDiscriminant m n (f t)))⁻¹=(1:ℝ)
        rw [H',Real.sqrt_sq Z.le,abs_of_pos Z,smul_eq_mul,mul_inv_cancel₀ Z.ne']
      rw [H,setIntegral_const,Measure.real,Real.volume_Ioo,sub_zero,
        ENNReal.toReal_ofReal hr.le,smul_eq_mul,mul_one]
    have IND : (fun s : ℝ => measuredNormalizedPair m n s/s) =
          (Ioi A).indicator (fun s : ℝ=>(Real.sqrt (pairDiscriminant m n s))⁻¹) := by
      funext s
      by_cases hs : A<s
      · have SP := A0.trans hs
        have DP : 0 < pairDiscriminant m n s := by
          unfold pairDiscriminant
          exact mul_pos (sub_pos.mpr hs) (sub_pos.mpr
            ((show (m-n)^2≤A by unfold A; nlinarith [mul_pos M N]).trans_lt hs))
        unfold measuredNormalizedPair
        rw [ite_eq_left hs,indicator_of_mem (show s∈Ioi A from hs)]
        field_simp [SP.ne',(Real.sqrt_pos.2 DP).ne']
      · unfold measuredNormalizedPair
        rw [ite_eq_right hs,indicator_of_notMem (show s∉Ioi A from hs),zero_div]
    rw [IND,setIntegral_indicator measurableSet_Ioi,
      show Ioo (0:ℝ) U ∩ Ioi A=Ioo A U by ext s; simp only [mem_inter_iff,mem_Ioo,mem_Ioi]; constructor <;> intro h <;> exact
        (by first | exact ⟨h.2,h.1.2⟩ | exact ⟨⟨A0.trans h.1,h.2⟩,h.1⟩),
      R,pairNormalizedCutoff,ite_eq_left p]
  · rw [pairNormalizedCutoff,ite_eq_right p]
    calc
      (∫ s in Ioo (0:ℝ) U, measuredNormalizedPair m n s/s) =
          ∫ _ in Ioo (0:ℝ) U, (0:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        change measuredNormalizedPair m n s/s=0
        unfold measuredNormalizedPair
        rw [ite_eq_right (fun z=>p (z.trans hs.2)),zero_div]
      _ =0 := integral_zero _ _

#print axioms original_pair_cutoff_primitive
end
end SAQG.Full.Dynamics.MovingShearUVPrimitive
