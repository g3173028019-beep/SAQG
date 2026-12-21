import Dynamics.FractionsJacobiPaths
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The rank-R matrix is the actual compression of multiplication by
t in a measured orthonormal polynomial recurrence. Positivity and the
cutoff error are properties of this compression, not fitted poles. -/
namespace SAQG.Full.Dynamics.Fractions
open Set MeasureTheory Matrix
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

def transformedMoment (μ : Measure ℝ) (n : ℕ) : ℝ := ∫ t,t^n ∂μ

theorem transformedMoment_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1) (n : ℕ) :
    0≤transformedMoment μ n ∧ transformedMoment μ n≤1 := by
  have H : Integrable (fun t : ℝ => t^n) μ := by
    have hI := (continuous_id.pow n).continuousOn.integrableOn_compact (μ:=μ) (isCompact_Icc (a:=(0:ℝ)) (b:=1))
    unfold IntegrableOn at hI
    rw [Measure.restrict_eq_self_of_ae_mem h] at hI
    exact hI
  constructor
  · exact integral_nonneg_of_ae (h.mono (fun t ht => pow_nonneg ht.1 n))
  · have He := integral_mono_ae H (integrable_const (1:ℝ))
      (h.mono (fun t ht => pow_le_one₀ ht.1 ht.2))
    simpa only [transformedMoment,integral_const,probReal_univ,one_smul] using He

/-- A measured recurrence written over all natural indices. If the
measure has finite support, choose polynomials up to its active rank
and set all subsequent entries and functions to zero. -/
structure MeasuredJacobi (μ : Measure ℝ) where
  J : JacobiCoefficients
  p : ℕ→ℝ→ℝ
  active : ℕ→Bool
  p_zero : p 0=1
  zero_active : active 0
  orthonormal : ∀ i j, (∫ t,p i t*p j t ∂μ) =
    if i=j ∧ active i then 1 else 0
  moment_integrable : ∀ n i, Integrable (fun t => t^n*p i t) μ
  pair_integrable : ∀ i j, Integrable (fun t => p i t*p j t) μ
  recurrence : ∀ i,∀ᵐ t ∂μ,t*p i t=J.diagonal i*p i t+J.upper i*p (i+1) t+
    (if i=0 then 0 else J.upper (i-1)*p (i-1) t)

theorem MeasuredJacobi.path_measured_coeff (A : MeasuredJacobi μ) (n i : ℕ) :
    A.J.path n i=∫ t,t^n*A.p i t ∂μ := by
  classical
  induction n generalizing i with
  | zero =>
      have hP : (fun t => t^0*A.p i t)=(fun t => A.p i t*A.p 0 t) := by
        funext t
        rw [A.p_zero]
        simp
      rw [hP,A.orthonormal,JacobiCoefficients.path]
      by_cases hi : i=0
      · subst i; simp [A.zero_active]
      · simp [hi]
  | succ n ih =>
      have hE : (fun t => t^(n+1)*A.p i t) =ᵐ[μ]
          (fun t=>
            (A.J.diagonal i*(t^n*A.p i t)+A.J.upper i*(t^n*A.p (i+1) t))+
              (if i=0 then 0 else A.J.upper (i-1)*(t^n*A.p (i-1) t))) := by
        filter_upwards [A.recurrence i] with t ht
        rw [pow_succ,mul_assoc,ht]
        by_cases hi : i=0
        · simp only [ite_eq_left hi,add_zero]
          ring
        · simp only [ite_eq_right hi]
          ring
      have h1 : Integrable (fun t=>A.J.diagonal i*(t^n*A.p i t)) μ :=
        (A.moment_integrable n i).const_mul _
      have h2 : Integrable (fun t=>A.J.upper i*(t^n*A.p (i+1) t)) μ :=
        (A.moment_integrable n (i+1)).const_mul _
      have h3 : Integrable
          (fun t=>if i=0 then 0 else A.J.upper (i-1)*(t^n*A.p (i-1) t)) μ := by
        by_cases hi : i=0
        · simp [hi]
        · simpa only [ite_eq_right hi] using (A.moment_integrable n (i-1)).const_mul (A.J.upper (i-1))
      have H₁ := integral_add (h1.add h2) h3
      have H₂ := integral_add h1 h2
      simp only [Pi.add_apply] at H₁
      rw [integral_congr_ae hE,H₁,H₂,integral_const_mul,integral_const_mul,←ih i,←ih (i+1)]
      change A.J.step (A.J.path n) i=_
      unfold JacobiCoefficients.step
      by_cases h0 : i=0
      · simp [h0]
      · simp only [ite_eq_right h0,integral_const_mul,←ih (i-1)]

theorem MeasuredJacobi.path_measured_moment (A : MeasuredJacobi μ) (n : ℕ) :
    A.J.path n 0=transformedMoment μ n := by
  rw [A.path_measured_coeff n 0,A.p_zero]
  simp [transformedMoment]

theorem MeasuredJacobi.compressed_moment_order
    (A : MeasuredJacobi μ) (R : ℕ) (hR : 0<R) (n : ℕ) :
    let i : Fin R := ⟨0,hR⟩
    let m := (A.J.cutMatrix R^n *ᵥ firstBasis R) i
    0≤m ∧ m≤transformedMoment μ n ∧ (n<2*R→m=transformedMoment μ n) := by
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := A.J.compressed_first_moments R hR n
  rw [A.path_measured_moment n] at h₁ h₂
  exact ⟨h₀,h₁,h₂⟩

def compressedMoment (J : JacobiCoefficients) (R : ℕ) (hR : 0<R) (n : ℕ) : ℝ :=
  (J.cutMatrix R^n *ᵥ firstBasis R) ⟨0,hR⟩

theorem positive_geometric_moment_tail (m b : ℕ→ℝ) (N : ℕ)
    (q : ℝ) (hq₀ : 0≤q) (hq₁ : q<1)
    (hmono : ∀ j,0≤b j ∧ b j≤m j ∧ m j≤1)
    (hexact : ∀ j<N,b j=m j) :
    0≤(∑' j : ℕ,q^j*m j)-(∑' j : ℕ,q^j*b j) ∧
      (∑' j : ℕ,q^j*m j)-(∑' j : ℕ,q^j*b j)≤q^N/(1-q) := by
  let f := fun j : ℕ => q^j*(m j-b j)
  have hg := summable_geometric_of_lt_one hq₀ hq₁
  have hm : Summable (fun j : ℕ => q^j*m j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hq₀ _) ((hmono j).1.trans (hmono j).2.1))
      (fun j => mul_le_of_le_one_right (pow_nonneg hq₀ _) (hmono j).2.2) hg
  have hb : Summable (fun j : ℕ => q^j*b j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hq₀ _) (hmono j).1)
      (fun j => mul_le_of_le_one_right (pow_nonneg hq₀ _) ((hmono j).2.1.trans (hmono j).2.2)) hg
  have he : (fun j : ℕ=>q^j*m j-q^j*b j)=f := by funext j; simp only [f,mul_sub]
  have hsum : (∑' j : ℕ,q^j*m j)-(∑' j : ℕ,q^j*b j)=∑' j : ℕ,f j := by
    rw [←hm.tsum_sub hb,he]
  have hf : Summable f := he ▸ hm.sub hb
  have hprefix : (∑ j ∈ Finset.range N,f j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [f,hexact j (Finset.mem_range.mp hj),sub_self,mul_zero]
  have htail : (∑' j : ℕ,f j)=(∑' j : ℕ,f (j+N)) := by
    have hh := hf.sum_add_tsum_nat_add N
    rw [hprefix,zero_add] at hh
    exact hh.symm
  rw [hsum]
  refine ⟨tsum_nonneg (fun j => mul_nonneg (pow_nonneg hq₀ _) (sub_nonneg.mpr (hmono j).2.1)),?_⟩
  rw [htail]
  have hfT : Summable (fun j : ℕ=>f (j+N)) := (summable_nat_add_iff N).2 hf
  have hqT : Summable (fun j : ℕ=>q^N*q^j) := hg.mul_left _
  calc
    _≤∑' j : ℕ,q^N*q^j := hfT.tsum_le_tsum (fun j => by
      unfold f
      rw [pow_add,mul_comm (q^j)]
      exact mul_le_of_le_one_right (by positivity)
        (by linarith only [(hmono (j+N)).1,(hmono (j+N)).2.2])) hqT
    _=_ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hq₀ hq₁,div_eq_mul_inv]

theorem MeasuredJacobi.physical_support_cutoff_tail
    (A : MeasuredJacobi μ) [IsProbabilityMeasure μ]
    (support : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1) (R : ℕ) (hR : 0<R)
    (q : ℝ) (hq₀ : 0≤q) (hq₁ : q<1) :
    0≤(∑' j : ℕ,q^j*transformedMoment μ (j+1))-
         (∑' j : ℕ,q^j*compressedMoment A.J R hR (j+1)) ∧
    (∑' j : ℕ,q^j*transformedMoment μ (j+1))-
         (∑' j : ℕ,q^j*compressedMoment A.J R hR (j+1)) ≤ q^(2*R-1)/(1-q) := by
  apply positive_geometric_moment_tail _ _ (2*R-1) q hq₀ hq₁
  · intro j
    have h := A.compressed_moment_order R hR (j+1)
    exact ⟨h.1,h.2.1,(transformedMoment_bounds μ support _).2⟩
  · intro j hj
    exact (A.compressed_moment_order R hR (j+1)).2.2 (by omega)

#print axioms transformedMoment_bounds
#print axioms MeasuredJacobi.path_measured_coeff
#print axioms MeasuredJacobi.path_measured_moment
#print axioms MeasuredJacobi.compressed_moment_order
#print axioms positive_geometric_moment_tail
#print axioms MeasuredJacobi.physical_support_cutoff_tail
end
end SAQG.Full.Dynamics.Fractions
