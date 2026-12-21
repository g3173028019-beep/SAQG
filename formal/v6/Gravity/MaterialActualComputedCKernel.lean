import Gravity.MaterialActualMissingContractionAnnihilator
import Gravity.MaterialActualHarmonicReciprocal

/-! Cohesive source bridge: once the actual B_ij decompose in the
physical tangent and nine-normal fields, the computed C cofactor really
has tangential second-form contraction. No separate C-kernel equation
is taken as a hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix
open scoped BigOperators Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

private theorem exchange_row_weight {m : Type*} [Fintype m]
    (C : Fin 4→Fin 4→ℝ) (J : Fin 4→Fin 4→m→ℝ) (W : m→Tangent) :
    (∑ i,∑ j,∑ k,(C i j*J i j k) • W k) =
      ∑ k,(∑ i,∑ j,C i j*J i j k) • W k := by
  simp only [Finset.sum_smul]
  calc
    _ = ∑ i,∑ k,∑ j,(C i j*J i j k) • W k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem kernel_from_physical_spans
    (κ : ℝ) (T : Fin 4→Tangent) (N : Fin 9→Tangent) (B : Fin 4→Fin 4→Tangent)
    (C : Fin 4→Fin 4→ℝ) (c : Fin 4→Fin 4→Fin 4→ℝ)
    (a : Fin 4→Fin 4→Fin 9→ℝ) (ι : Fin 9→Fin 4×Fin 4)
    (nTor : ∀ n i,targetPair κ (N n) (T i)=0)
    (split : ∀ i j,B i j=(∑ k,c i j k • T k)+(∑ k,a i j k • N k))
    (rank : (Matrix.of fun i j=> -2*targetPair κ (N j) (B (ι i).1 (ι i).2)).det≠0)
    (ann : ∀ v : Fin 9→ℝ, targetPair κ (∑ k,v k • N k) (∑ i,∑ j,C i j • B i j)=0) :
    ∃ v : Fin 4→ℝ,(∑ i,∑ j,C i j • B i j)=∑ k,v k • T k := by
  let n := fun a : Fin 9→ℝ=>∑ k,a k • N k
  let t := fun a : Fin 4→ℝ=>∑ k,a k • T k
  let v := fun k=>∑ i,∑ j,C i j*c i j k
  let w := fun k=>∑ i,∑ j,C i j*a i j k
  let Q := ∑ i,∑ j,C i j • B i j
  have Qeq : Q=t v+n w := by
    calc
      Q = (∑ i,∑ j,∑ k,(C i j*c i j k) • T k)+
            (∑ i,∑ j,∑ k,(C i j*a i j k) • N k) := by
        simp only [Q,split,smul_add,Finset.smul_sum,smul_smul,Finset.sum_add_distrib]
      _ = _ := congrArg₂ (·+·) (exchange_row_weight C c T) (exchange_row_weight C a N)
  have orth (b : Fin 9→ℝ) (j : Fin 4) : targetPair κ (n b) (T j)=0 := by
    change targetLowering κ (T j) (∑ k,b k • N k)=0
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_eq_zero (fun i _=>by
      change b i*targetPair κ (N i) (T j)=0
      rw [nTor i j,mul_zero])
  have orth' (b : Fin 9→ℝ) (c : Fin 4→ℝ) : targetPair κ (n b) (t c)=0 := by
    change originalTargetPairLinear κ (n b) (∑ k,c k • T k)=0
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_eq_zero (fun i _=>by
      change c i*targetPair κ (n b) (T i)=0
      rw [orth b i,mul_zero])
  have eqB (i j : Fin 4) : targetPair κ (n w) (B i j)=0 := by
    have A : targetPair κ (n (a i j)) Q=0 := ann _
    rw [Qeq,targetPair_add_right,orth',zero_add] at A
    rw [split i j,targetPair_add_right,orth' w (c i j),zero_add,targetPair_symm]
    exact A
  let M : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun i j=> -2*targetPair κ (N j) (B (ι i).1 (ι i).2)
  have raw (i : Fin 9) : (M*ᵥw) i = -2*targetPair κ (n w) (B (ι i).1 (ι i).2) := by
    let L := targetLowering κ (B (ι i).1 (ι i).2)
    change (∑ k,(-2*L (N k))*w k) = -2*L (∑ k,w k • N k)
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have a0 : M*ᵥw=0 := by
    funext i
    rw [raw,eqB,mul_zero]
    rfl
  have w0 : w=0 := by
    have e : M⁻¹*ᵥ(M*ᵥw)=w := by
      rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr rank),one_mulVec]
    rw [a0,mulVec_zero] at e
    exact e.symm
  refine ⟨v,?_⟩
  change Q=t v
  rw [Qeq,w0]
  simp [n]
  
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_actual_computed_C_kernel_is_tangent
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H}
    (h : AnalyticFieldAt F U Ui q) (d : Fin 4→H) (N : Fin 9→Tangent)
    (c : Fin 4→Fin 4→Fin 4→ℝ) (a : Fin 4→Fin 4→Fin 9→ℝ)
    (nTor : ∀ n i,targetPair κ (N n) (targetVelocity F U Ui (d i) q)=0)
    (split : ∀ i j,secondForm F U Ui (d i) (d j) q =
      (∑ k,c i j k • targetVelocity F U Ui (d k) q)+(∑ k,a i j k • N k))
    (rank : (actualMaterialNineNormalMatrix κ F U Ui q d N).det≠0) :
    let C := actualMaterialMissingArray κ F U Ui q d N
    ∃ v : Fin 4→ℝ,
      (∑ i,∑ j,C i j • secondForm F U Ui (d i) (d j) q) =
        ∑ k,v k • targetVelocity F U Ui (d k) q := by
  intro C
  let B := fun i j=>secondForm F U Ui (d i) (d j) q
  refine kernel_from_physical_spans κ (fun i=>targetVelocity F U Ui (d i) q) N B C
    c a materialNineMetricPair nTor split rank ?_
  intro v
  let L := originalTargetPairLinear κ (∑ k,v k • N k)
  change L (∑ i,∑ j,C i j • B i j)=0
  simp only [map_sum,map_smul,smul_eq_mul]
  exact original_actual_material_computed_C_annihilates_normal_span κ h d N v rank

#print axioms original_actual_computed_C_kernel_is_tangent
end SAQG.Sections.Gravity.MaterialGramConnection
