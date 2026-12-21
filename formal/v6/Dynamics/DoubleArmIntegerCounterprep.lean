import Dynamics.DoubleArmKinetic

/-! The literal integer-spin S₃=0 preparation of §22. It minimizes
the actual bare quiet energy but measures only half the normalized
direction-1 squared spin. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm

def integerSpinCenter (j : ℕ) : Fin (2*j+1) := ⟨j,by omega⟩

def integerCenterState (j : ℕ) : State (2*j) := Pi.single (integerSpinCenter j) 1

theorem integerCenter_imbalance (j : ℕ) : imbalance (integerSpinCenter j)=0 := by
  unfold imbalance magneticLabel integerSpinCenter spinJ
  push_cast
  rw [show (j:ℝ)-2*(j:ℝ)/2=0 by ring,zero_div]

theorem integerCenterState_normalized (j : ℕ) : normSq (integerCenterState j)=1 := by
  classical
  unfold normSq dotProduct integerCenterState
  simp [Pi.single_apply,Finset.sum_ite_eq']

private theorem middle_right_hop (j : ℕ) : hopping (2*j) j=spinRadius (2*j)/2 := by
  unfold hopping spinRadius spinJ
  rw [show 2*j-j=j by omega]
  push_cast
  congr 1
  congr 1
  ring

private theorem middle_left_hop (j : ℕ) (hj : 0<j) :
    hopping (2*j) (j-1)=spinRadius (2*j)/2 := by
  unfold hopping spinRadius spinJ
  rw [show j-1+1=j by omega,show 2*j-(j-1)=j+1 by omega]
  push_cast
  congr 1
  congr 1
  ring

theorem actual_integer_bare_center_halves_spin_one_squared (j : ℕ) (hj : 0<j) :
    let A := normalizedSpinOne (2*j)
    energy (A*A) (integerCenterState j)=1/2 := by
  classical
  intro A
  let m := integerSpinCenter j
  let l : Fin (2*j+1) := ⟨j-1,by omega⟩
  let r : Fin (2*j+1) := ⟨j+1,by omega⟩
  let v := integerCenterState j
  have hR : spinRadius (2*j)≠0 := (spinRadius_pos (show 0<2*j by omega)).ne'
  have hlr : l≠r := by
    intro e
    have e' := congrArg Fin.val e
    change j-1=j+1 at e'
    omega
  have hA : Aᵀ=A := by simp [A,normalizedSpinOne,spinOne_symmetric]
  have eV (i : Fin (2*j+1)) : (A *ᵥ v) i=A i m := by
    unfold v integerCenterState m
    simp only [Matrix.mulVec_single_one,Matrix.col_apply]
  have eEntry (i : Fin (2*j+1)) : A i m=(if i=l then (1/2:ℝ) else 0)+(if i=r then (1/2:ℝ) else 0) := by
    have hL : i.val+1=m.val ↔ i=l := by
      change i.val+1=j ↔ i=l
      constructor
      · intro h
        exact Fin.ext (show i.val=j-1 by omega)
      · intro h
        subst i
        change j-1+1=j
        omega
    have hU : m.val+1=i.val ↔ i=r := by
      change j+1=i.val ↔ i=r
      constructor
      · exact fun h=>Fin.ext h.symm
      · intro h
        subst i
        rfl
    change (spinRadius (2*j))⁻¹ * spinOne (2*j) i m=_
    unfold spinOne
    simp only [hL,hU]
    by_cases h : i=l
    · subst i
      simp [hlr,middle_left_hop j hj,l]
      field_simp [hR]
    · by_cases h' : i=r
      · subst i
        simp [h,m,integerSpinCenter,middle_right_hop]
        field_simp [hR]
      · simp [h,h']
  have eSq (i : Fin (2*j+1)) : (A i m)^2 =
      (if i=l then (1/4:ℝ) else 0)+(if i=r then (1/4:ℝ) else 0) := by
    rw [eEntry]
    by_cases h : i=l
    · subst i
      norm_num [hlr]
    · by_cases h' : i=r <;> norm_num [h,h',Ne.symm hlr]
  change energy (A*A) v=1/2
  have hB : energy (A*A) v=normSq (A *ᵥ v) := by
    unfold energy normSq
    rw [← Matrix.mulVec_mulVec]
    simpa only [hA] using Matrix.dotProduct_transpose_mulVec A v (A *ᵥ v)
  rw [hB]
  unfold normSq dotProduct
  simp_rw [← pow_two,eV,eSq,Finset.sum_add_distrib]
  norm_num [Finset.sum_ite_eq']

theorem actual_integer_center_minimizes_bare_guide (P : GuideSupport) (j : ℕ)
    (ν L X a b d : ℝ) (hj : 0<j) (hν : 0≤ν) (hL : 0≤L)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ k ∈ P.levels, d≤k.mass^2) :
    let B := Matrix.diagonal (quietPotential P (2*j) ν L X a b)
    energy B (integerCenterState j)=0 ∧ ∀ ψ : State (2*j), 0≤energy B ψ := by
  intro B
  have hQ (i : Fin (2*j+1)) : 0≤quietPotential P (2*j) ν L X a b i := by
    have hN : 0<2*j := by omega
    have hz : |imbalance i|≤1 := by
      have h := imbalance_sq_lt_one hN i
      by_contra! hh
      have h' := pow_lt_pow_left₀ hh (zero_le_one : (0:ℝ)≤1) (by norm_num : (2:ℕ)≠0)
      rw [sq_abs,one_pow] at h'
      linarith
    obtain ⟨hp,hbound,_,_,_⟩ := actual_split_guide_and_reserve P X a b d (imbalance i) hX ha hb hd hg hz
    have h : 0≤splitWork P X a b (imbalance i)-guideWorkJ P X a b :=
      (mul_nonneg hp.le (sq_nonneg _)).trans hbound
    unfold quietPotential
    exact mul_nonneg (mul_nonneg (mul_nonneg hν (spinJ_pos hN).le) hL) h
  have hC : quietPotential P (2*j) ν L X a b (integerSpinCenter j)=0 := by
    unfold quietPotential
    rw [integerCenter_imbalance]
    unfold splitWork
    simp only [mul_zero,add_zero,sub_zero]
    ring
  have hE (ψ : State (2*j)) :
      energy B ψ=∑ i, quietPotential P (2*j) ν L X a b i*(ψ i)^2 := by
    unfold energy B dotProduct
    simp only [Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  constructor
  · rw [hE]
    unfold integerCenterState
    rw [Finset.sum_eq_single (integerSpinCenter j)]
    · rw [hC,zero_mul]
    · intro i _ hi
      simp [hi]
    · simp
  · intro ψ
    rw [hE]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hQ i) (sq_nonneg _)

#print axioms integerCenterState_normalized
#print axioms actual_integer_bare_center_halves_spin_one_squared
#print axioms actual_integer_center_minimizes_bare_guide
end SAQG.Full.Dynamics.DoubleArm
