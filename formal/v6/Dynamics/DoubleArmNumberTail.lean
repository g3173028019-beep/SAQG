import Dynamics.DoubleArmRotatedTop
import Dynamics.DoubleArmLowLadder
import Dynamics.DoubleArmGroundBounds
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Number-coordinate tightness for the actual finite-spin model.
The original magnetic norm is preserved by the complete polarized
basis, and H_load bounds its high-number tail at fixed positive
exchange. This is not yet the min–max limit for the oscillator. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1800000

theorem rotated_top_norm_eq_previous (N : ℕ) (hN : 0 < N) :
    let l : Fin (N+1) := ⟨N-1,by omega⟩
    let t : Fin (N+1) := ⟨N,by omega⟩
    normSq (rotatedMagneticState N l)=normSq (rotatedMagneticState N t) := by
  intro l t
  let u := rotatedMagneticState N l
  let v := rotatedMagneticState N t
  let Z := spinThree N
  have hZ : Zᵀ=Z := by simp [Z,spinThree]
  have hlN : l.val < N := by change N-1 < N; omega
  have hC : 0 < hopping N l.val := hopping_pos hlN
  have HT := rotatedMagneticState_direction_three_top N hN
  change Z *ᵥ v=-((hopping N l.val) • u) at HT
  have hR : u⬝ᵥ(Z *ᵥ v)=-(hopping N l.val*normSq u) := by
    rw [HT,dotProduct_neg,dotProduct_smul,smul_eq_mul]
    rfl
  have hL : v⬝ᵥ(Z *ᵥ u)=-(hopping N l.val*normSq v) := by
    by_cases hz : l.val=0
    · let z : Fin (N+1) := 0
      let s : Fin (N+1) := ⟨1,by omega⟩
      have ez : z=l := Fin.ext (by simpa [z] using hz.symm)
      have es : s=t := Fin.ext (by change 1=N; change N-1=0 at hz; omega)
      have H := rotatedMagneticState_direction_three_zero N hN
      change Z *ᵥ rotatedMagneticState N z=-((hopping N 0) • rotatedMagneticState N s) at H
      rw [ez,es] at H
      change Z *ᵥ u=-((hopping N 0) • v) at H
      rw [H,dotProduct_neg,dotProduct_smul,smul_eq_mul,hz]
      rfl
    · have hl₀ : 0 < l.val := Nat.pos_of_ne_zero hz
      let a : Fin (N+1) := ⟨l.val-1,by omega⟩
      let b : Fin (N+1) := ⟨l.val+1,by omega⟩
      have hb : b=t := Fin.ext (by change N-1+1=N; omega)
      have ha : t≠a := by
        intro e
        have e' := congrArg Fin.val e
        change N=N-1-1 at e'
        omega
      have H := rotatedMagneticState_direction_three_interior N l hl₀ hlN
      change Z *ᵥ u=-((hopping N a.val) • rotatedMagneticState N a+
        (hopping N l.val) • rotatedMagneticState N b) at H
      rw [hb] at H
      change Z *ᵥ u=-((hopping N a.val) • rotatedMagneticState N a+(hopping N l.val) • v) at H
      rw [H,dotProduct_neg,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
      have e : v⬝ᵥrotatedMagneticState N a=0 := rotatedMagneticState_distinct_orthogonal N t a ha
      rw [e,mul_zero,zero_add]
      rfl
  have H := Matrix.dotProduct_transpose_mulVec Z u v
  rw [hZ,hR,hL] at H
  exact mul_left_cancel₀ hC.ne' (neg_injective H)

theorem rotatedUnitState_unit_complete (N : ℕ) (hN : 0 < N) (i : Fin (N+1)) :
    normSq (rotatedUnitState N i)=1 := by
  by_cases h : i.val < N
  · exact rotatedUnitState_unit_low N i h
  · let l : Fin (N+1) := ⟨N-1,by omega⟩
    let t : Fin (N+1) := ⟨N,by omega⟩
    have ht : i=t := Fin.ext (by have := i.isLt; change i.val=N; omega)
    have hl : l.val < N := by change N-1 < N; omega
    have HH := (rotated_top_norm_eq_previous N hN).symm.trans
      (rotated_low_norm_is_vacuum_norm N l.val hl)
    change normSq (rotatedMagneticState N t)=normSq (rotatedMagneticState N 0) at HH
    rw [← ht] at HH
    have hp := rotated_vacuum_norm_pos N
    unfold rotatedUnitState
    rw [normSq_scale,inv_pow,Real.sq_sqrt hp.le,HH,inv_mul_cancel₀ hp.ne']

def polarizedSpinMatrix (N : ℕ) : RealLoad N := fun i j => rotatedUnitState N j i

theorem polarizedSpinMatrix_orthogonal (N : ℕ) (hN : 0 < N) :
    (polarizedSpinMatrix N)ᵀ*polarizedSpinMatrix N=1 := by
  classical
  ext i j
  have e : ((polarizedSpinMatrix N)ᵀ*polarizedSpinMatrix N) i j=
      rotatedUnitState N i⬝ᵥrotatedUnitState N j := rfl
  rw [e,Matrix.one_apply]
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl]
    exact rotatedUnitState_unit_complete N hN i
  · rw [ite_eq_right h,rotatedUnitState_distinct_orthogonal N i j h]

private theorem polarizedSpinMatrix_intertwines (N : ℕ) :
    spinOne N*polarizedSpinMatrix N =
      polarizedSpinMatrix N*Matrix.diagonal (fun i=>spinJ N-(i.val:ℝ)) := by
  classical
  ext i j
  have h := congrFun (actual_low_rotated_number N j) i
  have e : (spinOne N*polarizedSpinMatrix N) i j=
      (spinOne N *ᵥ rotatedUnitState N j) i := rfl
  rw [e,h,Matrix.mul_diagonal]
  change (spinJ N-(j.val:ℝ))*rotatedUnitState N j i=
    rotatedUnitState N j i*(spinJ N-(j.val:ℝ))
  ring

def polarizedNumberCoordinates (N : ℕ) (v : State N) : State N :=
  (polarizedSpinMatrix N)ᵀ *ᵥ v

theorem actual_polarized_deficit_is_number (N : ℕ) (hN : 0 < N) (v : State N) :
    spinJ N*normSq v-energy (spinOne N) v=
      ∑ i : Fin (N+1), (i.val:ℝ)*(polarizedNumberCoordinates N v i)^2 := by
  let A := polarizedSpinMatrix N
  let u := polarizedNumberCoordinates N v
  let D := Matrix.diagonal (fun i : Fin (N+1) => spinJ N-(i.val:ℝ))
  have hA : Aᵀ*A=1 := polarizedSpinMatrix_orthogonal N hN
  have hA' : A*Aᵀ=1 := mul_eq_one_comm.mp hA
  have hv : v=A *ᵥ u := by
    unfold u polarizedNumberCoordinates
    change _=A *ᵥ (Aᵀ *ᵥ v)
    rw [Matrix.mulVec_mulVec,hA',Matrix.one_mulVec]
  have hM (s t : State N) : (A *ᵥ s)⬝ᵥ(A *ᵥ t)=s⬝ᵥt := by
    calc
      _ = (A *ᵥ t)⬝ᵥ(A *ᵥ s) := dotProduct_comm _ _
      _ = s⬝ᵥ(Aᵀ *ᵥ (A *ᵥ t)) := (Matrix.dotProduct_transpose_mulVec A s (A *ᵥ t)).symm
      _ = _ := by rw [Matrix.mulVec_mulVec,hA,Matrix.one_mulVec]
  have hn : normSq v=normSq u := by
    unfold normSq
    rw [hv,hM]
  have hE : energy (spinOne N) v=energy D u := by
    unfold energy
    rw [hv,Matrix.mulVec_mulVec]
    change (A *ᵥ u)⬝ᵥ((spinOne N*A) *ᵥ u)=_
    rw [polarizedSpinMatrix_intertwines,← Matrix.mulVec_mulVec]
    exact hM u (D *ᵥ u)
  rw [hn,hE]
  unfold normSq energy D dotProduct
  change spinJ N*(∑ i,u i*u i)-(∑ i,u i*(Matrix.diagonal (fun i=>spinJ N-(i.val:ℝ)) *ᵥ u) i)=
    ∑ i : Fin (N+1),(i.val:ℝ)*(u i)^2
  simp only [Matrix.mulVec_diagonal]
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actual_finite_polarized_number_tail (P : GuideSupport) (N k : ℕ)
    (ν L X a b d ħ Ω E : ℝ) (v : State N)
    (hN : 0 < N) (hk : 0 < k) (hν : 0 ≤ ν) (hL : 0 ≤ L) (hX : 0 < X)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hħ : 0<ħ) (hΩ : 0<Ω)
    (hg : ∀ j ∈ P.levels,d ≤ j.mass^2)
    (hE : energy (loadHamiltonian P N ν L X a b ħ Ω) v ≤ E) :
    (∑ i ∈ (Finset.univ : Finset (Fin (N+1))).filter (fun i=>k ≤ i.val),
      (polarizedNumberCoordinates N v i)^2) ≤ E/(ħ*Ω*(k:ℝ)) := by
  let u := polarizedNumberCoordinates N v
  let A := (Finset.univ : Finset (Fin (N+1))).filter (fun i=>k ≤ i.val)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have H := actual_guide_imbalance_energy_envelope P N ν L X a b d hN hν hL hX ha hb hd hg v
  have hm : 0 ≤ imbalanceMoment v 2 := Finset.sum_nonneg (fun i _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hQ : 0 ≤ ∑ i,quietPotential P N ν L X a b i*(v i)^2 :=
    le_trans (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hν (spinJ_pos hN).le) hL) H.1.le) hm) H.2.2.1
  have hEN : (ħ*Ω)*(∑ i : Fin (N+1), (i.val:ℝ)*(u i)^2) ≤ E := by
    rw [load_energy_split,actual_polarized_deficit_is_number N hN v] at hE
    exact (le_add_of_nonneg_left hQ).trans hE
  have hTail : (k:ℝ)*(∑ i ∈ A,(u i)^2) ≤ ∑ i : Fin (N+1),(i.val:ℝ)*(u i)^2 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ A,(i.val:ℝ)*(u i)^2 := by
        refine Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast (Finset.mem_filter.mp hi).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _=>by positivity)
  change (∑ i ∈ A,(u i)^2) ≤ E/(ħ*Ω*(k:ℝ))
  apply (le_div_iff₀ (by positivity : 0<ħ*Ω*(k:ℝ))).2
  have hT := (mul_le_mul_of_nonneg_left hTail (by positivity : 0 ≤ ħ*Ω)).trans hEN
  nlinarith only [hT]

#print axioms rotated_top_norm_eq_previous
#print axioms polarizedSpinMatrix_orthogonal
#print axioms actual_polarized_deficit_is_number
#print axioms actual_finite_polarized_number_tail
end SAQG.Full.Dynamics.DoubleArm
