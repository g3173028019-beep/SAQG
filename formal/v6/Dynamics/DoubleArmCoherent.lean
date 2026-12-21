import Dynamics.DoubleArmBinomial

/-! The coherent trial state is an actual spin-1 eigenstate in the
same N-quanta Hilbert space, and the physical hopping potential
j - S₁/ℏ is positive on every finite real state. -/
noncomputable section
open Matrix Set
namespace SAQG.Full.Dynamics.DoubleArm

theorem coherentState_pos (N : ℕ) (i : Fin (N+1)) : 0<coherentState N i := by
  unfold coherentState coherentWeight
  have h : 0<(N.choose i.val:ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  exact Real.sqrt_pos.2 (div_pos h (by positivity))

private theorem hopping_sq (N k : ℕ) :
    (hopping N k)^2 = (((k+1:ℕ):ℝ)*((N-k:ℕ):ℝ))/4 := by
  unfold hopping
  rw [div_pow,Real.sq_sqrt (by positivity)]
  norm_num

private theorem coherent_neighbor_relations (N : ℕ) (i j : Fin (N+1)) (h : i.val+1=j.val) :
    hopping N i.val*coherentState N j = (((N-i.val:ℕ):ℝ)/2)*coherentState N i ∧
    hopping N i.val*coherentState N i = (((i.val+1:ℕ):ℝ)/2)*coherentState N j := by
  let A := ((i.val+1:ℕ):ℝ)
  let B := ((N-i.val:ℕ):ℝ)
  let D := (2:ℝ)^N
  let p := (N.choose i.val:ℝ)
  let q := (N.choose j.val:ℝ)
  have hC : q*A=p*B := by
    unfold q A p B
    rw [← h]
    exact_mod_cast Nat.choose_succ_right_eq N i.val
  have hP : 0≤hopping N i.val := (hopping_pos (by omega : i.val<N)).le
  have hI := (coherentState_pos N i).le
  have hJ := (coherentState_pos N j).le
  have hA : 0≤A := Nat.cast_nonneg _
  have hB : 0≤B := Nat.cast_nonneg _
  constructor
  · apply (sq_eq_sq₀ (mul_nonneg hP hJ) (mul_nonneg (div_nonneg hB (by norm_num : (0:ℝ)≤2)) hI)).1
    rw [mul_pow,mul_pow,hopping_sq,coherentState_sq,coherentState_sq]
    change A*B/4*(q/D)=(B/2)^2*(p/D)
    calc
      _ = (B/(4*D))*(q*A) := by ring
      _ = _ := by rw [hC]; ring
  · apply (sq_eq_sq₀ (mul_nonneg hP hI) (mul_nonneg (div_nonneg hA (by norm_num : (0:ℝ)≤2)) hJ)).1
    rw [mul_pow,mul_pow,hopping_sq,coherentState_sq,coherentState_sq]
    change A*B/4*(p/D)=(A/2)^2*(q/D)
    calc
      _ = (A/(4*D))*(p*B) := by ring
      _ = _ := by rw [← hC]; ring

theorem coherentState_spinOne (N : ℕ) :
    spinOne N *ᵥ coherentState N = spinJ N • coherentState N := by
  funext i
  change (∑ j, spinOne N i j*coherentState N j)=spinJ N*coherentState N i
  let A := (((i.val:ℝ))/2)*coherentState N i
  let B := (((N-i.val:ℕ):ℝ)/2)*coherentState N i
  have hT (j : Fin (N+1)) : spinOne N i j*coherentState N j =
      (if i.val+1=j.val then B else 0)+(if j.val+1=i.val then A else 0) := by
    unfold spinOne
    by_cases h₁ : i.val+1=j.val <;> by_cases h₂ : j.val+1=i.val
    · omega
    · simp only [h₁,h₂,if_true,if_false,add_zero]
      exact (coherent_neighbor_relations N i j h₁).1
    · simp only [h₁,h₂,if_true,if_false,zero_add]
      have H := (coherent_neighbor_relations N j i h₂).2
      rwa [h₂] at H
    · simp [h₁,h₂]
  have hUp : (∑ j : Fin (N+1), if i.val+1=j.val then B else 0)=B := by
    by_cases h : i.val<N
    · let u : Fin (N+1) := ⟨i.val+1,by omega⟩
      rw [Finset.sum_eq_single u]
      · exact if_pos rfl
      · intro j _ hj
        apply if_neg
        intro hj'
        exact hj (Fin.ext hj'.symm)
      · simp
    · have hi : i.val=N := by omega
      have h' (j : Fin (N+1)) : ¬i.val+1=j.val := by omega
      have bz : B=0 := by simp [B,hi]
      simp [h',bz]
  have hDown : (∑ j : Fin (N+1), if j.val+1=i.val then A else 0)=A := by
    by_cases h : (0 : ℕ) < i.val
    · let u : Fin (N+1) := ⟨i.val-1,by omega⟩
      rw [Finset.sum_eq_single u]
      · exact if_pos (by change i.val-1+1=i.val; omega)
      · intro j _ hj
        apply if_neg
        intro hj'
        apply hj
        apply Fin.ext
        change j.val=i.val-1
        omega
      · simp
    · have hi : i.val=0 := by omega
      have h' (j : Fin (N+1)) : ¬j.val+1=i.val := by rw [hi]; omega
      have az : A=0 := by simp [A,hi]
      simp [h',az]
  simp_rw [hT,Finset.sum_add_distrib]
  rw [hUp,hDown]
  unfold A B spinJ
  rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
  ring

theorem spinOne_energy_le (N : ℕ) (w : State N) :
    energy (spinOne N) w≤spinJ N*normSq w := by
  let c := coherentState N
  have hc (i : Fin (N+1)) : 0<c i := coherentState_pos N i
  let H := spinOne N
  have hH (i j : Fin (N+1)) : H i j=H j i := by
    have h := congrFun (congrFun (spinOne_symmetric N) j) i
    exact h
  let K := fun i j => H i j*(c j/c i*w i^2)
  have hRow (i : Fin (N+1)) : (∑ j, K i j)=spinJ N*(w i)^2 := by
    have H' := congrFun (coherentState_spinOne N) i
    change (∑ j, H i j*c j)=spinJ N*c i at H'
    have hK (j : Fin (N+1)) : K i j=(w i^2/c i)*(H i j*c j) := by unfold K; ring
    simp_rw [hK,← Finset.mul_sum,H']
    field_simp [(hc i).ne']
  have hAM (i j : Fin (N+1)) :
      2*(H i j*(w i*w j))≤K i j+K j i := by
    have h := div_nonneg (sq_nonneg (w i*c j-w j*c i)) (mul_nonneg (hc i).le (hc j).le)
    have he : (w i*c j-w j*c i)^2/(c i*c j) =
        c j/c i*w i^2+c i/c j*w j^2-2*w i*w j := by
      field_simp [(hc i).ne',(hc j).ne']
      <;> ring
    rw [he] at h
    have HH := mul_le_mul_of_nonneg_left (show 2*w i*w j≤c j/c i*w i^2+c i/c j*w j^2 from by linarith)
      (spinOne_nonneg N i j)
    change H i j*(2*w i*w j)≤H i j*(c j/c i*w i^2+c i/c j*w j^2) at HH
    unfold K
    rw [← hH i j]
    linarith only [HH]
  have hSum : (∑ i,∑ j, K i j)=spinJ N*normSq w := by
    simp_rw [hRow]
    unfold normSq dotProduct
    rw [Finset.mul_sum]
    simp only [pow_two]
  have hRev : (∑ i,∑ j, K j i)=spinJ N*normSq w := by
    rw [Finset.sum_comm]
    exact hSum
  have hh : (∑ i : Fin (N+1),∑ j : Fin (N+1), 2*(H i j*(w i*w j))) ≤
      ∑ i,∑ j, (K i j+K j i) :=
    Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hAM i j))
  simp_rw [Finset.sum_add_distrib] at hh
  rw [hSum,hRev] at hh
  simp_rw [← Finset.mul_sum] at hh
  have Henergy : energy H w=∑ i,∑ j,H i j*(w i*w j) := by
    unfold energy dotProduct
    apply Finset.sum_congr rfl
    intro i _
    change w i*(∑ j,H i j*w j)=_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← Henergy] at hh
  exact (show energy H w≤spinJ N*normSq w by linarith)

#print axioms coherentState_spinOne
#print axioms spinOne_energy_le
end SAQG.Full.Dynamics.DoubleArm
