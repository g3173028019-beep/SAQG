import Dynamics.DoubleArmFiniteSpinLie
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! §19, main.tex 5703–5753 and 5798–5815. The preparation uses
the original magnetic representation, the actual equal-j singlet
and a common readout label in the two legs. The half-unit and the
conditional field vacua are preparation choices, not dynamical laws. -/
namespace SAQG.Full.Dynamics.Fractions
open Matrix SAQG.Full.Dynamics.DoubleArm
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1150000

def symmetricExposure {N : ℕ} (r : Fin (N+1)) : ℝ :=
  ((r.val:ℝ)+1/2)/((N:ℝ)+1)

theorem symmetricExposure_eq_magnetic {N : ℕ} (r : Fin (N+1)) :
    symmetricExposure r=1/2+magneticLabel r/((N:ℝ)+1) := by
  unfold symmetricExposure magneticLabel spinJ
  field_simp
  ring

theorem symmetricExposure_eq_schwinger_actions {N : ℕ} (r : Fin (N+1)) :
    symmetricExposure r=((r.val:ℝ)+1/2)/((r.val:ℝ)+((N-r.val:ℕ):ℝ)+1) := by
  have h : r.val≤N := Nat.le_of_lt_succ r.isLt
  have hs : (r.val:ℝ)+((N-r.val:ℕ):ℝ)=(N:ℝ) := by exact_mod_cast Nat.add_sub_of_le h
  unfold symmetricExposure
  rw [hs]

theorem symmetricExposure_is_strict {N : ℕ} (r : Fin (N+1)) :
    0<symmetricExposure r ∧ symmetricExposure r<1 := by
  unfold symmetricExposure
  have h : (r.val:ℝ)≤(N:ℝ) := by exact_mod_cast Nat.le_of_lt_succ r.isLt
  exact ⟨by positivity,(div_lt_one₀ (by positivity)).2 (by linarith)⟩

def singletCoefficient (N : ℕ) (r : Fin (N+1)) : ℝ :=
  (-1:ℝ)^r.val*(Real.sqrt ((N:ℝ)+1))⁻¹

def preparedSinglet (N : ℕ) : RealLoad N :=
  fun i j => if j=Fin.rev i then singletCoefficient N i else 0

theorem singletCoefficient_square (N : ℕ) (r : Fin (N+1)) :
    singletCoefficient N r^2=((N:ℝ)+1)⁻¹ := by
  have hs : ((-1:ℝ)^r.val)^2=1 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
  unfold singletCoefficient
  rw [mul_pow,hs,one_mul,inv_pow,Real.sq_sqrt (by positivity)]

theorem preparedSinglet_reduced_left (N : ℕ) :
    preparedSinglet N*(preparedSinglet N)ᵀ=((N:ℝ)+1)⁻¹ • (1:RealLoad N) := by
  classical
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply]
  simp only [Matrix.transpose_apply,preparedSinglet,smul_eq_mul]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · rw [ite_eq_left rfl]
    by_cases h : i=j
    · subst j
      rw [ite_eq_left rfl,Matrix.one_apply_eq,mul_one,←pow_two,singletCoefficient_square]
    · have hn : Fin.rev i≠Fin.rev j := fun e => h (by simpa only [Fin.rev_rev] using congrArg Fin.rev e)
      rw [ite_eq_right hn,Matrix.one_apply_ne h,mul_zero,mul_zero]
  · intro k _ hk
    rw [ite_eq_right hk,zero_mul]
  · simp

theorem preparedSinglet_normalized (N : ℕ) :
    (∑ i : Fin (N+1),∑ j : Fin (N+1),(preparedSinglet N i j)^2)=1 := by
  classical
  have h (i : Fin (N+1)) :
      (∑ j : Fin (N+1),(preparedSinglet N i j)^2)=((N:ℝ)+1)⁻¹ := by
    have E := congrArg (fun A : RealLoad N => A i i) (preparedSinglet_reduced_left N)
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one,pow_two] using E
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)

theorem preparedSinglet_total_magnetic_zero (N : ℕ) :
    spinThree N*preparedSinglet N+preparedSinglet N*(spinThree N)ᵀ=0 := by
  classical
  ext i j
  unfold spinThree
  rw [Matrix.diagonal_transpose,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.zero_apply]
  by_cases h : j=Fin.rev i
  · have hv : (i.val:ℝ)+(j.val:ℝ)=(N:ℝ) := by
      have hn : i.val+j.val=N := by rw [h,Fin.val_rev]; have := i.isLt; omega
      exact_mod_cast hn
    have hz : magneticLabel i+magneticLabel j=0 := by unfold magneticLabel spinJ; linarith
    rw [mul_comm (preparedSinglet N i j) (magneticLabel j),←add_mul,hz,zero_mul]
  · simp [preparedSinglet,h]

private theorem hopping_reflected (N i j : ℕ) (h : i+j+1=N) : hopping N i=hopping N j := by
  have hi : N-i=j+1 := by omega
  have hj : N-j=i+1 := by omega
  unfold hopping
  rw [hi,hj,mul_comm (((i+1:ℕ):ℝ))]

theorem preparedSinglet_total_schwinger_hop_zero (N : ℕ) :
    positiveMagneticHop N*preparedSinglet N+preparedSinglet N*(positiveMagneticHop N)ᵀ=0 := by
  classical
  ext i j
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,Matrix.zero_apply]
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_eq_single (Fin.rev j),Finset.sum_eq_single (Fin.rev i)]
  · have hv (k : Fin (N+1)) : (Fin.rev k).val=N-k.val := by rw [Fin.val_rev]; have := k.isLt; omega
    have hEq : (i.val+1=(Fin.rev j).val) ↔ i.val+j.val+1=N := by rw [hv]; have := j.isLt; omega
    have hEq' : (j.val+1=(Fin.rev i).val) ↔ i.val+j.val+1=N := by rw [hv]; have := i.isLt; omega
    simp only [preparedSinglet,Fin.rev_rev,ite_true,positiveMagneticHop,hEq,hEq']
    by_cases h : i.val+j.val+1=N
    · simp only [ite_eq_left h]
      have hh := hopping_reflected N i.val j.val h
      have he : (Fin.rev j).val=i.val+1 := (hEq.mpr h).symm
      rw [←hh]
      unfold singletCoefficient
      rw [he,pow_succ]
      ring
    · simp [h]
  · intro k _ hk
    simp [preparedSinglet,hk]
  · simp
  · intro k _ hk
    have hn : j≠Fin.rev k := fun e => hk (by simpa only [Fin.rev_rev] using (congrArg Fin.rev e).symm)
    simp [preparedSinglet,hn]
  · simp

theorem independent_singlet_register_weights (NA NB : ℕ) (i : Fin (NA+1)) (j : Fin (NB+1)) :
    (preparedSinglet NA*(preparedSinglet NA)ᵀ) i i*
      (preparedSinglet NB*(preparedSinglet NB)ᵀ) j j=
      1/(((NA:ℝ)+1)*((NB:ℝ)+1)) := by
  rw [preparedSinglet_reduced_left,preparedSinglet_reduced_left]
  simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,one_div]
  field_simp [show (NA:ℝ)+1≠0 by positivity,show (NB:ℝ)+1≠0 by positivity]

def fourSpokeAngle (φ : ℝ) (j : Fin 4) : ℝ := φ+(j.val:ℝ)*Real.pi/4

theorem conditional_four_spoke_shear (φ : ℝ) :
    (∑ j : Fin 4,(Real.cos (fourSpokeAngle φ j)*Real.sin (fourSpokeAngle φ j))^2)/4=1/8 := by
  have h (x : ℝ) : (Real.cos x*Real.sin x)^2=(Real.sin (2*x))^2/4 := by
    rw [Real.sin_two_mul]
    ring
  simp_rw [h]
  rw [Fin.sum_univ_four]
  have h0 : 2*fourSpokeAngle φ 0=2*φ := by norm_num [fourSpokeAngle]
  have h1 : 2*fourSpokeAngle φ 1=2*φ+Real.pi/2 := by norm_num [fourSpokeAngle]; ring
  have h2 : 2*fourSpokeAngle φ 2=2*φ+Real.pi := by norm_num [fourSpokeAngle]; ring
  have h3 : 2*fourSpokeAngle φ 3=2*φ+Real.pi/2+Real.pi := by norm_num [fourSpokeAngle]; ring
  rw [h0,h1,h2,h3,Real.sin_add_pi,Real.sin_add_pi,Real.sin_add_pi_div_two]
  nlinarith only [Real.sin_sq_add_cos_sq (2*φ)]

#print axioms symmetricExposure_eq_magnetic
#print axioms symmetricExposure_eq_schwinger_actions
#print axioms preparedSinglet_reduced_left
#print axioms preparedSinglet_normalized
#print axioms preparedSinglet_total_magnetic_zero
#print axioms preparedSinglet_total_schwinger_hop_zero
#print axioms independent_singlet_register_weights
#print axioms conditional_four_spoke_shear
end
end SAQG.Full.Dynamics.Fractions
