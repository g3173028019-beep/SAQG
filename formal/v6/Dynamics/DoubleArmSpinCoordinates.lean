import Dynamics.DoubleArmJacobi
import Dynamics.StaticGuide
import Mathlib.Data.Fin.Rev

/-! Literal fixed-total-number Schwinger preparation of §22.
The adjacent coupling is the one in the actual magnetic basis; the
diagonal uses the very same measured long-guide static work. -/
noncomputable section
open Matrix Set MeasureTheory
open SAQG.Full.Dynamics
namespace SAQG.Full.Dynamics.DoubleArm

def spinJ (N : ℕ) : ℝ := (N:ℝ)/2

def magneticLabel {N : ℕ} (i : Fin (N+1)) : ℝ := (i.val:ℝ)-spinJ N

def spinRadius (N : ℕ) : ℝ := Real.sqrt (spinJ N*(spinJ N+1))

def imbalance {N : ℕ} (i : Fin (N+1)) : ℝ := magneticLabel i/spinRadius N

def hopping (N k : ℕ) : ℝ := Real.sqrt (((k+1:ℕ):ℝ)*((N-k:ℕ):ℝ))/2

/-- Matrix of S₁/ℏ at total Schwinger number N=2j. -/
def spinOne (N : ℕ) : RealLoad N := fun i j =>
  if i.val+1=j.val then hopping N i.val else if j.val+1=i.val then hopping N j.val else 0

def spinThree (N : ℕ) : RealLoad N := diagonal (@magneticLabel N)

def splitWork (P : Support ℝ) (X a b z : ℝ) : ℝ :=
  (guideWorkJ P (X+X*z) a b+guideWorkJ P (X-X*z) a b)/2

def quietPotential (P : Support ℝ) (N : ℕ) (ν L X a b : ℝ) (i : Fin (N+1)) : ℝ :=
  ν*spinJ N*L*(splitWork P X a b (imbalance i)-guideWorkJ P X a b)

/-- Exact real H_load, with the symmetric guide work subtracted once.
The scalar ℏΩj is part of the physical exchange energy. -/
def loadHamiltonian (P : Support ℝ) (N : ℕ) (ν L X a b ħ Ω : ℝ) : RealLoad N :=
  diagonal (fun i => quietPotential P N ν L X a b i+ħ*Ω*spinJ N) -
    (ħ*Ω) • spinOne N

theorem spinJ_pos {N : ℕ} (hN : 0<N) : 0<spinJ N := by
  have h : 0<(N:ℝ) := by exact_mod_cast hN
  unfold spinJ; positivity

theorem spinRadius_pos {N : ℕ} (hN : 0<N) : 0<spinRadius N := by
  unfold spinRadius
  exact Real.sqrt_pos.2 (mul_pos (spinJ_pos hN) (by linarith [spinJ_pos hN]))

theorem hopping_pos {N k : ℕ} (hk : k<N) : 0<hopping N k := by
  unfold hopping
  have h : 0<((N-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  exact half_pos (Real.sqrt_pos.2 (mul_pos (by positivity) h))

theorem spinOne_symmetric (N : ℕ) : (spinOne N)ᵀ=spinOne N := by
  ext i j
  change spinOne N j i=spinOne N i j
  unfold spinOne
  by_cases h : i.val+1=j.val <;> by_cases h' : j.val+1=i.val
  · omega
  · simp [h,h']
  · simp [h,h']
  · simp [h,h']

theorem spinOne_nonneg (N : ℕ) (i j : Fin (N+1)) : 0≤spinOne N i j := by
  unfold spinOne hopping
  split_ifs <;> positivity

theorem spinOne_positive_on_adjacent (N : ℕ) (i j : Fin (N+1)) (h : Adjacent i j) :
    0<spinOne N i j := by
  rcases h with h|h
  · simp only [spinOne,if_pos h]
    exact hopping_pos (by omega)
  · have h' : ¬i.val+1=j.val := by omega
    simp only [spinOne,if_neg h',if_pos h]
    exact hopping_pos (by omega)

private theorem rev_val {N : ℕ} (i : Fin (N+1)) : i.rev.val=N-i.val := by
  simp only [Fin.val_rev]
  omega

theorem magneticLabel_rev {N : ℕ} (i : Fin (N+1)) : magneticLabel i.rev = -magneticLabel i := by
  unfold magneticLabel spinJ
  rw [rev_val,Nat.cast_sub (by omega : i.val≤N)]
  ring

theorem imbalance_rev {N : ℕ} (i : Fin (N+1)) : imbalance i.rev = -imbalance i := by
  unfold imbalance
  rw [magneticLabel_rev,neg_div]

theorem imbalance_sq_lt_one {N : ℕ} (hN : 0<N) (i : Fin (N+1)) : (imbalance i)^2<1 := by
  have hj := spinJ_pos hN
  have hR := spinRadius_pos hN
  have hi : (i.val:ℝ)≤(N:ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold imbalance
  rw [div_pow,(div_lt_one (pow_pos hR _))]
  have hr : (spinRadius N)^2=spinJ N*(spinJ N+1) :=
    Real.sq_sqrt (by positivity)
  rw [hr]
  have hmax : (magneticLabel i)^2≤(spinJ N)^2 := by
    have h₀ : 0≤(i.val:ℝ) := Nat.cast_nonneg _
    have h := mul_nonneg h₀ (sub_nonneg.2 hi)
    unfold magneticLabel spinJ
    nlinarith
  nlinarith

private theorem hopping_rev_pair {N : ℕ} (i j : Fin (N+1)) (h : i.val+1=j.val) :
    hopping N j.rev.val = hopping N i.val := by
  unfold hopping
  have e₁ : j.rev.val+1=N-i.val := by rw [rev_val]; omega
  have e₂ : N-j.rev.val=i.val+1 := by rw [rev_val]; omega
  rw [e₁,e₂,mul_comm]

theorem spinOne_rev (N : ℕ) (i j : Fin (N+1)) :
    spinOne N i.rev j.rev=spinOne N i j := by
  have hr₁ : i.rev.val+1=j.rev.val ↔ j.val+1=i.val := by rw [rev_val,rev_val]; omega
  have hr₂ : j.rev.val+1=i.rev.val ↔ i.val+1=j.val := by rw [rev_val,rev_val]; omega
  unfold spinOne
  by_cases h : i.val+1=j.val <;> by_cases h' : j.val+1=i.val
  · omega
  · simp only [hr₁,hr₂,h,h',if_false,if_true]
    exact hopping_rev_pair i j h
  · simp only [hr₁,hr₂,h,h',if_false,if_true]
    exact hopping_rev_pair j i h'
  · simp only [hr₁,hr₂,h,h',if_false,if_true]

def normalizedSpinOne (N : ℕ) : RealLoad N := (spinRadius N)⁻¹ • spinOne N

def normalizedSpinThree (N : ℕ) : RealLoad N := diagonal (@imbalance N)

/-- Two noncommuting, Casimir-normalized physical coordinates.
This uses the nonzero actual first magnetic hopping, not a fitted
abstract noncommutativity premise. -/
theorem actual_normalized_coordinates_noncommute (N : ℕ) (hN : 0<N) :
    normalizedSpinOne N*normalizedSpinThree N ≠
      normalizedSpinThree N*normalizedSpinOne N := by
  intro h
  let i : Fin (N+1) := ⟨0,by omega⟩
  let j : Fin (N+1) := ⟨1,by omega⟩
  have hA : Adjacent i j := Or.inl rfl
  have hp : 0<normalizedSpinOne N i j := by
    unfold normalizedSpinOne
    rw [Matrix.smul_apply,smul_eq_mul]
    exact mul_pos (inv_pos.2 (spinRadius_pos hN)) (spinOne_positive_on_adjacent N i j hA)
  have e := congrFun (congrFun h i) j
  change (normalizedSpinOne N*diagonal (@imbalance N)) i j =
    (diagonal (@imbalance N)*normalizedSpinOne N) i j at e
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at e
  have hZ : imbalance j=imbalance i := mul_left_cancel₀ hp.ne' (e.trans (mul_comm _ _))
  change ((1:ℝ)-spinJ N)/spinRadius N = (0-spinJ N)/spinRadius N at hZ
  have he := congrArg (fun w : ℝ => w*spinRadius N) hZ
  simp only [div_mul_cancel₀ _ (spinRadius_pos hN).ne'] at he
  linarith

/-- Real coherent split at fixed squared resource and its single
physical swapped-return overlap. -/
theorem physical_split_and_overlap (X u v : ℝ) (h : u^2+v^2=1) :
    let z := u^2-v^2
    let g := u*v+v*u
    2*X*u^2=X*(1+z) ∧ 2*X*v^2=X*(1-z) ∧
      2*X*u^2+2*X*v^2=2*X ∧ g^2=1-z^2 := by
  intro z g
  refine ⟨?_,?_,?_,?_⟩
  · unfold z; nlinarith [congrArg (fun t : ℝ => X*t) h]
  · unfold z; nlinarith [congrArg (fun t : ℝ => X*t) h]
  · nlinarith [congrArg (fun t : ℝ => X*t) h]
  · unfold g z
    calc
      _ = (u^2+v^2)^2-(u^2-v^2)^2 := by ring
      _ = _ := by rw [h]; norm_num

#print axioms actual_normalized_coordinates_noncommute
#print axioms physical_split_and_overlap

#print axioms spinOne_positive_on_adjacent
#print axioms spinOne_rev
end SAQG.Full.Dynamics.DoubleArm
