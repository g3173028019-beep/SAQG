import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic

/-! Genuine Fourier cutoff and all-grade quantitative smoothing on the
actual normalized auxiliary torus. This proves statements about the
Haar Fourier coefficients of functions, not just a formal sequence.
No Fréchet submersion theorem is assumed or stated as proved. -/
noncomputable section
open Finset MeasureTheory UnitAddTorus
open scoped BigOperators Topology
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1100000

local instance nashCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance nashCircleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Torus (ι : Type*) := UnitAddTorus ι
abbrev Wave (ι : Type*) := ι→ℤ

def waveOrder (n : Wave ι) : ℕ := ∑ i, (n i).natAbs

def waveWeight (n : Wave ι) : ℝ := 1+(waveOrder n:ℝ)

omit [DecidableEq ι] in
theorem one_le_waveWeight (n : Wave ι) : 1≤waveWeight n := by
  unfold waveWeight
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

omit [DecidableEq ι] in
theorem waveWeight_pos (n : Wave ι) : 0<waveWeight n :=
  zero_lt_one.trans_le (one_le_waveWeight n)

def waveBall (N : ℕ) : Finset (Wave ι) :=
  (Fintype.piFinset (fun _ : ι => Finset.Icc (-(N:ℤ)) (N:ℤ))).filter
    (fun n => waveOrder n≤N)

theorem mem_waveBall {N : ℕ} {n : Wave ι} :
    n∈waveBall N ↔ waveOrder n≤N := by
  unfold waveBall
  simp only [Finset.mem_filter]
  exact ⟨And.right,fun H => ⟨Fintype.mem_piFinset.2 fun i => by
    apply Finset.mem_Icc.2
    apply abs_le.1
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Finset.single_le_sum (fun j _ => Nat.zero_le (n j).natAbs)
      (Finset.mem_univ i)).trans H,H⟩⟩

def coeffLin (n : Wave ι) : C(Torus ι,ℂ)→ₗ[ℂ]ℂ where
  toFun f := mFourierCoeff f n
  map_add' f g := by
    unfold mFourierCoeff
    simp only [add_apply,smul_add]
    apply integral_add <;> apply Continuous.integrable_of_hasCompactSupport <;>
      first | fun_prop | exact HasCompactSupport.of_compactSpace _
  map_smul' c f := by
    unfold mFourierCoeff
    simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    congr 1 with z
    ring

omit [DecidableEq ι] in
theorem coeffLin_basis (m n : Wave ι) :
    coeffLin n (mFourier m) = if n=m then 1 else 0 := by
  classical
  change mFourierCoeff (mFourier m) n = _
  calc
    _ = mFourierCoeff (mFourierLp 2 m) n := (mFourierCoeff_toLp (mFourier m) n).symm
    _ = (mFourierBasis (d:=ι)).repr ((mFourierBasis (d:=ι)) m) n := by
      rw [coe_mFourierBasis,mFourierBasis_repr]
    _ = _ := by rw [HilbertBasis.repr_self,lp.single_apply]; simp [Pi.single_apply]


def torusSmoothCutoff (N : ℕ) (f : C(Torus ι,ℂ)) : C(Torus ι,ℂ) :=
  ∑ n ∈ (waveBall N : Finset (Wave ι)), coeffLin n f • mFourier n

theorem actual_torus_cutoff_coefficient (N : ℕ) (f : C(Torus ι,ℂ)) (n : Wave ι) :
    coeffLin n (torusSmoothCutoff N f) =
      if n∈waveBall N then coeffLin n f else 0 := by
  classical
  unfold torusSmoothCutoff
  simp only [map_sum,map_smul,smul_eq_mul,coeffLin_basis]
  by_cases H : n∈waveBall N
  · rw [ite_eq_left H, Finset.sum_eq_single_of_mem n H]
    · simp
    · intro m _ h
      rw [ite_eq_right h.symm,mul_zero]
  · rw [ite_eq_right H]
    apply Finset.sum_eq_zero
    intro m hm
    have G : n≠m := fun e => H (e ▸ hm)
    rw [ite_eq_right G,mul_zero]


def torusGradeTerm (a : ℕ) (f : C(Torus ι,ℂ)) (n : Wave ι) : ℝ :=
  waveWeight n ^ a * ‖coeffLin n f‖

def torusGrade (a : ℕ) (f : C(Torus ι,ℂ)) : ℝ :=
  ∑' n, torusGradeTerm a f n

def TorusRapid (f : C(Torus ι,ℂ)) : Prop :=
  ∀ a : ℕ, Summable (torusGradeTerm a f)

omit [DecidableEq ι] in
theorem torusGradeTerm_nonneg (a : ℕ) (f : C(Torus ι,ℂ)) (n : Wave ι) :
    0≤torusGradeTerm a f n :=
  mul_nonneg (pow_nonneg (waveWeight_pos n).le _) (norm_nonneg _)

omit [DecidableEq ι] in
theorem torus_grade_mono (a b : ℕ) (ab : a≤b) (f : C(Torus ι,ℂ))
    (R : TorusRapid f) : torusGrade a f≤torusGrade b f := by
  exact (R a).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_waveWeight n) ab) (norm_nonneg _)) (R b)

private theorem torusGradeTerm_cutoff (a N : ℕ) (f : C(Torus ι,ℂ)) (n : Wave ι) :
    torusGradeTerm a (torusSmoothCutoff N f) n =
      if n∈waveBall N then torusGradeTerm a f n else 0 := by
  unfold torusGradeTerm
  rw [actual_torus_cutoff_coefficient]
  split <;> simp

private theorem torusGradeTerm_tail (a N : ℕ) (f : C(Torus ι,ℂ)) (n : Wave ι) :
    torusGradeTerm a (f-torusSmoothCutoff N f) n =
      if n∈waveBall N then 0 else torusGradeTerm a f n := by
  unfold torusGradeTerm
  rw [map_sub,actual_torus_cutoff_coefficient]
  split <;> simp

theorem torus_cutoff_preserves_rapid (N : ℕ) (f : C(Torus ι,ℂ))
    (R : TorusRapid f) : TorusRapid (torusSmoothCutoff N f) := by
  intro a
  refine Summable.of_nonneg_of_le (torusGradeTerm_nonneg _ _) (fun n=>?_) (R a)
  rw [torusGradeTerm_cutoff]
  split
  · rfl
  · exact torusGradeTerm_nonneg _ _ _

theorem torus_tail_preserves_rapid (N : ℕ) (f : C(Torus ι,ℂ))
    (R : TorusRapid f) : TorusRapid (f-torusSmoothCutoff N f) := by
  intro a
  refine Summable.of_nonneg_of_le (torusGradeTerm_nonneg _ _) (fun n=>?_) (R a)
  rw [torusGradeTerm_tail]
  split
  · exact torusGradeTerm_nonneg _ _ _
  · rfl

theorem actual_torus_smoothing_gain (a b N : ℕ) (f : C(Torus ι,ℂ))
    (R : TorusRapid f) :
    torusGrade (a+b) (torusSmoothCutoff N f)≤ (1+(N:ℝ))^b*torusGrade a f := by
  unfold torusGrade
  rw [← tsum_mul_left]
  apply ((torus_cutoff_preserves_rapid N f R) (a+b)).tsum_le_tsum _
    ((R a).mul_left _)
  intro n
  rw [torusGradeTerm_cutoff]
  split
  · rename_i h
    have w : waveWeight n ≤ 1+(N:ℝ) := by
      unfold waveWeight
      apply add_le_add_right
      exact_mod_cast mem_waveBall.1 h
    rw [torusGradeTerm,pow_add,show waveWeight n^a * waveWeight n^b * ‖coeffLin n f‖ =
      waveWeight n^b*(waveWeight n^a* ‖coeffLin n f‖) by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (waveWeight_pos n).le w _)
      (torusGradeTerm_nonneg _ _ _)
  · exact mul_nonneg (by positivity) (torusGradeTerm_nonneg _ _ _)

theorem actual_torus_smoothing_error (a b N : ℕ) (f : C(Torus ι,ℂ))
    (R : TorusRapid f) :
    torusGrade a (f-torusSmoothCutoff N f)≤ torusGrade (a+b) f/(1+(N:ℝ))^b := by
  unfold torusGrade
  rw [← tsum_div_const]
  apply ((torus_tail_preserves_rapid N f R) a).tsum_le_tsum _ ((R (a+b)).div_const _)
  intro n
  rw [torusGradeTerm_tail]
  split
  · exact div_nonneg (torusGradeTerm_nonneg _ _ _) (by positivity)
  · rename_i h
    have w : 1+(N:ℝ) ≤ waveWeight n := by
      unfold waveWeight
      apply add_le_add_right
      exact_mod_cast (le_of_lt (not_le.mp fun H => h (mem_waveBall.2 H)))
    apply (le_div_iff₀ (by positivity)).2
    rw [torusGradeTerm,torusGradeTerm,pow_add,show waveWeight n^a * waveWeight n^b * ‖coeffLin n f‖ =
      (waveWeight n^a * ‖coeffLin n f‖)*waveWeight n^b by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w _)
      (torusGradeTerm_nonneg _ _ _)

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_cutoff_coefficient
#print axioms SAQG.Sections.Gravity.MaterialNash.torus_grade_mono
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_smoothing_gain
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_smoothing_error
