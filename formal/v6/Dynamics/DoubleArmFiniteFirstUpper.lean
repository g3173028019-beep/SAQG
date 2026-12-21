import Dynamics.DoubleArmFiniteSqueezeGram

/-! Finite two-trial upper Rayleigh bound with an explicit mixed-term
error. Designed for the actual ground-orthogonal first level. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1100000

private theorem unit_real_pair_perpendicular (x y : ℝ) :
    ∃ a c : ℝ, a^2+c^2=1 ∧ a*x+c*y=0 := by
  by_cases h : x^2+y^2=0
  · have hx : x=0 := by nlinarith only [h,sq_nonneg y]
    exact ⟨1,0,by norm_num,by simp [hx]⟩
  · have hn : 0 < x^2+y^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    let d := Real.sqrt (x^2+y^2)
    have hd : 0 < d := Real.sqrt_pos.2 hn
    refine ⟨-y/d,x/d,?_,?_⟩
    · rw [div_pow,div_pow,← add_div,neg_sq,show d^2=x^2+y^2 from Real.sq_sqrt hn.le]
      rw [add_comm (y^2) (x^2),div_self hn.ne']
    · field_simp [hd.ne']
      <;> ring

theorem finite_first_variational_upper_from_two_trials
    (H : RealLoad N) (g v w : State N) (E A D : ℝ)
    (hSym : Hᵀ=H)
    (hLower : ∀ u : State N,g⬝ᵥu=0 → E*normSq u ≤ energy H u)
    (hv : normSq v=1) (hw : normSq w=1) (hOrth : v⬝ᵥw=0)
    (hV : energy H v ≤ A) (hW : energy H w ≤ A) (hD : 0 ≤ D)
    (hCross : |v⬝ᵥ(H *ᵥ w)| ≤ D) :
    E ≤ A+D := by
  have hOrth' : w⬝ᵥv=0 := by rw [dotProduct_comm,hOrth]
  obtain ⟨a,c,hUnit,hG⟩ := unit_real_pair_perpendicular (g⬝ᵥv) (g⬝ᵥw)
  let u := a • v+c • w
  have hu : normSq u=1 := by
    unfold normSq u
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      hOrth,hOrth',mul_zero,zero_add,add_zero]
    change a*(a*normSq v)+c*(c*normSq w)=_
    rw [hv,hw,mul_one,mul_one]
    nlinarith only [hUnit]
  have hGu : g⬝ᵥu=0 := by
    unfold u
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,hG]
  have hSwap : w⬝ᵥ(H *ᵥ v)=v⬝ᵥ(H *ᵥ w) := by
    have E := Matrix.dotProduct_transpose_mulVec H v w
    rw [hSym] at E
    exact E.symm
  have hEu : energy H u=a^2*energy H v+c^2*energy H w+2*a*c*(v⬝ᵥ(H *ᵥ w)) := by
    unfold u energy
    simp only [Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,add_dotProduct,
      smul_dotProduct,dotProduct_smul,smul_eq_mul,hSwap]
    ring
  have hMix : 2*a*c*(v⬝ᵥ(H *ᵥ w)) ≤ D := by
    have hCoef : |2*a*c| ≤ 1 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      nlinarith only [sq_nonneg (|a|-|c|),sq_abs a,sq_abs c,hUnit]
    calc
      _ ≤ |2*a*c*(v⬝ᵥ(H *ᵥ w))| := le_abs_self _
      _ = |2*a*c| * |v⬝ᵥ(H *ᵥ w)| := abs_mul _ _
      _ ≤ 1*D := mul_le_mul hCoef hCross (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hE := hLower u hGu
  rw [hu,mul_one,hEu] at hE
  nlinarith only [hE,hMix,mul_le_mul_of_nonneg_left hV (sq_nonneg a),
    mul_le_mul_of_nonneg_left hW (sq_nonneg c),congrArg (fun t : ℝ => t*A) hUnit]

#print axioms finite_first_variational_upper_from_two_trials
end SAQG.Full.Dynamics.DoubleArm
