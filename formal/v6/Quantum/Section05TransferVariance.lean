import Quantum.SupportBridge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! §5.4: sharp Cauchy–Schwarz for the actual contact basis. At equality
a nontrivial degenerate eigenspace is allowed, not just one eigenvector
coordinate in the eigensolver's chosen orthonormal frame. -/
noncomputable section
open Matrix
open scoped Matrix
namespace SAQG.Quantum.Section05
variable {ι : Type*} [Fintype ι]

def actualResolventWeight (S : SpectralPort ι) (l : ℝ) (i : ι) : ℝ :=
  S.p i/(l+S.mass i^2)

private theorem resolvent_weight_nonneg (S : SpectralPort ι) (l : ℝ) (hl : 0≤l) (i : ι) :
    0≤actualResolventWeight S l i := by
  unfold actualResolventWeight
  exact div_nonneg (S.p_nonneg i) (by positivity)

private theorem resolvent_weight_positive (S : SpectralPort ι) (l : ℝ) (hl : 0≤l)
    (i : ι) (h : S.column i≠0) :
    0<actualResolventWeight S l i := by
  unfold actualResolventWeight SpectralPort.p
  exact div_pos (sq_pos_of_ne_zero h) (by have := S.positive i; positivity)

private theorem actual_column_has_visible (S : SpectralPort ι) : ∃ i,S.column i≠0 := by
  by_contra! H
  simpa only [H,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,zero_ne_one] using S.unit

private theorem actual_beta_positive (S : SpectralPort ι) (l : ℝ) (hl : 0≤l) : 0<S.beta l := by
  change 0<∑ i,actualResolventWeight S l i
  obtain ⟨i,hi⟩ := actual_column_has_visible S
  exact Finset.sum_pos' (fun j _=>resolvent_weight_nonneg S l hl j)
    ⟨i,Finset.mem_univ i,resolvent_weight_positive S l hl i hi⟩

theorem actual_port_centered_resolvent_variance (S : SpectralPort ι) (l : ℝ) (hl : 0≤l) :
    S.beta l-S.T l =
      S.beta l*(∑ i,actualResolventWeight S l i*(S.mass i-S.alpha l/S.beta l)^2) := by
  let w := actualResolventWeight S l
  let c := S.alpha l/S.beta l
  have A : (∑ i,w i*S.mass i)=S.alpha l := by
    unfold SpectralPort.alpha w actualResolventWeight
    apply Finset.sum_congr rfl
    intro i _
    ring
  have B : (∑ i,w i)=S.beta l := rfl
  have C : (∑ i,w i * S.mass i^2)+l*S.beta l=1 := by
    rw [← B,Finset.mul_sum,← Finset.sum_add_distrib,← S.p_unit]
    apply Finset.sum_congr rfl
    intro i _
    have hp : 0<l+S.mass i^2 := by have := S.positive i; positivity
    have E : w i*S.mass i^2+l*w i=w i*(l+S.mass i^2) := by ring
    rw [E]
    exact div_mul_cancel₀ _ hp.ne'
  have P : (∑ i,w i*(S.mass i-c)^2)=
      (∑ i,w i*S.mass i^2)-2*c*S.alpha l+c^2*S.beta l := by
    calc
      _ = ∑ i,(w i*S.mass i^2-(2*c)*(w i*S.mass i)+c^2*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,A,B]
  rw [SpectralPort.T,show (∑ i,actualResolventWeight S l i*(S.mass i-S.alpha l/S.beta l)^2)
      =∑ i,w i*(S.mass i-c)^2 from rfl,P]
  have E : (∑ i,w i*S.mass i^2)=1-l*S.beta l := by linarith
  rw [E]
  unfold c
  field_simp [(actual_beta_positive S l hl).ne']
  ring

theorem actual_port_Cauchy_eq_visible_mass (S : SpectralPort ι) (l : ℝ) (hl : 0≤l) :
    S.T l≤S.beta l ∧ (S.T l=S.beta l ↔ ∃ m,∀ i,S.column i≠0→S.mass i=m) := by
  let w := actualResolventWeight S l
  let c := S.alpha l/S.beta l
  have B := actual_beta_positive S l hl
  have V := actual_port_centered_resolvent_variance S l hl
  change S.beta l - S.T l=S.beta l*(∑ i,w i*(S.mass i-c)^2) at V
  have hN (i : ι) : 0≤w i*(S.mass i-c)^2 :=
    mul_nonneg (resolvent_weight_nonneg S l hl i) (sq_nonneg _)
  refine ⟨sub_nonneg.mp (V ▸ mul_nonneg B.le (Finset.sum_nonneg fun i _=>hN i)),?_⟩
  constructor
  · intro H
    have E : (∑ i,w i*(S.mass i-c)^2)=0 := by
      rw [H,sub_self] at V
      exact (mul_eq_zero.mp V.symm).resolve_left B.ne'
    refine ⟨c,fun i hi=>?_⟩
    have hi' := resolvent_weight_positive S l hl i hi
    have Ei := (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>hN i)).mp E i (Finset.mem_univ i)
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp
      ((mul_eq_zero.mp Ei).resolve_left hi'.ne'))
  · rintro ⟨m,H⟩
    have A : S.alpha l=m*S.beta l := by
      unfold SpectralPort.alpha SpectralPort.beta SpectralPort.p
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : S.column i=0
      · simp [hi]
      · rw [H i hi]
        ring
    have C : c=m := by unfold c; rw [A,mul_div_cancel_right₀ m B.ne']
    have E : (∑ i,w i*(S.mass i-c)^2)=0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : S.column i=0
      · simp [w,actualResolventWeight,SpectralPort.p,hi]
      · rw [C,H i hi,sub_self]
        simp
    rw [E,mul_zero,sub_eq_zero] at V
    exact V.symm

variable [DecidableEq ι]

theorem actual_contact_Cauchy_eq_eigenvector (H : Matrix ι ι ℝ) (PH : H.PosDef)
    (e : ι→ℝ) (he : ∑ i,e i^2=1) (l : ℝ) (hl : 0≤l) :
    let S := SpectralPort.fromSupport H PH e he
    S.T l≤S.beta l ∧ (S.T l=S.beta l ↔ ∃ m : ℝ,H *ᵥ e=m • e) := by
  intro S
  let U : Matrix ι ι ℝ := PH.isHermitian.eigenvectorUnitary
  have hU : U*Uᵀ=1 := by rw [transpose_star_real]; exact Unitary.coe_mul_star_self _
  have hU' : Uᵀ*U=1 := by rw [transpose_star_real]; exact Unitary.coe_star_mul_self _
  have hD : Uᵀ*H*U=diagonal S.mass := support_orthonormal_diagonalization H PH
  have eC : Uᵀ *ᵥ e=S.column := rfl
  have E : U *ᵥ S.column=e := by rw [← eC,Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]
  have J : diagonal S.mass *ᵥ S.column=Uᵀ *ᵥ (H *ᵥ e) := by
    rw [← hD,← Matrix.mulVec_mulVec,E,Matrix.mulVec_mulVec]
  have Q := actual_port_Cauchy_eq_visible_mass S l hl
  refine ⟨Q.1,Q.2.trans ?_⟩
  constructor
  · rintro ⟨m,hm⟩
    have T : diagonal S.mass *ᵥ S.column=m • S.column := by
      funext i
      rw [Matrix.mulVec_diagonal]
      change S.mass i*S.column i=m*S.column i
      by_cases hi : S.column i=0
      · simp [hi]
      · rw [hm i hi]
    rw [J] at T
    have F := congrArg (fun v : ι→ℝ=>U *ᵥ v) T
    rw [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec,Matrix.mulVec_smul,E] at F
    exact ⟨m,F⟩
  · rintro ⟨m,hm⟩
    refine ⟨m,fun i hi=>?_⟩
    have E' := congrFun J i
    rw [hm,Matrix.mulVec_smul,eC,Matrix.mulVec_diagonal] at E'
    exact mul_right_cancel₀ hi E'

#print axioms actual_port_centered_resolvent_variance
#print axioms actual_port_Cauchy_eq_visible_mass
#print axioms actual_contact_Cauchy_eq_eigenvector
end SAQG.Quantum.Section05
