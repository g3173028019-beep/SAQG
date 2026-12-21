import Smooth9Bounds

/-! §9. Coordinate pullback. Use the literal periodic component h and the two
Jacobian factors, with the same inverse shift in all three. Constants below
are independent of the high derivatives of the displacement. -/
noncomputable section
open Function UnitAddTorus Finset
open scoped BigOperators Topology ContDiff NNReal
namespace SAQG.Sections.Gravity.Smooth9
open SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
section Mult
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem scale_mul {f g : E → ℝ} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (n : ℕ) (x : E) {A B L : ℝ} (a : 0 ≤ A) (b : 0 ≤ B) (l : 0 ≤ L)
    (hf : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ A*L^j)
    (hg : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g x‖ ≤ B*L^j) :
    ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y => f y * g y) x‖ ≤ (2^n*A*B)*L^j := by
  intro j hj
  apply (norm_iteratedFDeriv_mul_le sf sg x (n:=j) (by simp)).trans
  calc
    _ ≤ ∑ i ∈ range (j+1), (j.choose i : ℝ) * (A*B*L^j) := by
      apply sum_le_sum
      intro i hi
      have e : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hf i (by omega)) (by positivity))
        (hg (j-i) (by omega)) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [show L^j=L^i*L^(j-i) by rw [←pow_add,Nat.add_sub_of_le e]]
      ring
    _ = (2:ℝ)^j*(A*B*L^j) := by
      rw [←sum_mul,←Nat.cast_sum,Nat.sum_range_choose]; push_cast; rfl
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) (by positivity : 0 ≤ A*B*L^j)

def jac (g : E → E) (e : E →L[ℝ] ℝ) (v : E) (x : E) := e (fderiv ℝ g x v)

theorem jac_smooth {g : E → E} (sg : ContDiff ℝ ∞ g) (e : E →L[ℝ] ℝ) (v : E) :
    ContDiff ℝ ∞ (jac g e v) :=
  e.contDiff.comp ((sg.fderiv_right (by simp)).clm_apply contDiff_const)

private theorem scale_jac {g : E → E} (sg : ContDiff ℝ ∞ g) (e : E →L[ℝ] ℝ) (v : E)
    (n : ℕ) (x : E) {B L : ℝ}
    (hg : ∀ j ≤ n, ‖iteratedFDeriv ℝ (j+1) g x‖ ≤ B*L^j) :
    ∀ j ≤ n, ‖iteratedFDeriv ℝ j (jac g e v) x‖ ≤ (‖e‖*‖v‖*B)*L^j := by
  intro j hj
  have s : ContDiff ℝ ∞ (fderiv ℝ g) := sg.fderiv_right (by simp)
  have t : ContDiff ℝ ∞ (fun x => fderiv ℝ g x v) := s.clm_apply contDiff_const
  have h := norm_iteratedFDeriv_clm_apply_const (c:=v) (x:=x) s.contDiffAt (n:=j) (by simp)
  rw [norm_iteratedFDeriv_fderiv] at h
  apply (e.norm_iteratedFDeriv_comp_left (x:=x) t.contDiffAt (n:=j) (by simp)).trans
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (hg j hj)
    (norm_nonneg _))) (norm_nonneg _)
end Mult

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable {d : ℕ}
local notation "I" => Fin (d+1)
local notation "T" => Torus I
local notation "X" => Plane I

def realLift (f : C(T,ℂ)) (x : X) : ℝ := (torusLift f x).re

def chainCost (n : ℕ) (B : ℝ) :=
  ∑ j ∈ range (n+1), (Fintype.card (OrderedFinpartition j):ℝ)*2*B^j*(2*Real.pi)^(j+j)

theorem chainCost_nonneg (n : ℕ) {B : ℝ} (b0 : 0 ≤ B) : 0 ≤ chainCost n B :=
  sum_nonneg fun _ _ => by positivity [Real.pi_pos]

theorem realLift_smooth {f : C(T,ℂ)} (R : TorusRapid f) : ContDiff ℝ ∞ (realLift f) :=
  Complex.reCLM.contDiff.comp (actual_torus_rapid_classically_smooth f R).1

private theorem scale_comp {g : X → X} (sg : ContDiff ℝ ∞ g)
    (n : ℕ) (x : X) {B L : ℝ} (b1 : 1 ≤ B) (l1 : 1 ≤ L)
    (hg : ∀ j ≤ n, ‖iteratedFDeriv ℝ (j+1) g x‖ ≤ B*L^j)
    (f : C(T,ℂ)) (R : TorusRapid f) (fh : torusGrade n f ≤ L^n*torusGrade 0 f) :
    ∀ j ≤ n, ‖iteratedFDeriv ℝ j (realLift f ∘ g) x‖ ≤
      (chainCost n B*torusGrade 0 f)*L^j := by
  intro j hj
  have a : 0 ≤ torusGrade 0 f := tsum_nonneg (torusGradeTerm_nonneg _ _)
  have l : 0 < L := zero_lt_one.trans_le l1
  have b : 0 ≤ B := zero_le_one.trans b1
  have q : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have s := (actual_torus_rapid_classically_smooth f R).1
  have h := actual_balanced_faa_di_bruno g (torusLift f) sg s j x (2*torusGrade 0 f)
    B (2*Real.pi) L (by positivity) b1 q l1
    (by
      intro i hi
      have U := actual_torus_grade_frequency_split f R 0 i n (by omega) L l1
      simp only [zero_add] at U
      have W := U.trans (absorb_split L _ _ l n i fh)
      apply ((actual_torus_rapid_classically_smooth f R).2 i (g x)).trans
      exact (mul_le_mul_of_nonneg_left W (by positivity [Real.pi_pos])).trans_eq (by ring))
    (by
      intro i hi ii
      have s' := hg (i-1) (by omega)
      rw [Nat.sub_add_cancel hi] at s'
      exact s'.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right b
        (one_le_pow₀ q)) (by positivity)))
  have K : (Fintype.card (OrderedFinpartition j):ℝ)*2*B^j*(2*Real.pi)^(j+j) ≤
      chainCost n B := by
    unfold chainCost
    exact single_le_sum (s:=range (n+1)) (f:=fun a => (Fintype.card (OrderedFinpartition a):ℝ)*2*B^a*(2*Real.pi)^(a+a)) (fun _ _ => by positivity [Real.pi_pos]) (mem_range.mpr (show j < n+1 by omega))
  have D := Complex.reCLM.norm_iteratedFDeriv_comp_left (x:=x)
    (s.comp sg).contDiffAt (n:=j) (by simp)
  rw [Complex.reCLM_norm,one_mul] at D
  apply (D.trans h).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right K a)

def component (g : X → X) (e e' : X →L[ℝ] ℝ) (v w : X)
    (f : C(T,ℂ)) (x : X) :=
  (jac g e v x * jac g e' w x) * realLift f (g x)

theorem component_smooth {g : X → X} (sg : ContDiff ℝ ∞ g)
    (e e' : X →L[ℝ] ℝ) (v w : X) (f : C(T,ℂ)) (R : TorusRapid f) :
    ContDiff ℝ ∞ (component g e e' v w f) :=
  ((jac_smooth sg e v).mul (jac_smooth sg e' w)).mul ((realLift_smooth R).comp sg)

def pullCost (n : ℕ) (B : ℝ) (e e' : X →L[ℝ] ℝ) (v w : X) :=
  2^n * (2^n*(‖e‖*‖v‖*B)*(‖e'‖*‖w‖*B)) * chainCost n B

theorem pullCost_nonneg (n : ℕ) {B : ℝ} (b : 0 ≤ B) (e e' : X →L[ℝ] ℝ) (v w : X) :
    0 ≤ pullCost n B e e' v w := by
  unfold pullCost
  have := chainCost_nonneg n b
  positivity

private theorem scale_component {g : X → X} (sg : ContDiff ℝ ∞ g)
    (n : ℕ) (x : X) {B L : ℝ} (b1 : 1 ≤ B) (l1 : 1 ≤ L)
    (hg : ∀ j ≤ n, ‖iteratedFDeriv ℝ (j+1) g x‖ ≤ B*L^j)
    (f : C(T,ℂ)) (R : TorusRapid f) (fh : torusGrade n f ≤ L^n*torusGrade 0 f)
    (e e' : X →L[ℝ] ℝ) (v w : X) :
    ‖iteratedFDeriv ℝ n (component g e e' v w f) x‖ ≤
      pullCost n B e e' v w * (torusGrade 0 f * L^n) := by
  have b : 0 ≤ B := zero_le_one.trans b1
  have l : 0 ≤ L := zero_le_one.trans l1
  have a : 0 ≤ torusGrade 0 f := tsum_nonneg (torusGradeTerm_nonneg _ _)
  have c := chainCost_nonneg n b
  have J := scale_mul (jac_smooth sg e v) (jac_smooth sg e' w) n x
    (by positivity) (by positivity) l (scale_jac sg e v n x hg) (scale_jac sg e' w n x hg)
  have Q := scale_comp sg n x b1 l1 hg f R fh
  have H := scale_mul ((jac_smooth sg e v).mul (jac_smooth sg e' w))
    ((realLift_smooth R).comp sg) n x (by positivity) (by positivity) l J Q n le_rfl
  exact H.trans_eq (by unfold pullCost; ring)

private theorem choose_scale (A Ah V Vh : ℝ) (a : 0 < A) (v : 1 ≤ V)
    (ah : A ≤ Ah) (vh : 1 ≤ Vh) (n : ℕ) (az : n=0 → Ah=A) (vz : n=0 → Vh=V) :
    ∃ L : ℝ, 1 ≤ L ∧ Ah ≤ L^n*A ∧ Vh ≤ L^n*V ∧ A*L^n ≤ Ah + A*Vh := by
  have v0 : 0 < V := zero_lt_one.trans_le v
  have w0 : 0 ≤ Vh := zero_le_one.trans vh
  by_cases hn : n = 0
  · rw [az hn,vz hn,hn]
    refine ⟨1,le_rfl,?_,?_,?_⟩ <;> simp [mul_nonneg a.le v0.le]
  obtain ⟨L,hl,e,h1,h2⟩ := actual_common_tame_frequency_scale A Ah V Vh a v0 n
    (Nat.pos_of_ne_zero hn)
  refine ⟨L,hl,h1,h2,?_⟩
  rw [e]
  have k : 1 ≤ Ah/A := (le_div_iff₀ a).mpr (by simpa using ah)
  have w : Vh/V ≤ Vh := div_le_self w0 v
  have ka := zero_le_one.trans k
  rw [max_eq_right (k.trans (le_max_left _ _))]
  calc
    _ ≤ A*(Ah/A+Vh) := mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right w0) (w.trans (le_add_of_nonneg_left ka))) a.le
    _ = _ := by field_simp [a.ne']

theorem component_one_high_grade (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] (n : ℕ) (r : ℝ≥0) (hr : r < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (u : P → I → C(T,ℂ)), FamilySmooth u →
      Small (displacement u) → ∀ p, (∀ i, 2*Real.pi*torusGrade 1 (u p i) ≤ (r:ℝ)) →
      ∀ f : C(T,ℂ), TorusRapid f → ∀ (e e' : X →L[ℝ] ℝ) (v w : X) (x : X),
      ‖iteratedFDeriv ℝ n (component (back u p) e e' v w f) x‖ ≤
      pullCost n B e e' v w * (torusGrade n f + torusGrade 0 f * torusVectorBudget (u p) (1+n)) := by
  obtain ⟨B,b1,H⟩ := scaled_back (d:=d) P n r hr
  refine ⟨B,b1,?_⟩
  intro u su low p b f R e e' v w x
  have c := pullCost_nonneg n (zero_le_one.trans b1) e e' v w
  have a : 0 ≤ torusGrade 0 f := tsum_nonneg (torusGradeTerm_nonneg _ _)
  have a' : 0 ≤ torusGrade n f := tsum_nonneg (torusGradeTerm_nonneg _ _)
  have v0 : 0 ≤ torusVectorBudget (u p) (1+n) :=
    zero_le_one.trans (torusVectorBudget_ge_one _ _)
  rcases a.eq_or_lt with h0|a0
  · have z : f = 0 := norm_le_zero_iff.mp ((actual_torus_sup_le_grade_zero _ R).trans_eq h0.symm)
    have F : component (back u p) e e' v w f = 0 := by
      funext y
      simp only [component,realLift,torusLift,z,zero_apply,Complex.zero_re,
        mul_zero,Pi.zero_apply]
    rw [F]
    simp only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    positivity
  obtain ⟨L,hl,ah,vh,h⟩ := choose_scale (torusGrade 0 f) (torusGrade n f)
    (torusVectorBudget (u p) 1) (torusVectorBudget (u p) (1+n)) a0
    (torusVectorBudget_ge_one _ _) (torus_grade_mono 0 n n.zero_le _ R)
    (torusVectorBudget_ge_one _ _) n (by intro he; rw [he]) (by intro he; rw [he])
  have sg : ContDiff ℝ ∞ (back u p) := (back_smooth su low).comp (contDiff_const.prodMk contDiff_id)
  exact (scale_component sg n x b1 hl (H u su low p b L hl vh x) f R ah e e' v w).trans
    (mul_le_mul_of_nonneg_left h c)

end SAQG.Sections.Gravity.Smooth9
#print axioms SAQG.Sections.Gravity.Smooth9.component_one_high_grade
