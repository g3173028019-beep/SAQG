import Gravity.MaterialNashTorusPowerSupport

/-! True m-fold Fourier convolution and a polynomial high/low estimate
for powers of a periodic function. For m>0 the growth constant is
m^k, sharper than m^max(k,1), even at grade zero. -/
noncomputable section
open Finset MeasureTheory UnitAddTorus
open scoped BigOperators Topology
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "T" => Torus ι
local notation "W" => Wave ι

private theorem gradeZeroNorm (f : C(T,ℂ)) (F : TorusRapid f) :
    Summable (fun n : W=>‖coeffLin n f‖) := by
  have S := F 0
  change Summable (fun n : W=>torusGradeTerm 0 f n) at S
  simpa only [torusGradeTerm,pow_zero,one_mul] using S

theorem actual_torus_grade_of_labelled_modes {α : Type*} (f : C(T,ℂ))
    (k : ℕ) (a : α→ℂ) (l : α→W)
    (E : (∑' x, a x • mFourier (l x))=f)
    (S : Summable (fun x=>waveWeight (l x)^k*‖a x‖)) :
    Summable (torusGradeTerm k f) ∧
      torusGrade k f≤∑' x,waveWeight (l x)^k*‖a x‖ := by
  let v := fun x => waveWeight (l x)^k*‖a x‖
  let K := fun p : α×W => if p.2=l p.1 then v p.1 else 0
  have Kn (p : α×W) : 0≤K p := by
    unfold K
    split
    · exact mul_nonneg (pow_nonneg (waveWeight_pos _).le _) (norm_nonneg _)
    · exact le_rfl
  have Sf : Summable (fun x=>‖a x • mFourier (l x)‖) := by
    apply S.of_nonneg_of_le (fun _=>norm_nonneg _)
    intro x
    rw [norm_smul,mFourier_norm,mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_waveWeight _))
  have C (x : α) : HasSum (fun n : W=>K (x,n)) (v x) := hasSum_ite_eq (l x) (v x)
  have J : Summable K := (summable_prod_of_nonneg Kn).2
    ⟨fun x=>(C x).summable,by simp_rw [(C _).tsum_eq]; exact S⟩
  have JR := (summable_prod_of_nonneg (f:=fun p : W×α=>K (p.2,p.1))
    (fun p=>Kn _)).1 J.prod_symm
  have E₁ (n : W) : coeffLin n f=∑' x, if n=l x then a x else 0 := by
    have H := congrArg (coeffCLM n) E
    rw [(coeffCLM n).map_tsum Sf.of_norm] at H
    change (∑' x, coeffLin n (a x • mFourier (l x)))=coeffLin n f at H
    rw [← H]
    apply tsum_congr
    intro x
    rw [map_smul,coeffLin_basis]
    split <;> simp
  have B (n : W) : torusGradeTerm k f n ≤ ∑' x,K (x,n) := by
    have H : Summable (fun x => ‖if n=l x then a x else 0‖) := by
      apply Sf.of_nonneg_of_le (fun _=>norm_nonneg _)
      intro x
      rw [norm_smul,mFourier_norm,mul_one]
      split
      · rfl
      · rw [norm_zero]; exact norm_nonneg _
    unfold torusGradeTerm
    rw [E₁]
    apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm H)
      (pow_nonneg (waveWeight_pos n).le _)).trans_eq
    rw [← tsum_mul_left]
    apply tsum_congr
    intro x
    unfold K v
    split
    · rename_i h
      rw [h]
    · rw [norm_zero,mul_zero]
  have H := JR.2.of_nonneg_of_le (torusGradeTerm_nonneg _ _) B
  refine ⟨H,?_⟩
  calc
    _ ≤ ∑' n,∑' x,K (x,n) := H.tsum_le_tsum B JR.2
    _ = ∑' x,∑' n,K (x,n) := J.tsum_comm
    _ = _ := tsum_congr fun x=>(C x).tsum_eq

private theorem product_of_modes {m : ℕ} (a : Fin m→ℂ) (l : Fin m→W) :
    (∏ j,a j • mFourier (l j)) = (∏ j,a j) • mFourier (∑ j,l j) := by
  ext x
  change (∏ j,a j • mFourier (l j)) x = ((∏ j,a j) • mFourier (∑ j,l j)) x
  simp only [prod_apply,smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  congr 1
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [mFourier_zero]
  | @insert j s hj IH =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj,mFourier_add,IH]

private theorem power_mode_expansion (m : ℕ) (f : C(T,ℂ)) (F : TorusRapid f) :
    (∑' p : Fin m→W, (∏ j,coeffLin (p j) f) • mFourier (∑ j,p j))=f^m := by
  let h := fun n : W => coeffLin n f • mFourier n
  have H : Summable (fun n=>‖h n‖) := by
    simpa only [h,norm_smul,mFourier_norm,mul_one] using gradeZeroNorm f F
  have E : (∑' n,h n)=f :=
    (hasSum_mFourier_series_of_summable (f:=f) (gradeZeroNorm f F).of_norm).tsum_eq
  have P : (∑' p : Fin m→W, ∏ j : Fin m,h (p j)) =
      ∏ _ : Fin m,∑' n,h n :=
    (nash_finite_product_sums m (fun _ : Fin m =>h) (fun _=>H)).2
  calc
    _ = ∑' p : Fin m→W,∏ j : Fin m,h (p j) :=
      tsum_congr fun p=> (product_of_modes (fun j=>coeffLin (p j) f) p).symm
    _ = ∏ _ : Fin m,∑' n,h n := P
    _ = ∏ _ : Fin m,f := Finset.prod_congr rfl fun _ _=>E
    _ = _ := by rw [Finset.prod_const,Finset.card_fin]

private theorem waveWeight_sum (m : ℕ) (M : 0<m) (p : Fin m→W) :
    waveWeight (∑ j,p j) ≤ ∑ j,waveWeight (p j) := by
  have U (s : Finset (Fin m)) :
      waveOrder (∑ j∈s,p j)≤∑ j∈s,waveOrder (p j) := by
    induction s using Finset.induction_on with
    | empty => simp [waveOrder]
    | @insert j s H ih =>
      rw [Finset.sum_insert H,Finset.sum_insert H]
      refine le_trans ?_ (Nat.add_le_add_left ih _)
      unfold waveOrder
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _=>Int.natAbs_add_le _ _
  have V : (waveOrder (∑ j,p j):ℝ)≤∑ j : Fin m,(waveOrder (p j):ℝ) := by
    exact_mod_cast U Finset.univ
  have R : (1:ℝ)≤m := by exact_mod_cast M
  unfold waveWeight
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_fin,nsmul_eq_mul,mul_one]
  linarith

private theorem one_slot_mass (m k : ℕ) (f : C(T,ℂ)) (F : TorusRapid f) (i : Fin m) :
    let h := fun p : Fin m→W => (waveWeight (p i))^k * ∏ j,‖coeffLin (p j) f‖
    Summable h ∧ (∑' p,h p)=torusGrade k f*(torusGrade 0 f)^(m-1) := by
  let b := fun j : Fin m => if j=i then k else 0
  have A (p : Fin m→W) :
      (∏ j,torusGradeTerm (b j) f (p j)) =
        (waveWeight (p i))^k * ∏ j,‖coeffLin (p j) f‖ := by
    simp only [torusGradeTerm,Finset.prod_mul_distrib,b]
    have L (j : Fin m) : waveWeight (p j)^(if j=i then k else 0)=
        if j=i then waveWeight (p j)^k else 1 := by split <;> simp
    simp only [L,Fintype.prod_ite_eq']
  have R := nash_real_finite_product_sums m (fun j=>torusGradeTerm (b j) f)
    (fun j=>torusGradeTerm_nonneg (b j) f) (fun j=>F (b j))
  change Summable (fun p : Fin m→W => (waveWeight (p i))^k * ∏ j,‖coeffLin (p j) f‖) ∧ _
  refine ⟨by simpa only [A] using R.1,?_⟩
  simp_rw [A] at R
  rw [R.2]
  change (∏ j, torusGrade (b j) f)=_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have J : (∏ j∈(Finset.univ : Finset (Fin m)).erase i,torusGrade (b j) f)=
      (torusGrade 0 f)^(m-1) := by
    have J' : (∏ j∈(Finset.univ : Finset (Fin m)).erase i,torusGrade (b j) f)=
        ∏ j∈(Finset.univ : Finset (Fin m)).erase i,torusGrade 0 f :=
      Finset.prod_congr rfl fun j hj=>by simp [b,Finset.ne_of_mem_erase hj]
    rw [J',Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_fin]
  rw [J]
  simp [b]

theorem actual_torus_tame_power (m k : ℕ) (M : 0<m) (f : C(T,ℂ)) (F : TorusRapid f) :
    Summable (torusGradeTerm k (f^m)) ∧
    torusGrade k (f^m)≤(m:ℝ)^k*torusGrade k f*(torusGrade 0 f)^(m-1) := by
  let A := fun p : Fin m→W=>∏ j,coeffLin (p j) f
  let L := fun p : Fin m→W => ∑ j,p j
  let B := fun (i : Fin m) (p : Fin m→W) => waveWeight (p i)^k*∏ j,‖coeffLin (p j) f‖
  let C := fun p : Fin m→W => ((m:ℝ)^k*(m:ℝ)⁻¹)*(∑ i, B i p)
  have M' : (0:ℝ)<m := by exact_mod_cast M
  have H (p : Fin m→W) : waveWeight (L p)^k * ‖A p‖≤C p := by
    dsimp only [A,L,C]
    rw [norm_prod]
    have J := (pow_le_pow_left₀ (waveWeight_pos _).le (waveWeight_sum m M p) k).trans
      (nash_weighted_finite_jensen m k M (fun j => waveWeight (p j)) (fun j=>(waveWeight_pos _).le))
    apply (mul_le_mul_of_nonneg_right J (Finset.prod_nonneg fun _ _=>norm_nonneg _)).trans_eq
    calc
      _ = ((m:ℝ)^k * (m:ℝ)⁻¹)*((∑ j : Fin m,waveWeight (p j)^k) *
          (∏ i : Fin m,‖coeffLin (p i) f‖)) := by ring
      _ = _ := by rw [Finset.sum_mul]
  have PS (i : Fin m) := one_slot_mass m k f F i
  have CS : Summable C := (summable_sum (s:=Finset.univ) (fun i _=>(PS i).1)).mul_left _
  have P : Summable (fun p=>waveWeight (L p)^k*‖A p‖) :=
    CS.of_nonneg_of_le (fun p=>mul_nonneg (pow_nonneg (waveWeight_pos _).le _) (norm_nonneg _)) H
  have G := actual_torus_grade_of_labelled_modes (f^m) k A L (power_mode_expansion m f F) P
  refine ⟨G.1,G.2.trans ((P.tsum_le_tsum H CS).trans_eq ?_)⟩
  unfold C
  rw [tsum_mul_left]
  have U : HasSum (fun p : Fin m→W=>∑ i, B i p)
      (∑ i : Fin m,torusGrade k f*(torusGrade 0 f)^(m-1)) :=
    hasSum_sum (s:=Finset.univ) (fun i _=> (PS i).2 ▸ (PS i).1.hasSum)
  rw [U.tsum_eq,Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
  field_simp [M'.ne']

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_grade_of_labelled_modes
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_tame_power
