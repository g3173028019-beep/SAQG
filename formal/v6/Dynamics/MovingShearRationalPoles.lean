import Dynamics.MovingShearRational

/-! §30.2: no positive visible pole can cancel in the reconstructed
rational function, and the numerator fixes the corresponding compiled
projector weight. -/
namespace SAQG.Full.Dynamics.MovingShearRationalPoles
open SAQG.Full.Dynamics.MovingShearRational Polynomial Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

private theorem eval_den (D : Finset ι) (g : ι → ℝ) (r : ℝ) :
    (den D g).eval r=∏ j ∈ D, (g j-r) := by simp [den,Polynomial.eval_prod]

private theorem den_split (D : Finset ι) (g : ι → ℝ) (i : ι) (hi : i∈D) :
    den D g=(C (g i)-X)*den (D.erase i) g := by
  unfold den
  rw [mul_comm,Finset.prod_erase_mul _ _ hi]

theorem original_higher_pole_residue (D : Finset ι) (g q : ι → ℝ)
    (hd : Set.InjOn g (D:Set ι)) (i : ι) (hi : i∈D) :
    (den D g).eval (g i)=0 ∧ (den (D.erase i) g).eval (g i)≠0 ∧
      (num D g q).eval (g i)=q i*(den (D.erase i) g).eval (g i) := by
  have H (j : ι) (hj : j∈D.erase i) : g j-g i≠0 :=
    sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1
      (hd (Finset.mem_erase.mp hj).2 hi he))
  refine ⟨?_,?_,?_⟩
  · rw [den_split D g i hi,eval_mul,eval_sub,eval_C,eval_X,sub_self,zero_mul]
  · rw [eval_den]
    exact Finset.prod_ne_zero_iff.2 H
  · unfold num
    rw [Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hij
      have hi' : i∈D.erase j := Finset.mem_erase.mpr ⟨hij.symm,hi⟩
      rw [eval_mul,eval_C,den_split (D.erase j) g i hi',eval_mul,
        eval_sub,eval_X,eval_C,sub_self,zero_mul,mul_zero]
    · exact fun h => False.elim (h hi)

/-- Equal rational laws imply equality of each actual distinct visible
pole and weight (up to relabeling), not only equal values at probes. -/
theorem original_unique_visible_pole_and_weight
    (D : Finset ι) (E : Finset κ) (g q : ι → ℝ) (h p : κ → ℝ)
    (hg : Set.InjOn g (D:Set ι)) (hh : Set.InjOn h (E:Set κ))
    (hq : ∀ i ∈ D, 0<q i) (he : num D g q*den E h=num E h p*den D g)
    (i : ι) (hi : i∈D) :
    ∃ j ∈ E, g i=h j ∧ q i=p j := by
  obtain ⟨hd,hD,hN⟩ := original_higher_pole_residue D g q hg i hi
  have hNum : (num D g q).eval (g i)≠0 := by rw [hN]; exact mul_ne_zero (hq i hi).ne' hD
  have hm := congrArg (eval (g i)) he
  simp only [eval_mul,hd,mul_zero] at hm
  have hDen := (mul_eq_zero.mp hm).resolve_left hNum
  rw [eval_den,Finset.prod_eq_zero_iff] at hDen
  obtain ⟨j,hj,hE⟩ := hDen
  have hp : g i=h j := (sub_eq_zero.mp hE).symm
  obtain ⟨_,hC,hM⟩ := original_higher_pole_residue E h p hh j hj
  have hP : (C (g i)-X:ℝ[X])≠0 :=
    sub_ne_zero.mpr (by
      intro H
      have T := congrArg (fun f : ℝ[X] => f.coeff 1) H
      simp at T)
  have hC' : num D g q*den (E.erase j) h = num E h p*den (D.erase i) g := by
    apply mul_left_cancel₀ hP
    calc
      _ = num D g q*den E h := by rw [den_split E h j hj,← hp]; ring
      _ = _ := he
      _ = _ := by rw [den_split D g i hi]; ring
  have H := congrArg (eval (g i)) hC'
  rw [eval_mul,eval_mul,hN,hp,hM,← hp] at H
  refine ⟨j,hj,hp,?_⟩
  apply mul_right_cancel₀ (mul_ne_zero hD (show (den (E.erase j) h).eval (g i)≠0 from hp.symm ▸ hC))
  linear_combination H

#print axioms original_higher_pole_residue
#print axioms original_unique_visible_pole_and_weight
end
end SAQG.Full.Dynamics.MovingShearRationalPoles
