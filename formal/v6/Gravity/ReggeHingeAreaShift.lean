import Gravity.RegisteredHingeArea

/-! Quantitative area side of the manuscript's nonlinear remainder. The
three real normalized signed squared lengths determine the proper hinge
area, with a uniform perturbation estimate away from the null Gram set. -/
namespace SAQG.Sections.Gravity.RegisteredHingeArea
open scoped BigOperators
noncomputable section

def hingeMixed (d : Fin 3→ℝ) : ℝ := (d 0+d 1-d 2)/2

theorem hingeMixed_bound (d : Fin 3→ℝ) (M : ℝ) (hd : ∀ i, |d i|≤M) :
    |hingeMixed d|≤3*M/2 := by
  unfold hingeMixed
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have ht : |d 0+d 1-d 2|≤(|d 0|+|d 1|)+|d 2| := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) (by rw [abs_neg]))
  linarith [hd 0,hd 1,hd 2]

theorem hingeMixed_sub_bound (d e : Fin 3→ℝ) (D : ℝ)
    (hd : ∀ i, |d i-e i|≤D) : |hingeMixed d-hingeMixed e|≤3*D/2 := by
  rw [show hingeMixed d-hingeMixed e=hingeMixed (d-e) by
    simp only [hingeMixed,Pi.sub_apply]; ring]
  exact hingeMixed_bound (d-e) D hd

theorem gramDet_sub_bound (d e : Fin 3→ℝ) (M D : ℝ) (hM : 0≤M)
    (hd : ∀ i,|d i|≤M) (he : ∀ i,|e i|≤M) (hdiff : ∀ i,|d i-e i|≤D) :
    |gramDet d-gramDet e|≤(13/2)*M*D := by
  have h1 : |(d 0-e 0)*d 1|≤D*M := by
    rw [abs_mul]
    exact mul_le_mul (hdiff 0) (hd 1) (abs_nonneg _) ((abs_nonneg _).trans (hdiff 0))
  have h2 : |e 0*(d 1-e 1)|≤M*D := by
    rw [abs_mul]
    exact mul_le_mul (he 0) (hdiff 1) (abs_nonneg _) hM
  have h3 : |(hingeMixed d-hingeMixed e)*(hingeMixed d+hingeMixed e)|≤(3*D/2)*(3*M) := by
    have hp := (abs_add_le (hingeMixed d) (hingeMixed e)).trans
      (add_le_add (hingeMixed_bound d M hd) (hingeMixed_bound e M he))
    rw [abs_mul]
    exact mul_le_mul (hingeMixed_sub_bound d e D hdiff) (hp.trans_eq (by ring))
      (abs_nonneg _) (by have := (abs_nonneg _).trans (hdiff 0); positivity)
  have eq : gramDet d-gramDet e=
      ((d 0-e 0)*d 1+e 0*(d 1-e 1))+
      -((hingeMixed d-hingeMixed e)*(hingeMixed d+hingeMixed e)) := by
    unfold gramDet hingeMixed
    ring
  rw [eq]
  calc
    _ ≤ (|(d 0-e 0)*d 1|+|e 0*(d 1-e 1)|)+
      |(hingeMixed d-hingeMixed e)*(hingeMixed d+hingeMixed e)| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (by rw [abs_neg]))
    _ ≤ (D*M+M*D)+(3*D/2)*(3*M) := add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

theorem hingeArea_scale_sub_bound (d e : Fin 3→ℝ) (a M D γ : ℝ) (hM : 0≤M)
    (hγ : 0<γ) (hgD : γ≤gramDet d) (hgE : γ≤gramDet e)
    (hd : ∀ i,|d i|≤M) (he : ∀ i,|e i|≤M) (hdiff : ∀ i,|d i-e i|≤D) :
    |triangleArea (fun i => a^2*d i)-triangleArea (fun i => a^2*e i)|≤
      a^2*((13/2)*M*D/(4*Real.sqrt γ)) := by
  rw [triangleArea_scale,triangleArea_scale,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  let u := Real.sqrt (gramDet d)
  let v := Real.sqrt (gramDet e)
  let q := Real.sqrt γ
  have hq : 0<q := Real.sqrt_pos.mpr hγ
  have huv : 2*q≤u+v := by
    have hu : q≤u := Real.sqrt_le_sqrt hgD
    have hv : q≤v := Real.sqrt_le_sqrt hgE
    linarith
  have hp : 0<u+v := by linarith
  have hprod : (u-v)*(u+v)=gramDet d-gramDet e := by
    have hu : u^2=gramDet d := Real.sq_sqrt (hγ.le.trans hgD)
    have hv : v^2=gramDet e := Real.sq_sqrt (hγ.le.trans hgE)
    calc
      _ = u^2-v^2 := by ring
      _ = _ := by rw [hu,hv]
  have hprod' : |u-v| *(u+v)≤(13/2)*M*D := by
    rw [←abs_of_pos hp,←abs_mul,hprod]
    exact gramDet_sub_bound d e M D hM hd he hdiff
  have hδ : |u-v| *(2*q)≤(13/2)*M*D :=
    (mul_le_mul_of_nonneg_left huv (abs_nonneg _)).trans hprod'
  change |u/2-v/2|≤(13/2)*M*D/(4*q)
  rw [←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (le_div_iff₀ (by positivity : 0<4*q)).2
  calc
    _ = |u-v| *(2*q) := by ring
    _ ≤ _ := hδ


theorem hingeArea_scale_bound (d : Fin 3→ℝ) (a M : ℝ) (hM : 0≤M)
    (hd : ∀ i,|d i|≤M) :
    |triangleArea (fun i => a^2*d i)|≤(M/2)*a^2 := by
  rw [triangleArea_scale,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm (M/2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold triangleArea
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (Real.sqrt_le_iff).2 ⟨hM,?_⟩
  have h01 : d 0*d 1≤M^2 := by
    calc
      _ ≤ |d 0*d 1| := le_abs_self _
      _ = |d 0| *|d 1| := abs_mul _ _
      _ ≤ M*M := mul_le_mul (hd 0) (hd 1) (abs_nonneg _) hM
      _ = _ := by ring
  unfold gramDet
  nlinarith only [h01,sq_nonneg ((d 0+d 1-d 2)/2)]

theorem hingeArea_scale_sub_order_two (d e : Fin 3→ℝ) (a r M D γ : ℝ)
    (hM : 0≤M) (hγ : 0<γ) (hgD : γ≤gramDet d) (hgE : γ≤gramDet e)
    (hd : ∀ i,|d i|≤M) (he : ∀ i,|e i|≤M) (hdiff : ∀ i,|d i-e i|≤D*r^2) :
    |triangleArea (fun i => a^2*d i)-triangleArea (fun i => a^2*e i)|≤
      ((13/2)*M*D/(4*Real.sqrt γ))*a^2*r^2 := by
  have hb := hingeArea_scale_sub_bound d e a M (D*r^2) γ hM hγ hgD hgE hd he hdiff
  exact hb.trans_eq (by ring)

end
end SAQG.Sections.Gravity.RegisteredHingeArea
