import Gravity.NormalScalarDensityBound

/-! Normal-coordinate inverse and determinant square root inherit
O(r²) from actual metric component closeness. These are ordinary
matrix identities and bounds, not assumptions on curvature. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

abbrev Matrix4 := Matrix (Fin 4) (Fin 4) ℝ

theorem actual_inverse_metric_difference (G H U V : Matrix4)
    (hU : U*G=1) (hV : H*V=1) : U-V=U*(H-G)*V := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc U H V,hV,Matrix.mul_one,hU,Matrix.one_mul]

private theorem norm_sum_four (f : Fin 4→ℝ) (C : ℝ) (h : ∀ i, |f i|≤C) :
    |∑ i : Fin 4,f i|≤4*C := by
  calc
    _ ≤ ∑ i : Fin 4,|f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4,C := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

theorem actual_inverse_metric_difference_bound (G H U V : Matrix4)
    (hU : U*G=1) (hV : H*V=1) (K D : ℝ) (hK : 0≤K) (hD : 0≤D)
    (u : ∀ i j, |U i j|≤K) (v : ∀ i j,|V i j|≤K)
    (g : ∀ i j, |G i j-H i j|≤D) (i j : Fin 4) :
    |U i j-V i j|≤16*K^2*D := by
  change |(U-V) i j|≤_
  rw [actual_inverse_metric_difference G H U V hU hV,Matrix.mul_apply]
  have hi (k : Fin 4) : |(U*(H-G)) i k|≤4*(K*D) := by
    rw [Matrix.mul_apply]
    apply norm_sum_four
    intro l
    rw [abs_mul,Matrix.sub_apply,abs_sub_comm]
    exact mul_le_mul (u i l) (g l k) (abs_nonneg _) hK
  have h := norm_sum_four (fun k => (U*(H-G)) i k*V k j) (4*(K*D)*K) (fun k => by
    rw [abs_mul]
    exact mul_le_mul (hi k) (v k j) (abs_nonneg _) (by positivity))
  simpa only [show 4*(4*(K*D)*K)=16*K^2*D by ring] using h

private theorem four_factor_perturbation (u v : Fin 4→ℝ) (K D : ℝ)
    (hK : 0≤K) (hD : 0≤D) (hu : ∀ i,|u i|≤K) (hv : ∀ i,|v i|≤K)
    (h : ∀ i,|u i-v i|≤D) :
    |(∏ i : Fin 4,u i)-(∏ i : Fin 4,v i)|≤4*K^3*D := by
  let p₀ := (u 0-v 0)*u 1*u 2*u 3
  let p₁ := v 0*(u 1-v 1)*u 2*u 3
  let p₂ := v 0*v 1*(u 2-v 2)*u 3
  let p₃ := v 0*v 1*v 2*(u 3-v 3)
  have hprod (a b c d : ℝ) (H₀ H₁ H₂ H₃ : ℝ)
      (h₀ : |a|≤H₀) (h₁ : |b|≤H₁) (h₂ : |c|≤H₂) (h₃ : |d|≤H₃) :
      |a*b*c*d|≤H₀*H₁*H₂*H₃ := by
    simp only [abs_mul]
    have hz₀ := (abs_nonneg _).trans h₀
    have hz₁ := (abs_nonneg _).trans h₁
    have hz₂ := (abs_nonneg _).trans h₂
    exact mul_le_mul (mul_le_mul (mul_le_mul h₀ h₁ (abs_nonneg _) hz₀) h₂
      (abs_nonneg _) (mul_nonneg hz₀ hz₁)) h₃ (abs_nonneg _) (by positivity)
  have hb₀ : |p₀|≤K^3*D := (hprod _ _ _ _ _ _ _ _ (h 0) (hu 1) (hu 2) (hu 3)).trans_eq (by ring)
  have hb₁ : |p₁|≤K^3*D := (hprod _ _ _ _ _ _ _ _ (hv 0) (h 1) (hu 2) (hu 3)).trans_eq (by ring)
  have hb₂ : |p₂|≤K^3*D := (hprod _ _ _ _ _ _ _ _ (hv 0) (hv 1) (h 2) (hu 3)).trans_eq (by ring)
  have hb₃ : |p₃|≤K^3*D := (hprod _ _ _ _ _ _ _ _ (hv 0) (hv 1) (hv 2) (h 3)).trans_eq (by ring)
  rw [show (∏ i : Fin 4,u i)-(∏ i : Fin 4,v i)=p₀+p₁+p₂+p₃ by
    simp only [Fin.prod_univ_four,p₀,p₁,p₂,p₃]; ring]
  calc
    _ ≤ |p₀|+|p₁|+|p₂|+|p₃| :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ K^3*D+K^3*D+K^3*D+K^3*D :=
      add_le_add (add_le_add (add_le_add hb₀ hb₁) hb₂) hb₃
    _ = _ := by ring

theorem determinant_difference_bound (G H : Matrix4) (K D : ℝ) (hK : 0≤K) (hD : 0≤D)
    (hg : ∀ i j,|G i j|≤K) (hh : ∀ i j,|H i j|≤K)
    (diff : ∀ i j,|G i j-H i j|≤D) :
    |G.det-H.det|≤96*K^3*D := by
  rw [Matrix.det_apply,Matrix.det_apply,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hx (σ : Equiv.Perm (Fin 4)) :
      |Equiv.Perm.sign σ • (∏ i, G (σ i) i)-Equiv.Perm.sign σ • (∏ i,H (σ i) i)|≤4*K^3*D := by
    rw [←smul_sub,Units.smul_def,zsmul_eq_mul,abs_mul]
    have hs : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)|=1 := Equiv.Perm.sign_abs σ
    have hs' : |(((Equiv.Perm.sign σ : ℤˣ) : ℤ):ℝ)|=1 := by exact_mod_cast hs
    rw [hs',one_mul]
    exact four_factor_perturbation _ _ K D hK hD (fun i => hg (σ i) i) (fun i => hh (σ i) i)
      (fun i => diff (σ i) i)
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin 4), 4*K^3*D := Finset.sum_le_sum (fun σ _ => hx σ)
    _ = _ := by norm_num [Fintype.card_perm]; ring

theorem lorentz_volumeFactor_difference (G H : Matrix4) (K D γ : ℝ)
    (hK : 0≤K) (hD : 0≤D) (hγ : 0<γ) (hG : γ≤-G.det) (hH : γ≤-H.det)
    (mG : ∀ i j,|G i j|≤K) (mH : ∀ i j,|H i j|≤K)
    (diff : ∀ i j,|G i j-H i j|≤D) :
    |Real.sqrt (-G.det)-Real.sqrt (-H.det)|≤(96*K^3*D)/(2*Real.sqrt γ) := by
  let u := Real.sqrt (-G.det)
  let v := Real.sqrt (-H.det)
  let q := Real.sqrt γ
  have hq : 0<q := Real.sqrt_pos.mpr hγ
  have huv : 2*q≤u+v := by
    have hu : q≤u := Real.sqrt_le_sqrt hG
    have hv : q≤v := Real.sqrt_le_sqrt hH
    linarith
  have hp : 0<u+v := by linarith
  have hprod : (u-v)*(u+v)=(-G.det)-(-H.det) := by
    have hu : u^2=-G.det := Real.sq_sqrt (hγ.le.trans hG)
    have hv : v^2=-H.det := Real.sq_sqrt (hγ.le.trans hH)
    calc
      _=u^2-v^2 := by ring
      _=_ := by rw [hu,hv]
  have hdiff : |u-v| * (u+v)≤96*K^3*D := by
    rw [←abs_of_pos hp,←abs_mul,hprod,neg_sub_neg,abs_sub_comm]
    exact determinant_difference_bound G H K D hK hD mG mH diff
  exact (le_div_iff₀ (by positivity : 0<2*q)).2
    ((mul_le_mul_of_nonneg_left huv (abs_nonneg _)).trans hdiff)

end
end SAQG.Sections.Gravity.ReggeInterpolation
