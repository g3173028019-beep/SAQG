import Causal.CanonicalAngleSlope
import Causal.OrientedTetClosure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Local Lorentzian Schläfli algebra in barycentric conormal variables.
The zero-sum identity here is for the five actual affine coordinate
gradients, not an assumed zero sum of angular work. The relation
between the conormal normalization and the normal-plane Gram supplies
the signed area factor needed to regroup simplex wedges. -/
namespace SAQG.Causal.FacetTransport
open Filter Matrix
open scoped Topology BigOperators Matrix
noncomputable section

def barycentricCovector : Fin 5→Fin 4→ℝ :=
  Fin.cases (fun _ => -1) (fun i a => if a=i then 1 else 0)

theorem barycentric_covectors_sum_zero (a : Fin 4) :
    (∑ i : Fin 5, barycentricCovector i a)=0 := by
  rw [Fin.sum_univ_succ]
  simp [barycentricCovector]

def barycentricConormalGram (G : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 5) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, barycentricCovector i a * G⁻¹ a b * barycentricCovector j b

theorem actual_barycentric_gram_rows_zero (G : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 5) :
    (∑ j : Fin 5, barycentricConormalGram G i j)=0 := by
  have E (j : Fin 5) :
      barycentricConormalGram G i j =
        ∑ b : Fin 4, (∑ a : Fin 4, barycentricCovector i a*G⁻¹ a b)*barycentricCovector j b := by
    unfold barycentricConormalGram
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  simp_rw [E]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,barycentric_covectors_sum_zero,mul_zero,Finset.sum_const_zero]

theorem actual_barycentric_gram_columns_zero (G : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 5) :
    (∑ i : Fin 5, barycentricConormalGram G i j)=0 := by
  have E (i : Fin 5) : barycentricConormalGram G i j =
      ∑ a : Fin 4, barycentricCovector i a*(∑ b : Fin 4, G⁻¹ a b*barycentricCovector j b) := by
    unfold barycentricConormalGram
    simp only [Finset.mul_sum,mul_assoc]
  simp_rw [E]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,barycentric_covectors_sum_zero,zero_mul,Finset.sum_const_zero]

def conormalPair (M : Fin 5→Fin 5→ℝ→ℝ) (q : Fin 5→ℝ→ℝ) (i j : Fin 5) (t : ℝ) : ℝ :=
  M i j t/(q i t*q j t)

def conormalPairSlope (M dM : Fin 5→Fin 5→ℝ) (q dq : Fin 5→ℝ) (i j : Fin 5) : ℝ :=
  (dM i j-(dq i/q i)*M i j-M i j*(dq j/q j))/(q i*q j)

theorem conormal_pair_derivative (M : Fin 5→Fin 5→ℝ→ℝ) (q : Fin 5→ℝ→ℝ)
    (dM : Fin 5→Fin 5→ℝ) (dq : Fin 5→ℝ) (t : ℝ)
    (i j : Fin 5) (hqi : q i t≠0) (hqj : q j t≠0)
    (DM : HasDerivAt (M i j) (dM i j) t) (DI : HasDerivAt (q i) (dq i) t)
    (DJ : HasDerivAt (q j) (dq j) t) :
    HasDerivAt (conormalPair M q i j) (conormalPairSlope (fun i j => M i j t) dM (fun i => q i t) dq i j) t := by
  have H := DM.fun_div (DI.mul DJ) (mul_ne_zero hqi hqj)
  convert H using 1
  · rfl
  · unfold conormalPairSlope
    simp only [Pi.mul_apply]
    field_simp [hqi,hqj]
    ring

/-- The actual conormal Gram of a varying simplex has row and column
sums zero at every parameter. Differentiating its normalized timelike
pairings therefore causes zero weighted work. The weights are the
*unnormalized* conormal lengths, common to the two adjacent wedges. -/
theorem barycentric_normalized_pair_weighted_work_zero
    (G : ℝ→Matrix (Fin 4) (Fin 4) ℝ) (q : Fin 5→ℝ→ℝ)
    (t : ℝ) (dM : Fin 5→Fin 5→ℝ) (dq : Fin 5→ℝ)
    (qp : ∀ i, q i t≠0)
    (DG : ∀ i j, HasDerivAt (fun s => barycentricConormalGram (G s) i j) (dM i j) t) :
    (∑ i : Fin 5, ∑ j : Fin 5, (q i t*q j t)*
      conormalPairSlope (fun i j => barycentricConormalGram (G t) i j) dM (fun i => q i t) dq i j)=0 := by
  have Hr (i : Fin 5) : (∑ j : Fin 5,dM i j)=0 := by
    have H := HasDerivAt.fun_sum (u:=Finset.univ) (fun (j : Fin 5) _ => DG i j)
    have H0 := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall (fun s => actual_barycentric_gram_rows_zero (G s) i))
    exact H.unique H0
  have C (i j : Fin 5) :
      (q i t*q j t)*conormalPairSlope (fun i j => barycentricConormalGram (G t) i j)
        dM (fun i => q i t) dq i j =
      dM i j-(dq i/q i t)*barycentricConormalGram (G t) i j-
        barycentricConormalGram (G t) i j*(dq j/q j t) := by
    unfold conormalPairSlope
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ (mul_ne_zero (qp i) (qp j))]
  have R : (∑ i : Fin 5, ∑ j : Fin 5, (dq i/q i t)*barycentricConormalGram (G t) i j)=0 := by
    simp only [← Finset.mul_sum,actual_barycentric_gram_rows_zero,mul_zero,Finset.sum_const_zero]
  have L : (∑ i : Fin 5, ∑ j : Fin 5, barycentricConormalGram (G t) i j*(dq j/q j t))=0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,actual_barycentric_gram_columns_zero,zero_mul,Finset.sum_const_zero]
  simp only [C,Finset.sum_sub_distrib,R,L,Hr,Finset.sum_const_zero,sub_zero]

/-- The Lorentz normal 2-plane has spacelike rays with Gram u,v,g,
so the two unnormalized dual conormals have squares -v/Δ² and
-u/Δ² and pairing g/Δ². Their normalized pairing has precisely the
same sign and cross normalization used by the canonical angle. -/
theorem inverse_normal_pairing (u v g : ℝ) (hu : 0<u) (hv : 0<v) (hΔ : 0<g^2-u*v) :
    (g/(g^2-u*v))/(√(v/(g^2-u*v))*√(u/(g^2-u*v)))=normalizeGram u v g := by
  have p := Real.sqrt_pos.2 hu
  have q := Real.sqrt_pos.2 hv
  have r := Real.sqrt_pos.2 hΔ
  unfold normalizeGram
  rw [Real.sqrt_div hv.le,Real.sqrt_div hu.le]
  field_simp [p.ne',q.ne',r.ne',hΔ.ne']
  rw [Real.sq_sqrt hΔ.le]

/-- With δ the tangent two-plane determinant and Δ² the negative normal
Gram determinant, the actual geometric area is √δ/2. This proves the
precise area factor converting the signed angle slope to the normalized
conormal work, with no normalization inferred from the target Hessian. -/
theorem inverse_normal_pair_area_factor (δ u v g : ℝ)
    (hδ : 0<δ) (hu : 0<u) (hv : 0<v) (hΔ : 0<g^2-u*v) :
    (√δ/2)*(√u*√v/√(g^2-u*v)) =
      (√(δ*(g^2-u*v))/2)*(√(v/(g^2-u*v))*√(u/(g^2-u*v))) := by
  rw [Real.sqrt_mul hδ.le,Real.sqrt_div hv.le,Real.sqrt_div hu.le]
  field_simp [(Real.sqrt_pos.2 hΔ).ne']

#print axioms actual_barycentric_gram_rows_zero
#print axioms barycentric_normalized_pair_weighted_work_zero
#print axioms inverse_normal_pairing
#print axioms inverse_normal_pair_area_factor
end
end SAQG.Causal.FacetTransport
