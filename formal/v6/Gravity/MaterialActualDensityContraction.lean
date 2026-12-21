import Gravity.MaterialActualCurlDifferential

/-! Original §9 ll.2427–2458. Coordinate-density divergence from
actual arrays and actual Fréchet differentiation, with the manuscript
sign in ω, not an assumed operator equality. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Matrix Filter Set
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

abbrev MaterialSmallMatrix := Matrix (Fin 4) (Fin 4) ℝ
abbrev MaterialSymbols (H : Type*) := H→Fin 4→Fin 4→Fin 4→ℝ

def actualMaterialArrayDivergence (d : Fin 4→H) (C : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (q : H) (k : Fin 4) : ℝ :=
  (∑ i,scalarPartial (fun x=>C x i k) (d i) q) +
    ∑ i,∑ j,Γ q k i j*C q i j

def actualMaterialDensityOmega (d : Fin 4→H) (C : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (q : H) (k : Fin 4) : ℝ :=
  -(((C q)⁻¹)*ᵥ(actualMaterialArrayDivergence d C Γ q)) k

def actualMaterialLoweredXi (C : H→MaterialSmallMatrix) (W : H→Fin 4→ℝ)
    (q : H) : Fin 4→ℝ :=
  ((C q)⁻¹)*ᵥ(W q)

def actualMaterialXiCovariant (d : Fin 4→H) (Γ : MaterialSymbols H)
    (X : H→Fin 4→ℝ) (q : H) (i j : Fin 4) : ℝ :=
  scalarPartial (fun x=>X x j) (d i) q-∑ k,Γ q k i j*X q k

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
theorem original_actual_material_C_raises_the_current
    (C : H→MaterialSmallMatrix) (W : H→Fin 4→ℝ) (q : H)
    (h : (C q).det≠0) :
    C q *ᵥ actualMaterialLoweredXi C W q=W q := by
  unfold actualMaterialLoweredXi
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),one_mulVec]

private theorem actual_C_raises_omega
    (d : Fin 4→H) (C : H→MaterialSmallMatrix) (Γ : MaterialSymbols H) (q : H)
    (h : (C q).det≠0) :
    C q *ᵥ actualMaterialDensityOmega d C Γ q= -actualMaterialArrayDivergence d C Γ q := by
  have hey : actualMaterialDensityOmega d C Γ q =
      -(actualMaterialLoweredXi C (actualMaterialArrayDivergence d C Γ) q) := by rfl
  rw [hey,mulVec_neg,original_actual_material_C_raises_the_current C _ q h]

private theorem partial_sum_product (e : H) (q : H) (A B : Fin 4→H→ℝ)
    (hA : ∀ j,DifferentiableAt ℝ (A j) q) (hB : ∀ j,DifferentiableAt ℝ (B j) q) :
    scalarPartial (fun x=>∑ j,A j x*B j x) e q =
      ∑ j,(scalarPartial (A j) e q*B j q + A j q*scalarPartial (B j) e q) := by
  let ev : (H→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) e
  have HD := HasFDerivAt.fun_sum (u:=Finset.univ)
    (fun j _=>(hA j).hasFDerivAt.fun_mul (hB j).hasFDerivAt)
  change ev (fderiv ℝ (fun x=>∑ j,A j x*B j x) q)=_
  rw [HD.fderiv,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change A j q*scalarPartial (B j) e q+B j q*scalarPartial (A j) e q=_
  ring

/-- Contraction of the honest covariant variation with C converts to
D_iW^i for W=Cξ. This is pointwise valid with the actual coordinate
Christoffels substituted; the array C is symmetric and invertible. -/
theorem original_actual_material_C_density_contraction
    (d : Fin 4→H) (C : H→MaterialSmallMatrix) (Γ : MaterialSymbols H)
    (X : H→Fin 4→ℝ) (q : H)
    (hC : ∀ i j,DifferentiableAt ℝ (fun x=>C x i j) q)
    (hX : ∀ i,DifferentiableAt ℝ (fun x=>X x i) q)
    (sym : ∀ i j,C q i j=C q j i) (hn : (C q).det≠0) :
    (∑ i,∑ j,C q i j*actualMaterialXiCovariant d Γ X q i j) =
      ∑ i, materialDensityDerivative (d i) (fun x=>actualMaterialDensityOmega d C Γ x i)
        (fun x=>(C x *ᵥ X x) i) q := by
  let A := fun i j=> C q i j*scalarPartial (fun x=>X x j) (d i) q
  let B := fun i j=> scalarPartial (fun x=>C x i j) (d i) q*X q j
  let J := fun i j k=> C q i j*(Γ q k i j*X q k)
  let Ω := actualMaterialDensityOmega d C Γ q
  have row (i : Fin 4) :
      materialDensityDerivative (d i) (fun x=>actualMaterialDensityOmega d C Γ x i)
        (fun x=>(C x *ᵥ X x) i) q =
        (∑ j,(B i j+A i j))+Ω i * (C q *ᵥ X q) i := by
    unfold materialDensityDerivative
    rw [show scalarPartial (fun x=>(C x *ᵥ X x) i) (d i) q =
        (∑ j,(B i j+A i j)) from partial_sum_product (d i) q _ _ (hC i) hX]
  have R (i j : Fin 4) :
      C q i j*actualMaterialXiCovariant d Γ X q i j=A i j-∑ k,J i j k := by
    unfold actualMaterialXiCovariant
    rw [mul_sub,Finset.mul_sum]
  have Jswap : (∑ i,∑ j,∑ k,J i j k)=∑ k,∑ i,∑ j,J i j k := by
    calc
      _ = ∑ i,∑ k,∑ j,J i j k := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  have ωpair : (∑ i,Ω i*(C q *ᵥ X q) i) =
      -∑ k, actualMaterialArrayDivergence d C Γ q k * X q k := by
    have HΩ : C q *ᵥ Ω= -actualMaterialArrayDivergence d C Γ q := actual_C_raises_omega d C Γ q hn
    calc
       _ = ∑ i,∑ k,Ω i*(C q i k*X q k) := by simp only [mulVec,dotProduct,Finset.mul_sum]
       _ = ∑ k,(C q *ᵥ Ω) k*X q k := by
         rw [Finset.sum_comm]
         apply Finset.sum_congr rfl
         intro k _
         simp only [mulVec,dotProduct,Finset.sum_mul]
         apply Finset.sum_congr rfl
         intro i _
         rw [sym i k]
         ring
       _ = _ := by rw [HΩ]; simp
  have divpair : (∑ k,actualMaterialArrayDivergence d C Γ q k*X q k)=
      (∑ i,∑ j,B i j)+(∑ i,∑ j,∑ k,J i j k) := by
    rw [Jswap, show (∑ i,∑ j,B i j)=∑ k,∑ i,B i k from Finset.sum_comm,
      ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [actualMaterialArrayDivergence,add_mul,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold J
    ring
  simp_rw [R,row,Finset.sum_sub_distrib,Finset.sum_add_distrib,ωpair,divpair]
  generalize (∑ i,∑ j,A i j) = a
  generalize (∑ i,∑ j,B i j) = b
  generalize (∑ i,∑ j,∑ k,J i j k) = c
  ring

#print axioms original_actual_material_C_raises_the_current
#print axioms original_actual_material_C_density_contraction
end SAQG.Sections.Gravity.MaterialGramConnection
