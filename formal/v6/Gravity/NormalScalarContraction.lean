import Gravity.NormalScalarDensityBound

/-! The constant-metric smooth-density comparison is exactly the same
raised double-divergence minus trace Laplacian used by the tested
distribution limit. Signs follow by finite coordinate reindexing. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

abbrev FourCoordinateIndices := Fin 4 × Fin 4 × Fin 4 × Fin 4

def sumCoordinate4 (f : Fin 4→Fin 4→Fin 4→Fin 4→ℝ) : ℝ :=
  ∑ x : FourCoordinateIndices,f x.1 x.2.1 x.2.2.1 x.2.2.2

theorem sumCoordinate4_unpack (f : Fin 4→Fin 4→Fin 4→Fin 4→ℝ) :
    sumCoordinate4 f=∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ l : Fin 4,f i j k l := by
  simp only [sumCoordinate4,Fintype.sum_prod_type]

private def interchangeIJ : Equiv.Perm FourCoordinateIndices where
  toFun x := (x.2.1,x.1,x.2.2.1,x.2.2.2)
  invFun x := (x.2.1,x.1,x.2.2.1,x.2.2.2)
  left_inv x := by rcases x with ⟨i,j,k,l⟩; rfl
  right_inv x := by rcases x with ⟨i,j,k,l⟩; rfl

private def interchangeKL : Equiv.Perm FourCoordinateIndices where
  toFun x := (x.1,x.2.1,x.2.2.2,x.2.2.1)
  invFun x := (x.1,x.2.1,x.2.2.2,x.2.2.1)
  left_inv x := by rcases x with ⟨i,j,k,l⟩; rfl
  right_inv x := by rcases x with ⟨i,j,k,l⟩; rfl

private def diagonalOrder : Equiv.Perm FourCoordinateIndices where
  toFun x := (x.2.2.1,x.1,x.2.2.2,x.2.1)
  invFun x := (x.2.1,x.2.2.2,x.1,x.2.2.1)
  left_inv x := by rcases x with ⟨i,j,k,l⟩; rfl
  right_inv x := by rcases x with ⟨i,j,k,l⟩; rfl

private def traceOrder : Equiv.Perm FourCoordinateIndices where
  toFun x := (x.2.2.1,x.2.2.2,x.1,x.2.1)
  invFun x := (x.2.2.1,x.2.2.2,x.1,x.2.1)
  left_inv x := by rcases x with ⟨i,j,k,l⟩; rfl
  right_inv x := by rcases x with ⟨i,j,k,l⟩; rfl

private def traceOrderSwap : Equiv.Perm FourCoordinateIndices where
  toFun x := (x.2.1,x.1,x.2.2.2,x.2.2.1)
  invFun x := (x.2.1,x.1,x.2.2.2,x.2.2.1)
  left_inv x := by rcases x with ⟨i,j,k,l⟩; rfl
  right_inv x := by rcases x with ⟨i,j,k,l⟩; rfl

private def combine2 (f : Fin 4→Fin 4→Fin 4→Fin 4→ℝ) (x : FourCoordinateIndices) : ℝ :=
  f x.1 x.2.1 x.2.2.1 x.2.2.2

theorem flatScalarDensity_eq_weight
    (μ : ℝ) (U : MetricComponents) (H : SecondMetricJet)
    (hU : ∀ i j,U i j=U j i) (hH : ∀ d e i j,H d e i j=H d e j i) :
    flatScalarDensity μ U H=
      μ*sumCoordinate4 (fun a b i j => weight U a b i j*H a b i j) := by
  let f₁ := fun i j k l => U i j*U k l*H k i l j
  let f₂ := fun i j k l => U i j*U k l*H k j l i
  let f₃ := fun i j k l => U i j*U k l*H k l i j
  let f₄ := fun i j k l => U i j*U k l*H j i l k
  let f₅ := fun i j k l => U i j*U k l*H j k l i
  let f₆ := fun i j k l => U i j*U k l*H j l i k
  let diag := fun a b i j => U a i*U b j*H a b i j
  let tr := fun a b i j => U a b*U i j*H a b i j
  have hRaw (i j : Fin 4) :
      μ*U i j*linearRicci U H i j = ∑ k : Fin 4,∑ l : Fin 4,
        (μ/2)*(f₁ i j k l+f₂ i j k l-f₃ i j k l-f₄ i j k l-f₅ i j k l+f₆ i j k l) := by
    unfold linearRicci raisedConnection
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [loweredFirstConnection,f₁,f₂,f₃,f₄,f₅,f₆]
    ring
  have h₁ : sumCoordinate4 f₁=sumCoordinate4 diag := by
    unfold sumCoordinate4
    calc
      _ = ∑ x : FourCoordinateIndices,combine2 diag (diagonalOrder x) := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp [f₁,diag,combine2,diagonalOrder]
        ring
      _ = _ := Equiv.sum_comp diagonalOrder (combine2 diag)
  have h₂ : sumCoordinate4 f₂=sumCoordinate4 f₁ := by
    unfold sumCoordinate4
    calc
      _ = ∑ x : FourCoordinateIndices,combine2 f₁ (interchangeIJ x) := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp [f₁,f₂,combine2,interchangeIJ]
        rw [hU x.1 x.2.1]
      _ = _ := Equiv.sum_comp interchangeIJ (combine2 f₁)
  have h₃ : sumCoordinate4 f₃=sumCoordinate4 tr := by
    unfold sumCoordinate4
    calc
      _ = ∑ x : FourCoordinateIndices,combine2 tr (traceOrder x) := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp [f₃,tr,combine2,traceOrder]
        ring
      _ = _ := Equiv.sum_comp traceOrder (combine2 tr)
  have h₄ : sumCoordinate4 f₄=sumCoordinate4 tr := by
    unfold sumCoordinate4
    calc
      _ = ∑ x : FourCoordinateIndices,combine2 tr (traceOrderSwap x) := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp [f₄,tr,combine2,traceOrderSwap]
        rw [hU x.1 x.2.1,hU x.2.2.1 x.2.2.2]
      _ = _ := Equiv.sum_comp traceOrderSwap (combine2 tr)
  have h₆ : sumCoordinate4 f₆=sumCoordinate4 f₅ := by
    unfold sumCoordinate4
    calc
      _ = ∑ x : FourCoordinateIndices,combine2 f₅ (interchangeKL x) := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp [f₅,f₆,combine2,interchangeKL]
        rw [hU x.2.2.1 x.2.2.2,hH x.2.1 x.2.2.2 x.1 x.2.2.1]
      _ = _ := Equiv.sum_comp interchangeKL (combine2 f₅)
  have hsum :
      flatScalarDensity μ U H=(μ/2)*(sumCoordinate4 f₁+sumCoordinate4 f₂-
        sumCoordinate4 f₃-sumCoordinate4 f₄-sumCoordinate4 f₅+sumCoordinate4 f₆) := by
    unfold flatScalarDensity
    simp_rw [hRaw]
    rw [←sumCoordinate4_unpack]
    simp only [sumCoordinate4,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  have hsum' : sumCoordinate4 (fun a b i j => weight U a b i j*H a b i j)=
      sumCoordinate4 diag-sumCoordinate4 tr := by
    simp only [sumCoordinate4,weight,sub_mul,Finset.sum_sub_distrib,diag,tr]
  rw [hsum,hsum',h₂,h₁,h₃,h₄,h₆]
  ring

theorem flatScalarDensity_eq_classicalFlatScalar (μ : ℝ) (U : MetricComponents)
    (hU : ∀ i j,U i j=U j i) (k : ComponentField) (x : Coord)
    (h : ∀ y i j,k y i j=k y j i) :
    flatScalarDensity μ U (fun a b i j =>
      derivativeIn (axis a) (derivativeIn (axis b) (fun y => k y i j)) x)=
      μ*classicalFlatScalar U k x := by
  rw [flatScalarDensity_eq_weight μ U _ hU]
  · rw [sumCoordinate4_unpack]
    rfl
  · intro a b i j
    have he : (fun y => k y i j)=(fun y => k y j i) := funext (fun y => h y i j)
    rw [he]

end
end SAQG.Sections.Gravity.ReggeInterpolation
