import Quantum.Section14LocalIsometryPremise

/-! The finite-coordinate polarization behind the calibrated
no-local-isometry argument: a smooth metric isometry between
zero-first-jet charts has no quadratic correction; the remaining
symmetric cubic correction cannot turn a nonnegative commutator
square into its negative. No curvature-naturalness premise occurs
in this algebra. The calculus supplying the two jet equations is
kept separate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix
namespace SAQG.Quantum

noncomputable def section14CoordPair (x y : Section14ChartCoord) : ℝ :=
  tripletPair (section14SymmTraceFreeMatrix x) (section14SymmTraceFreeMatrix y)

theorem section14CoordMatrix_add (x y : Section14ChartCoord) :
    section14SymmTraceFreeMatrix (x+y)=section14SymmTraceFreeMatrix x+section14SymmTraceFreeMatrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [section14SymmTraceFreeMatrix,Pi.add_apply,Matrix.add_apply] <;> ring

theorem section14CoordMatrix_sub (x y : Section14ChartCoord) :
    section14SymmTraceFreeMatrix (x-y)=section14SymmTraceFreeMatrix x-section14SymmTraceFreeMatrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [section14SymmTraceFreeMatrix,Pi.sub_apply,Matrix.sub_apply] <;> ring

theorem section14CoordMatrix_smul (a : ℝ) (x : Section14ChartCoord) :
    section14SymmTraceFreeMatrix (a • x)=a • section14SymmTraceFreeMatrix x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [section14SymmTraceFreeMatrix,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem section14CoordPair_add_left (x y z : Section14ChartCoord) :
    section14CoordPair (x+y) z=section14CoordPair x z+section14CoordPair y z := by
  simp only [section14CoordPair,section14CoordMatrix_add,tripletPair,Matrix.add_apply,
    add_mul,Finset.sum_add_distrib]

theorem section14CoordPair_add_right (x y z : Section14ChartCoord) :
    section14CoordPair x (y+z)=section14CoordPair x y+section14CoordPair x z := by
  simp only [section14CoordPair,section14CoordMatrix_add,tripletPair,Matrix.add_apply,
    mul_add,Finset.sum_add_distrib]

theorem section14CoordPair_sub_left (x y z : Section14ChartCoord) :
    section14CoordPair (x-y) z=section14CoordPair x z-section14CoordPair y z := by
  simp only [section14CoordPair,section14CoordMatrix_sub,tripletPair,Matrix.sub_apply,
    sub_mul,Finset.sum_sub_distrib]

theorem section14CoordPair_sub_right (x y z : Section14ChartCoord) :
    section14CoordPair x (y-z)=section14CoordPair x y-section14CoordPair x z := by
  simp only [section14CoordPair,section14CoordMatrix_sub,tripletPair,Matrix.sub_apply,
    mul_sub,Finset.sum_sub_distrib]

theorem section14CoordPair_self (x : Section14ChartCoord) :
    section14CoordPair x x=section14FrobSq (section14SymmTraceFreeMatrix x) := by
  simp only [section14CoordPair,tripletPair,section14FrobSq,pow_two]

theorem section14CoordMatrix_injective : Function.Injective section14SymmTraceFreeMatrix := by
  intro x y h
  obtain ⟨z,_,huniq⟩ := section14SymmTraceFreeMatrix_exactlyFive (section14SymmTraceFreeMatrix x)
    (section14SymmTraceFreeMatrix_properties x).1 (section14SymmTraceFreeMatrix_properties x).2
  exact (huniq x rfl).trans (huniq y h.symm).symm

theorem section14CoordPair_self_zero (x : Section14ChartCoord) (h : section14CoordPair x x=0) : x=0 := by
  rw [section14CoordPair_self] at h
  have hX : section14SymmTraceFreeMatrix x=0 := by
    by_contra hn
    exact (section14FrobSq_pos _ hn).ne' h
  have hZ : section14SymmTraceFreeMatrix 0=0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [section14SymmTraceFreeMatrix]
  exact section14CoordMatrix_injective (hX.trans hZ.symm)

theorem section14ChartFirstJet_forces_secondDerivative_zero
    (P : Section14ChartCoord →L[ℝ] Section14ChartCoord)
    (A : Section14ChartCoord →L[ℝ] Section14ChartCoord →L[ℝ] Section14ChartCoord)
    (hP : Function.Surjective P) (hSym : ∀ x y, A x y=A y x)
    (hFirst : ∀ x y, section14CoordPair (P y) (A x y)=0) :
    ∀ x y, A x y=0 := by
  let S (x y z : Section14ChartCoord) := section14CoordPair (P z) (A x y)
  have hS (x y z : Section14ChartCoord) : S x y z=S y x z := by
    unfold S
    rw [hSym x y]
  have hAlt (x y z : Section14ChartCoord) : S x y z+S x z y=0 := by
    have hh := hFirst x (y+z)
    simp only [map_add,section14CoordPair_add_left,section14CoordPair_add_right] at hh
    unfold S
    linarith only [hh,hFirst x y,hFirst x z]
  have hz (x y z : Section14ChartCoord) : S x y z=0 := by
    have h := calc
      S x y z = S y x z := hS x y z
      _ = -S y z x := by linarith only [hAlt y x z]
      _ = -S z y x := congrArg Neg.neg (hS y z x)
      _ = S z x y := by linarith only [hAlt z y x]
      _ = S x z y := hS z x y
      _ = -S x y z := by linarith only [hAlt x y z]
    linarith only [h]
  intro x y
  obtain ⟨z,hz'⟩ := hP (A x y)
  have hh := hz x y z
  unfold S at hh
  rw [hz'] at hh
  exact section14CoordPair_self_zero (A x y) hh

theorem section14ChartCubic_polarization
    (P : Section14ChartCoord →L[ℝ] Section14ChartCoord)
    (T : Section14ChartCoord →L[ℝ] Section14ChartCoord →L[ℝ] Section14ChartCoord →L[ℝ] Section14ChartCoord)
    (hSym₁ : ∀ x y z, T x y z=T y x z) (hSym₂ : ∀ x y z, T x y z=T x z y)
    (hDiag : ∀ x, section14CoordPair (P x) (T x x x)=0)
    (hNonneg : ∀ x y, 0 ≤ section14CoordPair (P y) (T x x y)) :
    ∀ x y, section14CoordPair (P y) (T x x y)=0 := by
  intro x y
  have hp := hDiag (x+y)
  have hm := hDiag (x-y)
  have hadd {M : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
      [ContinuousAdd M]
      (a b : Section14ChartCoord →L[ℝ] M) (z : Section14ChartCoord) : (a+b) z=a z+b z := rfl
  have hsub {M : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
      [IsTopologicalAddGroup M]
      (a b : Section14ChartCoord →L[ℝ] M) (z : Section14ChartCoord) : (a-b) z=a z-b z := rfl
  simp only [map_add,map_sub,hadd,hsub,
    section14CoordPair_add_left,section14CoordPair_add_right,
    section14CoordPair_sub_left,section14CoordPair_sub_right] at hp hm
  have hxy₁ : T y x y=T x y y := hSym₁ y x y
  have hxy₂ : T y y x=T x y y := (hSym₂ y y x).trans hxy₁
  have hyx₁ : T x y x=T x x y := hSym₂ x y x
  have hyx₂ : T y x x=T x x y := (hSym₁ y x x).trans hyx₁
  simp only [hxy₁,hxy₂,hyx₁,hyx₂] at hp hm
  have hyx : 0 ≤ section14CoordPair (P x) (T x y y) := hxy₂ ▸ hNonneg y x
  linarith only [hp,hm,hDiag x,hDiag y,hNonneg x y,hyx]

noncomputable def section14ChartCommSquare (x y : Section14ChartCoord) : ℝ :=
  section14FrobSq (section14Comm (section14SymmTraceFreeMatrix x) (section14SymmTraceFreeMatrix y))

theorem section14NoCalibratedChartSecondJet (c : ℝ)
    (P : Section14ChartCoord →L[ℝ] Section14ChartCoord)
    (T : Section14ChartCoord →L[ℝ] Section14ChartCoord →L[ℝ] Section14ChartCoord →L[ℝ] Section14ChartCoord)
    (hSym₁ : ∀ x y z, T x y z=T y x z) (hSym₂ : ∀ x y z, T x y z=T x z y)
    (hJet : ∀ x y, section14CoordPair (P y) (T x x y) =
      (1/3)*section14ChartCommSquare x y+(c^2/12)*section14ChartCommSquare (P x) (P y)) : False := by
  have hDiag (x : Section14ChartCoord) : section14CoordPair (P x) (T x x x)=0 := by
    rw [hJet]
    simp [section14ChartCommSquare,section14Comm,section14FrobSq]
  have hNonneg (x y : Section14ChartCoord) : 0 ≤ section14CoordPair (P y) (T x x y) := by
    rw [hJet]
    exact add_nonneg (mul_nonneg (by norm_num) (section14FrobSq_nonneg _))
      (mul_nonneg (by positivity) (section14FrobSq_nonneg _))
  have hz := section14ChartCubic_polarization P T hSym₁ hSym₂ hDiag hNonneg
  obtain ⟨X,Y,hX,hY,hXt,hYt,hXY⟩ := section14_noncommutingWitness
  obtain ⟨x,hx,_⟩ := section14SymmTraceFreeMatrix_exactlyFive X hX hXt
  obtain ⟨y,hy,_⟩ := section14SymmTraceFreeMatrix_exactlyFive Y hY hYt
  have hp : 0 < section14ChartCommSquare x y := by
    unfold section14ChartCommSquare
    rw [hx,hy]
    exact section14FrobSq_pos _ hXY
  have hContr := hz x y
  rw [hJet] at hContr
  have hh : 0 < (1/3:ℝ)*section14ChartCommSquare x y := mul_pos (by norm_num) hp
  have hnn : 0 ≤ (c^2/12)*section14ChartCommSquare (P x) (P y) :=
    mul_nonneg (by positivity) (section14FrobSq_nonneg _)
  linarith only [hContr,hh,hnn]

#print axioms section14CoordMatrix_injective
#print axioms section14ChartFirstJet_forces_secondDerivative_zero
#print axioms section14ChartCubic_polarization
#print axioms section14NoCalibratedChartSecondJet
end SAQG.Quantum
