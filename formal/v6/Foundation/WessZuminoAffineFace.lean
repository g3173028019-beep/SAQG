import Foundation.WessZuminoBox

/-! Pulling the actual WZ corner back through a canonical affine
cube face. The orientation change on the middle coordinate is
derived from the cyclic trace, not from an arbitrary sign table. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def pullbackSmoothSU3 (U : SmoothSU3 F)
    (f : E → F) (hf : ContDiff ℝ 2 f) : SmoothSU3 E where
  field x := U.field (f x)
  smooth := U.smooth.comp hf
  unitary_det x := U.unitary_det (f x)

theorem pullbackSmoothSU3_current (U : SmoothSU3 F)
    (f : E → F) (hf : ContDiff ℝ 2 f) (x a : E) :
    current (pullbackSmoothSU3 U f hf) x a = current U (f x) (fderiv ℝ f x a) := by
  have hF := (hf.differentiable (by decide) x).hasFDerivAt
  have hU := (U.smooth.differentiable (by decide) (f x)).hasFDerivAt
  have h := hU.comp x hF
  change star (U.field (f x)) * (fderiv ℝ (U.field ∘ f) x a) = _
  rw [h.fderiv]
  rfl

noncomputable def wzInsertZeroCLM {n : ℕ} (i : Fin (n+1)) :
    (Fin n → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  (show (Fin n → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) from {
    toFun := fun x => Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i 0 x
    map_add' := fun x y => funext (fun j => by
      by_cases hj : j = i
      · subst j; simp
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
        simp)
    map_smul' := fun r x => funext (fun j => by
      by_cases hj : j = i
      · subst j; simp
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
        simp) }).toContinuousLinearMap

theorem wzInsertNth_affine {n : ℕ} (i : Fin (n+1)) (b : ℝ) (x : Fin n → ℝ) :
    Fin.insertNth i b x = wzInsertZeroCLM i x + Pi.single i b := by
  funext j
  change Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i b x j =
    Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i 0 x j + (Pi.single i b : Fin (n+1) → ℝ) j
  by_cases hj : j = i
  · subst j; simp
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    simp

theorem wzInsertZeroCLM_single {n : ℕ} (i : Fin (n+1)) (j : Fin n) (r : ℝ) :
    wzInsertZeroCLM i (Pi.single j r) = Pi.single (i.succAbove j) r := by
  funext k
  change Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i 0 (Pi.single j r : Fin n → ℝ) k =
    (Pi.single (i.succAbove j) r : Fin (n+1) → ℝ) k
  by_cases hk : k = i
  · subst k
    simp
  · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
    by_cases h : l=j
    · subst l; simp
    · have h' : i.succAbove l ≠ i.succAbove j :=
        fun he => h ((Fin.succAbove_right_injective (p := i)) he)
      simp [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h']

abbrev WZFaceChart := ℝ × (Fin 2 → ℝ)

def wzFaceParam (i : Fin 3) (b : ℝ) (p : WZFaceChart) : VariationChart :=
  (p.1,Fin.insertNth i b p.2)

noncomputable def wzFaceLinear (i : Fin 3) : WZFaceChart →L[ℝ] VariationChart :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).prod
    ((wzInsertZeroCLM i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)))

theorem wzFaceParam_affine (i : Fin 3) (b : ℝ) (p : WZFaceChart) :
    wzFaceParam i b p = wzFaceLinear i p + (0,Pi.single i b) := by
  apply Prod.ext
  · simp [wzFaceParam,wzFaceLinear]
  · exact wzInsertNth_affine i b p.2

theorem wzFaceParam_contDiff (i : Fin 3) (b : ℝ) : ContDiff ℝ 2 (wzFaceParam i b) := by
  have he : wzFaceParam i b = (fun p => wzFaceLinear i p + (0,Pi.single i b)) :=
    funext (wzFaceParam_affine i b)
  rw [he]
  exact (wzFaceLinear i).contDiff.add contDiff_const

theorem wzFaceParam_fderiv (i : Fin 3) (b : ℝ) (p : WZFaceChart) :
    fderiv ℝ (wzFaceParam i b) p = wzFaceLinear i := by
  have he : wzFaceParam i b = (fun y => wzFaceLinear i y + (0,Pi.single i b)) :=
    funext (wzFaceParam_affine i b)
  rw [he]
  exact ((wzFaceLinear i).hasFDerivAt.add_const (0,Pi.single i b)).fderiv

def wzFaceBasisT : WZFaceChart := (1,0)
def wzFaceBasisX (j : Fin 2) : WZFaceChart := (0,Pi.single j 1)

theorem wzFaceLinear_T (i : Fin 3) : wzFaceLinear i wzFaceBasisT = variationBasis := by
  change (1,wzInsertZeroCLM i 0) = (1,0)
  rw [map_zero]

theorem wzFaceLinear_X (i : Fin 3) (j : Fin 2) :
    wzFaceLinear i (wzFaceBasisX j) = liftBasis (i.succAbove j) := by
  change (0,wzInsertZeroCLM i (Pi.single j 1)) = (0,Pi.single (i.succAbove j) 1)
  rw [wzInsertZeroCLM_single]

noncomputable def wzFacePullback (U : SmoothSU3 VariationChart) (i : Fin 3) (b : ℝ) :
    SmoothSU3 WZFaceChart :=
  pullbackSmoothSU3 U (wzFaceParam i b) (wzFaceParam_contDiff i b)

noncomputable def wzFaceCartanNatural (U : SmoothSU3 WZFaceChart) (r : ℝ) (z : Fin 2 → ℝ) : ℂ :=
  cartanDensity U wzFaceBasisT (wzFaceBasisX 0) (wzFaceBasisX 1) (r,z)

theorem wzFaceCartanNatural_pullback (U : SmoothSU3 VariationChart) (i : Fin 3) (b r : ℝ)
    (z : Fin 2 → ℝ) :
    wzFaceCartanNatural (wzFacePullback U i b) r z =
      cartanDensity U variationBasis (liftBasis (i.succAbove 0)) (liftBasis (i.succAbove 1))
        (r,Fin.insertNth i b z) := by
  simp only [wzFaceCartanNatural,wzFacePullback,cartanDensity,pullbackSmoothSU3_current,
    wzFaceParam_fderiv,wzFaceLinear_T,wzFaceLinear_X,wzFaceParam]

def wzFaceOrientation (i : Fin 3) : ℂ := if i = 1 then -1 else 1

theorem wzFaceCurrent_is_oriented_pullback (U : SmoothSU3 VariationChart) (i : Fin 3) (b r : ℝ)
    (z : Fin 2 → ℝ) :
    faceCurrent U r i (Fin.insertNth i b z) =
      wzFaceOrientation i * wzFaceCartanNatural (wzFacePullback U i b) r z := by
  rw [wzFaceCartanNatural_pullback]
  fin_cases i
  · change _ = (1:ℂ)*_
    rw [one_mul]
    rfl
  · change _ = (-1:ℂ)*_
    rw [neg_one_mul]
    exact cartan_swap_right _ _ _
  · change _ = (1:ℂ)*_
    rw [one_mul]
    rfl

end SAQG.Foundation.WessZumino
