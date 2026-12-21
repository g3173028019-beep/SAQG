import Gravity.AffineCellBoundary
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A reference simplex keeps the same proper parameter Lebesgue measure
under any barycentric vertex permutation, including exchanging the omitted
vertex with a visible coordinate. The determinant is derived from affine
bijectivity of the actual solid simplex and its positive finite volume,
not left as a chart Jacobian assumption. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation.SimplexStokes
open Set MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section

def baryWeight {n : ℕ} (x : Ref n) : Option (Fin n) → ℝ
  | none => height x
  | some i => x i

theorem baryWeight_total {n : ℕ} (x : Ref n) : ∑ i : Option (Fin n), baryWeight x i=1 := by
  rw [Fintype.sum_option]
  change height x+(∑ i : Fin n,x i)=1
  unfold height
  ring

theorem mem_solid_iff_bary {n : ℕ} (x : Ref n) :
    x∈solid n ↔ ∀ i, 0≤baryWeight x i := by
  constructor
  · intro hx i
    cases i with
    | none => exact height_nonneg hx
    | some j => exact hx.1 j
  · intro hx
    exact ⟨fun j => hx (some j),sub_nonneg.mp (hx none)⟩

def linearWeight {n : ℕ} : Option (Fin n) → (Ref n →L[ℝ] ℝ)
  | none => -(∑ i : Fin n, ContinuousLinearMap.proj i)
  | some i => ContinuousLinearMap.proj i

def constantWeight {n : ℕ} : Option (Fin n) → ℝ
  | none => 1
  | some _ => 0

theorem baryWeight_affine {n : ℕ} (x : Ref n) (i : Option (Fin n)) :
    baryWeight x i=constantWeight i+linearWeight i x := by
  cases i with
  | none =>
    change height x=1+ (-(∑ i : Fin n, (ContinuousLinearMap.proj i : Ref n →L[ℝ] ℝ))) x
    simp [height,sub_eq_add_neg]
  | some j => simp [baryWeight,constantWeight,linearWeight]

def rebaseLinear {n : ℕ} (σ : Equiv.Perm (Option (Fin n))) : Ref n →L[ℝ] Ref n :=
  ContinuousLinearMap.pi (fun j => linearWeight (σ (some j)))

def rebase {n : ℕ} (σ : Equiv.Perm (Option (Fin n))) (x : Ref n) : Ref n :=
  (fun i => constantWeight (σ (some i)))+rebaseLinear σ x

theorem rebase_component {n : ℕ} (σ : Equiv.Perm (Option (Fin n))) (x : Ref n) (i : Fin n) :
    rebase σ x i=baryWeight x (σ (some i)) := (baryWeight_affine x _).symm

theorem rebase_baryWeight {n : ℕ} (σ : Equiv.Perm (Option (Fin n))) (x : Ref n)
    (i : Option (Fin n)) : baryWeight (rebase σ x) i=baryWeight x (σ i) := by
  cases i with
  | some i => exact rebase_component σ x i
  | none =>
    have h : (∑ j : Option (Fin n), baryWeight x (σ j))=1 := by
      rw [Equiv.sum_comp σ (baryWeight x),baryWeight_total]
    rw [Fintype.sum_option] at h
    have hSum : (∑ j : Fin n, rebase σ x j)=∑ j : Fin n, baryWeight x (σ (some j)) :=
      Finset.sum_congr rfl (fun j _ => rebase_component σ x j)
    change 1-(∑ j : Fin n, rebase σ x j)=_
    rw [hSum]
    linarith

theorem rebase_inverse {n : ℕ} (σ : Equiv.Perm (Option (Fin n))) (x : Ref n) :
    rebase σ.symm (rebase σ x)=x := by
  funext j
  rw [rebase_component,rebase_baryWeight,Equiv.apply_symm_apply]
  rfl

theorem rebase_injective {n : ℕ} (σ : Equiv.Perm (Option (Fin n))) : Function.Injective (rebase σ) :=
  Function.LeftInverse.injective (rebase_inverse σ)

theorem rebase_mem_solid {n : ℕ} (σ : Equiv.Perm (Option (Fin n))) (x : Ref n)
    (hx : x∈solid n) : rebase σ x∈solid n := by
  rw [mem_solid_iff_bary] at hx ⊢
  intro i
  rw [rebase_baryWeight]
  exact hx _

theorem rebase_solid {n : ℕ} (σ : Equiv.Perm (Option (Fin n))) :
    rebase σ '' solid n=solid n := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact rebase_mem_solid σ y hy
  · intro hx
    exact ⟨rebase σ.symm x,rebase_mem_solid σ.symm x hx,by simpa using rebase_inverse σ.symm x⟩

theorem rebase_hasFDerivAt {n : ℕ} (σ : Equiv.Perm (Option (Fin n))) (x : Ref n) :
    HasFDerivAt (rebase σ) (rebaseLinear σ) x :=
  (rebaseLinear σ).hasFDerivAt.const_add _

theorem solid_positive_real_volume (n : ℕ) :
    0<(volume : Measure (Ref n)).real (solid n) := by
  let U : Set (Ref n) := {x | (∀ i,0<x i) ∧ (∑ i, x i)<1}
  have hU₁ : IsOpen {x : Ref n | ∀ i,0<x i} := by
    rw [show {x : Ref n | ∀ i,0<x i}=⋂ i : Fin n, {x : Ref n | 0<x i} by ext; simp]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  have hU₂ : IsOpen {x : Ref n | (∑ i, x i)<1} := isOpen_lt (by fun_prop) continuous_const
  have hU : IsOpen U := hU₁.inter hU₂
  have hs : U⊆solid n := fun _ h => ⟨fun i => (h.1 i).le,h.2.le⟩
  let d : ℝ := (n:ℝ)+1
  have hd : 0<d := by unfold d; positivity
  let c : Ref n := fun _ => 1/d
  have hc : c∈U := by
    refine ⟨fun _ => one_div_pos.mpr hd,?_⟩
    change (∑ _ : Fin n, (1:ℝ)/d)<1
    simpa [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv] using
      (div_lt_iff₀ hd).2 (by unfold d; linarith : (n:ℝ)<1*d)
  have hi : (interior (solid n)).Nonempty := ⟨c,interior_maximal hs hU hc⟩
  unfold Measure.real
  exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hi).ne'
    (solid_compact n).measure_ne_top

theorem rebase_jacobian_one {n : ℕ} (σ : Equiv.Perm (Option (Fin n))) :
    |(rebaseLinear σ).det|=1 := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (μ:=(volume : Measure (Ref n)))
    (solid_closed n).measurableSet (fun x _ => (rebase_hasFDerivAt σ x).hasFDerivWithinAt)
    (rebase_injective σ).injOn (fun _ => (1:ℝ))
  rw [rebase_solid] at h
  simp only [smul_eq_mul,mul_one,setIntegral_const] at h
  have he : (volume : Measure (Ref n)).real (solid n)*1 =
      (volume : Measure (Ref n)).real (solid n)*|(rebaseLinear σ).det| := by simpa using h
  exact (mul_left_cancel₀ (solid_positive_real_volume n).ne' he).symm

theorem rebase_integral_invariant {n : ℕ} (σ : Equiv.Perm (Option (Fin n))) (f : Ref n → ℝ) :
    (∫ x in solid n, f (rebase σ x))=∫ x in solid n, f x := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (μ:=(volume : Measure (Ref n)))
    (solid_closed n).measurableSet (fun x _ => (rebase_hasFDerivAt σ x).hasFDerivWithinAt)
    (rebase_injective σ).injOn f
  simpa only [rebase_solid,rebase_jacobian_one,one_smul] using h.symm

end
end SAQG.Sections.Gravity.ReggeInterpolation.SimplexStokes
