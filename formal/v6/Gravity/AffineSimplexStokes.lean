import Gravity.ReggeDistribution
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Pi

/-! Exact simplex divergence in one affine coordinate. A coordinate slices
the *actual* Lebesgue simplex into intervals. Fubini and FTC give its lower
facet and upper cap fluxes; affine change of variables gives the physical
simplex Lebesgue measure and its signed Jacobian factor. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation.SimplexStokes
open Set Filter MeasureTheory AffineStar
open scoped BigOperators Interval ContDiff
noncomputable section

abbrev Ref (n : ℕ) := Fin n → ℝ

def solid (n : ℕ) : Set (Ref n) :=
  {x | (∀ i, 0≤x i) ∧ (∑ i, x i)≤1}

def height {n : ℕ} (y : Ref n) : ℝ :=
  1-∑ i, y i

def refAxis {n : ℕ} (i : Fin n) : Ref n := fun j => if i=j then 1 else 0

theorem solid_closed (n : ℕ) : IsClosed (solid n) := by
  have h1 : IsClosed {x : Ref n | ∀ i, 0≤x i} := by
    rw [show {x : Ref n | ∀ i,0≤x i} = ⋂ i : Fin n, {x : Ref n | 0≤x i} by ext x; simp]
    exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
  have h2 : IsClosed {x : Ref n | (∑ i : Fin n, x i)≤1} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

theorem solid_compact (n : ℕ) : IsCompact (solid n) := by
  apply (isCompact_Icc (a:=(0:Ref n)) (b:=1)).of_isClosed_subset (solid_closed n)
  intro x hx
  exact ⟨hx.1,fun i =>
    (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2⟩

theorem height_nonneg {n : ℕ} {y : Ref n} (hy : y∈solid n) : 0≤height y :=
  sub_nonneg.mpr hy.2

theorem insertNth_solid {n : ℕ} (k : Fin (n+1)) (t : ℝ) (y : Ref n) :
    k.insertNth t y∈solid (n+1) ↔ y∈solid n ∧ t∈Icc (0:ℝ) (height y) := by
  have hs : (∑ i : Fin (n+1), k.insertNth t y i)=t+∑ i : Fin n, y i := by
    rw [Fin.sum_univ_succAbove _ k]
    simp
  constructor
  · intro hx
    have ht : 0≤t := by simpa using hx.1 k
    have hy (i : Fin n) : 0≤y i := by simpa using hx.1 (k.succAbove i)
    have hu := hx.2
    rw [hs] at hu
    refine ⟨⟨hy,by linarith⟩,ht,?_⟩
    unfold height
    linarith
  · rintro ⟨hy,ht⟩
    constructor
    · intro i
      exact Fin.succAboveCases k (by simpa using ht.1) (fun j => by simpa using hy.1 j) i
    · rw [hs]
      have hp := ht.2
      unfold height at hp
      linarith

theorem insertNth_line {n : ℕ} (k : Fin (n+1)) (y : Ref n) (t : ℝ) :
    k.insertNth t y=k.insertNth 0 y + t • refAxis k := by
  funext i
  rcases k.eq_self_or_eq_succAbove i with hs | ⟨j,hj⟩
  · subst i
    simp [refAxis,Pi.add_apply,Pi.smul_apply]
  · subst i
    simp [refAxis,Pi.add_apply,Pi.smul_apply]

theorem insertNth_hasDerivAt {n : ℕ} (k : Fin (n+1)) (y : Ref n) (t : ℝ) :
    HasDerivAt (fun u : ℝ => k.insertNth u y) (refAxis k) t := by
  let a : Ref (n+1) := @Fin.insertNth n (fun _ => ℝ) k 0 y
  have h : HasDerivAt (fun u : ℝ => a+u • refAxis k) (refAxis k) t := by
    convert (hasDerivAt_const t a).add ((hasDerivAt_id t).smul_const (refAxis k)) using 1
    · funext u
      rfl
    · simp
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (insertNth_line k y))

def axisD {n : ℕ} (k : Fin n) (f : Ref n → ℝ) (x : Ref n) : ℝ :=
  fderiv ℝ f x (refAxis k)

theorem reference_simplex_flux {n : ℕ} (k : Fin (n+1)) (f : Ref (n+1) → ℝ)
    (hf : ContDiff ℝ 1 f) :
    (∫ x in solid (n+1), axisD k f x) =
      ∫ y in solid n, (f (k.insertNth (height y) y)-f (k.insertNth 0 y)) := by
  let J := (solid (n+1)).indicator (axisD k f)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) k
  have hE : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove _ k
  have hJ : Integrable J := ((ContinuousOn.integrableOn_compact (solid_compact (n+1)))
    (((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const :
      Continuous (axisD k f)).continuousOn)).integrable_indicator (solid_closed (n+1)).measurableSet
  have hj : Integrable (fun p => J (e.symm p)) (volume.prod volume) :=
    ((hE.symm e).integrable_comp_emb e.symm.measurableEmbedding).2 hJ
  have hA : (∫ x in solid (n+1), axisD k f x) = ∫ x, J x :=
    (integral_indicator (solid_closed (n+1)).measurableSet).symm
  rw [hA, ←(hE.symm e).integral_comp' J, integral_prod_symm _ hj,
    ←integral_indicator (solid_closed n).measurableSet]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y∈solid n
  · rw [indicator_of_mem hy]
    have hin : (fun t => J (e.symm (t,y))) =
        (Icc (0:ℝ) (height y)).indicator (fun t => axisD k f (k.insertNth t y)) := by
      funext t
      change (solid (n+1)).indicator (axisD k f) (k.insertNth t y) = _
      by_cases ht : t∈Icc (0:ℝ) (height y)
      · rw [indicator_of_mem ((insertNth_solid k t y).2 ⟨hy,ht⟩),indicator_of_mem ht]
      · rw [indicator_of_notMem (fun hs => ht ((insertNth_solid k t y).1 hs).2),indicator_of_notMem ht]
    have hd (t : ℝ) : HasDerivAt (fun s => f (k.insertNth s y)) (axisD k f (k.insertNth t y)) t :=
      ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (insertNth_hasDerivAt k y t))
    let a : Ref (n+1) := @Fin.insertNth n (fun _ => ℝ) k 0 y
    have hPath : Continuous (fun t : ℝ => @Fin.insertNth n (fun _ => ℝ) k t y) := by
      have heq : (fun t : ℝ => @Fin.insertNth n (fun _ => ℝ) k t y) =
          (fun t : ℝ => a+t • refAxis k) := funext (insertNth_line k y)
      rw [heq]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hp : Continuous (fun t : ℝ => axisD k f (k.insertNth t y)) :=
      ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp hPath
    rw [hin,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le (height_nonneg hy)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hp.intervalIntegrable _ _)
  · rw [indicator_of_notMem hy]
    have hin : (fun t => J (e.symm (t,y))) = fun _ => 0 := by
      funext t
      change (solid (n+1)).indicator (axisD k f) (k.insertNth t y) = 0
      exact indicator_of_notMem (fun hs => hy ((insertNth_solid k t y).1 hs).1) _
    rw [hin,integral_zero]

end
end SAQG.Sections.Gravity.ReggeInterpolation.SimplexStokes

namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Interval ContDiff
noncomputable section

def AffineCell.physicalLinear (S : AffineCell) : Coord →L[ℝ] Coord :=
  S.h • S.frame.toContinuousLinearMap

def AffineCell.chartMap (S : AffineCell) (x : Coord) : Coord :=
  S.base+S.physicalLinear x

def AffineCell.physicalSimplex (S : AffineCell) : Set Coord :=
  S.chartMap '' solid 4

def AffineCell.jacobian (S : AffineCell) : ℝ :=
  |S.physicalLinear.det|

theorem AffineCell.chartMap_hasFDerivAt (S : AffineCell) (x : Coord) :
    HasFDerivAt S.chartMap S.physicalLinear x :=
  S.physicalLinear.hasFDerivAt.const_add S.base

theorem AffineCell.chartMap_injective (S : AffineCell) (h : 0<S.h) :
    Function.Injective S.chartMap := by
  intro x y hx
  have he : S.physicalLinear x=S.physicalLinear y := add_left_cancel hx
  change S.h • S.frame x=S.h • S.frame y at he
  exact S.frame.injective ((smul_right_injective Coord h.ne') he)

theorem AffineCell.chartMap_C1 (S : AffineCell) : ContDiff ℝ 1 S.chartMap :=
  contDiff_const.add S.physicalLinear.contDiff

/-- Directional divergence on the actual affine 4-simplex with Lebesgue
measure. The oriented flux measures on the two faces are the explicit
pushforward parameter measures multiplied by the appropriate (bulk)
Jacobian; the direction is the kth affine column, not a unit covector. -/
theorem AffineCell.physical_simplex_flux (S : AffineCell) (h : 0<S.h)
    (k : Fin 4) (f : Coord → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ x in S.physicalSimplex, derivativeIn (S.physicalLinear (refAxis k)) f x) =
      S.jacobian*(∫ y in solid 3,
        (f (S.chartMap (k.insertNth (height y) y))-f (S.chartMap (k.insertNth 0 y)))) := by
  have hc : ContDiff ℝ 1 (f ∘ S.chartMap) := hf.comp S.chartMap_C1
  have he (x : Coord) :
      derivativeIn (S.physicalLinear (refAxis k)) f (S.chartMap x)=
        axisD k (f ∘ S.chartMap) x := by
    have hD := ((hf.differentiable (by norm_num) (S.chartMap x)).hasFDerivAt.comp
      x (S.chartMap_hasFDerivAt x)).fderiv
    unfold derivativeIn axisD
    rw [hD]
    rfl
  unfold AffineCell.physicalSimplex
  rw [integral_image_eq_integral_abs_det_fderiv_smul (μ:=volume)
    (solid_closed 4).measurableSet (fun x _ => (S.chartMap_hasFDerivAt x).hasFDerivWithinAt)
    (S.chartMap_injective h).injOn]
  simp only [he,smul_eq_mul]
  change (∫ x in solid 4, S.jacobian*axisD k (f ∘ S.chartMap) x) = _
  rw [integral_const_mul,reference_simplex_flux k (f ∘ S.chartMap) hc]
  rfl

end
end SAQG.Sections.Gravity.ReggeInterpolation
