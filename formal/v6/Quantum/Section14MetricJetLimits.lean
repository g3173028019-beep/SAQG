import Quantum.Section14ChartMetricJets
import Quantum.Section14FiveCoordJetAlgebra

/-! The genuine quadratic metric coefficients along scaled paths, including
paths displaced by a smooth chart map. The analytic estimate is fourth order
uniformly in the compact and real eigenframes rather than along fixed rays. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm Topology
open Filter Set Matrix
namespace SAQG.Quantum

theorem section14CoordMatrix_continuous : Continuous section14SymmTraceFreeMatrix :=
  (LinearMap.toContinuousLinearMap
    ({toFun := section14SymmTraceFreeMatrix
      map_add' := section14CoordMatrix_add
      map_smul' := section14CoordMatrix_smul} :
       Section14ChartCoord →ₗ[ℝ] Section14RealMatrix)).continuous

theorem section14FrobSq_continuous : Continuous section14FrobSq := by
  unfold section14FrobSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).pow 2

theorem section14CoordPair_continuous :
    Continuous (fun z : Section14ChartCoord × Section14ChartCoord => section14CoordPair z.1 z.2) := by
  unfold section14CoordPair tripletPair
  apply continuous_finsetSum _; intro i _
  apply continuous_finsetSum _; intro j _
  exact ((section14CoordMatrix_continuous.comp continuous_fst).matrix_elem i j).mul
    ((section14CoordMatrix_continuous.comp continuous_snd).matrix_elem i j)

theorem section14ChartCommSquare_continuous :
    Continuous (fun z : Section14ChartCoord × Section14ChartCoord => section14ChartCommSquare z.1 z.2) := by
  unfold section14ChartCommSquare section14Comm
  let A := section14CoordMatrix_continuous.comp
    (continuous_fst : Continuous (Prod.fst : Section14ChartCoord × Section14ChartCoord → Section14ChartCoord))
  let B := section14CoordMatrix_continuous.comp
    (continuous_snd : Continuous (Prod.snd : Section14ChartCoord × Section14ChartCoord → Section14ChartCoord))
  exact section14FrobSq_continuous.comp ((A.mul B).sub (B.mul A))

theorem section14FrobSq_smul (a : ℝ) (X : Section14RealMatrix) :
    section14FrobSq (a • X)=a^2*section14FrobSq X := by
  unfold section14FrobSq
  simp only [Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem section14ChartCommSquare_smul_left (a : ℝ) (x y : Section14ChartCoord) :
    section14ChartCommSquare (a • x) y=a^2*section14ChartCommSquare x y := by
  simp only [section14ChartCommSquare,section14CoordMatrix_smul,section14Comm,
    Matrix.smul_mul,Matrix.mul_smul,←smul_sub,section14FrobSq_smul]

theorem section14CoordPair_smul_left (a : ℝ) (x y : Section14ChartCoord) :
    section14CoordPair (a • x) y=a*section14CoordPair x y := by
  unfold section14CoordPair tripletPair
  simp only [section14CoordMatrix_smul, Matrix.smul_apply, smul_eq_mul, mul_assoc,Finset.mul_sum]

theorem section14CoordPair_smul_right (a : ℝ) (x y : Section14ChartCoord) :
    section14CoordPair x (a • y)=a*section14CoordPair x y := by
  unfold section14CoordPair tripletPair
  simp only [section14CoordMatrix_smul, Matrix.smul_apply, smul_eq_mul,
    mul_left_comm,Finset.mul_sum]

theorem section14CoordPair_swap (x y : Section14ChartCoord) :
    section14CoordPair x y=section14CoordPair y x := by
  unfold section14CoordPair tripletPair
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

local notation "puncturedZero" => 𝓝[≠] (0:ℝ)

theorem section14ScaledMetricJet
    (J : Section14ChartCoord → Section14ChartCoord → ℝ) (K κ : ℝ)
    (hUniform : ∀ p h, K*section14FrobSq (section14SymmTraceFreeMatrix p)≤1 →
      |J p h-(section14CoordPair h h+κ*section14ChartCommSquare p h)| ≤
      (K*section14FrobSq (section14SymmTraceFreeMatrix p))^2*section14CoordPair h h)
    (A V : ℝ → Section14ChartCoord) (a v : Section14ChartCoord)
    (hA : Tendsto A puncturedZero (𝓝 a)) (hV : Tendsto V puncturedZero (𝓝 v)) :
    Tendsto (fun u => (J (u • A u) (V u)-section14CoordPair (V u) (V u))/u^2)
      puncturedZero (𝓝 (κ*section14ChartCommSquare a v)) := by
  let F (x : Section14ChartCoord) := section14FrobSq (section14SymmTraceFreeMatrix x)
  have hF : Continuous F := section14FrobSq_continuous.comp section14CoordMatrix_continuous
  have hAF := (hF.tendsto a).comp hA
  have hVF := (hF.tendsto v).comp hV
  have ht : Tendsto (fun u : ℝ => u) puncturedZero (𝓝 0) := nhdsWithin_le_nhds
  have hS : Tendsto (fun u : ℝ => K*u^2*F (A u)) puncturedZero (𝓝 0) := by
    simpa using (((ht.pow 2).const_mul K).mul hAF)
  have hSm := hS.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  have hN : ∀ᶠ u : ℝ in puncturedZero, u≠0 := by
    filter_upwards [(self_mem_nhdsWithin : ({(0:ℝ)}ᶜ : Set ℝ) ∈ puncturedZero)] with u hu
    exact fun he => hu (by simp [he])
  let CJ (u : ℝ) := κ*section14ChartCommSquare (A u) (V u)
  have hCJ : Tendsto CJ puncturedZero (𝓝 (κ*section14ChartCommSquare a v)) := by
    exact ((section14ChartCommSquare_continuous.tendsto (a,v)).comp (hA.prodMk_nhds hV)).const_mul κ
  let D (u : ℝ) := (J (u • A u) (V u)-section14CoordPair (V u) (V u))/u^2
  let E (u : ℝ) := K^2*u^2*(F (A u))^2*F (V u)
  have hE : Tendsto E puncturedZero (𝓝 0) := by
    simpa [E] using ((((ht.pow 2).const_mul (K^2)).mul (hAF.pow 2)).mul hVF)
  have hBound : ∀ᶠ u in puncturedZero, ‖D u-CJ u‖≤E u := by
    filter_upwards [hSm,hN] with u hu hne
    have hSpin : K*section14FrobSq (section14SymmTraceFreeMatrix (u • A u))≤1 := by
      rw [section14CoordMatrix_smul,section14FrobSq_smul,←mul_assoc]
      exact hu.le
    have hU := hUniform (u • A u) (V u) hSpin
    rw [section14ChartCommSquare_smul_left,section14CoordMatrix_smul,section14FrobSq_smul,
      section14CoordPair_self] at hU
    have hsq : 0<u^2 := sq_pos_of_ne_zero hne
    have hdiff : D u-CJ u=
        (J (u • A u) (V u)-(F (V u)+κ*(u^2*section14ChartCommSquare (A u) (V u))))/u^2 := by
      simp only [D,CJ,section14CoordPair_self,F]
      apply (eq_div_iff hsq.ne').2
      field_simp
      <;> ring
    rw [Real.norm_eq_abs,hdiff,abs_div,abs_of_pos hsq]
    apply (div_le_iff₀ hsq).2
    convert hU using 1 <;> simp only [E,F] <;> ring
  have hd0 : Tendsto (fun u => D u-CJ u) puncturedZero (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hBound hE)
  have hSum := hd0.add hCJ
  convert hSum using 1
  · funext u
    dsimp [D]
    ring
  · rw [zero_add]

theorem section14ScaledSpatialMetric
    (A V : ℝ → Section14ChartCoord) (a v : Section14ChartCoord)
    (hA : Tendsto A puncturedZero (𝓝 a)) (hV : Tendsto V puncturedZero (𝓝 v)) :
    Tendsto (fun u => (section14SpatialChartMetric (u • A u) (V u) (V u)-
      section14CoordPair (V u) (V u))/u^2)
      puncturedZero (𝓝 ((1/3)*section14ChartCommSquare a v)) := by
  apply section14ScaledMetricJet (fun p h => section14SpatialChartMetric p h h) 4 (1/3) ?_ A V a v hA hV
  intro p h hSmall
  rw [section14SpatialChartMetric_eq_actual_reading, section14CoordPair_self]
  exact section14MetricReading_uniform_twoJet _ _ (section14SymmTraceFreeMatrix_properties p).1
    (section14SymmTraceFreeMatrix_properties h).1 hSmall

theorem section14ScaledCompactMetric (c : ℝ) (hc : c ≠ 0)
    (A V : ℝ → Section14ChartCoord) (a v : Section14ChartCoord)
    (hA : Tendsto A puncturedZero (𝓝 a)) (hV : Tendsto V puncturedZero (𝓝 v)) :
    Tendsto (fun u => (section14CompactChartMetric c (u • A u) (V u) (V u)-
      section14CoordPair (V u) (V u))/u^2)
      puncturedZero (𝓝 ((-c^2/12)*section14ChartCommSquare a v)) := by
  apply section14ScaledMetricJet (fun p h => section14CompactChartMetric c p h h) (c^2) (-c^2/12) ?_ A V a v hA hV
  intro p h hSmall
  rw [section14CompactChartMetric_eq_actual_reading, section14CoordPair_self]
  exact section14CompactReading_uniform_twoJet c hc _ _ (section14SymmTraceFreeMatrix_properties p).1 hSmall

#print axioms section14ScaledMetricJet
#print axioms section14ScaledSpatialMetric
#print axioms section14ScaledCompactMetric
end SAQG.Quantum
