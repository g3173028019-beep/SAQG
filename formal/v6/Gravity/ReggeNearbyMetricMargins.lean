import Gravity.ReggeStrictLengthCircuit
import Gravity.ReggeConstantNormalFrame
import Gravity.ReggeHingeQuadrature

/-! The constant comparison metric really has an open admissible
neighborhood at the original η for the actual fixed physical star.
This provides the branch and common Schur margins from nearby metric
values without assuming a derivative cancellation at them. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 1000000

def edgeMetricBilinForm (G : EdgeMetric Coord) : LinearMap.BilinForm ℝ Coord :=
  (ContinuousLinearMap.coeLM ℝ :
    (Coord→L[ℝ] ℝ)→ₗ[ℝ](Coord→ₗ[ℝ] ℝ)).comp G.toLinearMap

theorem edgeMetricBilinForm_apply (G : EdgeMetric Coord) (x y : Coord) :
    edgeMetricBilinForm G x y=G x y := rfl

theorem edgeMetric_eval_continuous (u v : Coord) :
    Continuous (fun G : EdgeMetric Coord => G u v) :=
  ((ContinuousLinearMap.apply ℝ ℝ v).comp
    (ContinuousLinearMap.apply ℝ (Coord→L[ℝ] ℝ) u)).continuous

theorem edgeMetricBilinForm_flat : edgeMetricBilinForm flatPairContinuous=flatPair := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rfl

theorem PhysicalNormalPlane.constantSchur_flat_eta (P : PhysicalNormalPlane) (u v : NVec ℝ) :
    P.constantSchur flatPair u v=eta u v := by
  simp only [PhysicalNormalPlane.constantSchur,P.physical_pair,P.pair_triangle_zero,
    scalarSchur,mul_zero,sub_zero,add_zero,zero_div]

theorem PhysicalNormalPlane.constantSchur_metric_continuousAt (P : PhysicalNormalPlane)
    (G : EdgeMetric Coord) (u v : NVec ℝ)
    (h : let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1)
      G x x*G y y-(G x y)^2≠0) :
    ContinuousAt (fun G' : EdgeMetric Coord => P.constantSchur (edgeMetricBilinForm G') u v) G := by
  let x := P.triangle.tangent (refAxis 0)
  let y := P.triangle.tangent (refAxis 1)
  let r := P.physical u
  let s := P.physical v
  have hE (v w : Coord) : ContinuousAt (fun F : EdgeMetric Coord => F v w) G :=
    (edgeMetric_eval_continuous v w).continuousAt
  have hD := ((hE x x).mul (hE y y)).sub ((hE x y).pow 2)
  have hCross := ((hE x r).mul (hE y s)).add ((hE y r).mul (hE x s))
  have hN := (((hE y y).mul (hE x r)).mul (hE x s)).sub ((hE x y).mul hCross)
  have hN' := hN.add (((hE x x).mul (hE y r)).mul (hE y s))
  exact (hE r s).sub (hN'.div hD h)

variable {I : Type} [Fintype I] {P : PhysicalNormalPlane}

def normalizedConstantMetricData (X : I→PlaneIncidence P) (a : ℝ) (G : EdgeMetric Coord) :
    I→EdgeData :=
  fun i => (a^2)⁻¹ • (X i).after.constantSquaredEdge (edgeMetricBilinForm G)

omit [Fintype I] in
theorem normalizedConstantMetricData_continuous (X : I→PlaneIncidence P) (a : ℝ) :
    Continuous (normalizedConstantMetricData X a) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply continuous_pi
  intro k
  let d := (X i).after.vertex k-(X i).after.vertex j
  change Continuous (fun G : EdgeMetric Coord => (a^2)⁻¹*G d d)
  exact continuous_const.mul (edgeMetric_eval_continuous d d)

omit [Fintype I] in
theorem normalizedConstantMetricData_flat (X : I→PlaneIncidence P) (a : ℝ) :
    normalizedConstantMetricData X a flatPairContinuous=flatNormalizedCircuitData X a := by
  funext i j k
  let d := (X i).after.vertex k-(X i).after.vertex j
  change (a^2)⁻¹*edgeMetricBilinForm flatPairContinuous d d=(a^2)⁻¹*flatPair d d
  rw [edgeMetricBilinForm_flat]

theorem actual_constant_metric_nearby_strict (X : I→PlaneIncidence P) (next : Equiv.Perm I)
    (a : ℝ) (ha : a≠0)
    (hn : let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1)
      flatPair x x*flatPair y y-(flatPair x y)^2≠0)
    (hO : ∀ i,SignedGramAngle.orientedArea (X i).ray (X (next i)).ray≠0) :
    ∀ᶠ G in 𝓝 flatPairContinuous,
      normalizedConstantMetricData X a G∈normalizedCircuitDomain X next a ∧
      (let A := P.constantSchur (edgeMetricBilinForm G) ⟨1,0⟩ ⟨1,0⟩
       let B := P.constantSchur (edgeMetricBilinForm G) ⟨1,0⟩ ⟨0,1⟩
       let C := P.constantSchur (edgeMetricBilinForm G) ⟨0,1⟩ ⟨0,1⟩
       A<0 ∧ 0<C-B^2/A) ∧
      (∀ i,0<P.constantSchur (edgeMetricBilinForm G) (X i).ray (X i).ray) := by
  have hT : ∀ᶠ G in 𝓝 flatPairContinuous, normalizedConstantMetricData X a G∈normalizedCircuitDomain X next a := by
    apply (normalizedConstantMetricData_continuous X a).continuousAt
    apply (isOpen_normalizedCircuitDomain X next a).mem_nhds
    rw [normalizedConstantMetricData_flat]
    exact actualNormalizedLengthDefect_flatStrict X next a ha hn hO
  let g := fun (u v : NVec ℝ) (G : EdgeMetric Coord) => P.constantSchur (edgeMetricBilinForm G) u v
  have hg (u v : NVec ℝ) : ContinuousAt (g u v) flatPairContinuous :=
    P.constantSchur_metric_continuousAt flatPairContinuous u v hn
  have h₀ (u v : NVec ℝ) : g u v flatPairContinuous=eta u v := by
    simp only [g,edgeMetricBilinForm_flat,P.constantSchur_flat_eta]
  let A := g ⟨1,0⟩ ⟨1,0⟩
  let B := g ⟨1,0⟩ ⟨0,1⟩
  let C := g ⟨0,1⟩ ⟨0,1⟩
  have hA₀ : A flatPairContinuous<0 := by dsimp [A]; rw [h₀]; norm_num [eta]
  have hC₀ : 0<C flatPairContinuous-(B flatPairContinuous)^2/A flatPairContinuous := by
    dsimp [A,B,C]
    rw [h₀,h₀,h₀]
    norm_num [eta]
  have hA : ∀ᶠ G in 𝓝 flatPairContinuous,A G<0 := (hg _ _) (Iio_mem_nhds hA₀)
  have hd : ContinuousAt (fun G => C G-(B G)^2/A G) flatPairContinuous :=
    (hg _ _).sub (((hg _ _).pow 2).div (hg _ _) hA₀.ne)
  have hC : ∀ᶠ G in 𝓝 flatPairContinuous,0<C G-(B G)^2/A G := hd (Ioi_mem_nhds hC₀)
  have hSp : ∀ᶠ G in 𝓝 flatPairContinuous,∀ i,0<g (X i).ray (X i).ray G := by
    apply Filter.eventually_all.mpr
    intro i
    have hm : 0<g (X i).ray (X i).ray flatPairContinuous := by rw [h₀,(X i).ray_unit]; norm_num
    exact (hg _ _) (Ioi_mem_nhds hm)
  filter_upwards [hT,hA,hC,hSp] with G hG h₁ h₂ h₃
  exact ⟨hG,⟨h₁,h₂⟩,h₃⟩

end
end SAQG.Sections.Gravity.ReggeInterpolation
