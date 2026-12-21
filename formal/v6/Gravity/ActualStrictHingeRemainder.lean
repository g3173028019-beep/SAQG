import Gravity.NonlinearLengthRay
import Gravity.GeodesicHingeResidual

/-! Combine the actual normalized geodesic data with a real local strict
intrinsic defect branch. The finite weighted residual follows from the
ambient Hessian bound, affine cancellation, shape/metric controls and
ordinary area variation. It is not assumed as an action convergence. -/
namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set Filter GeodesicBVP GeodesicParamJet
open scoped BigOperators Topology ContDiff
noncomputable section

variable {ι P E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def trueGeodesicLengthVector (W : ι→UniformChart P E) (p : P) : ι→ℝ :=
  fun i => (W i).normalizedEnergy p

def trueStraightLengthVector (W : ι→UniformChart P E) (p : P) : ι→ℝ :=
  fun i => (W i).straightNormalizedEnergy p

theorem trueGeodesicLengthVector_eq (W : ι→UniformChart P E) (p : P) :
    trueGeodesicLengthVector W p=trueStraightLengthVector W p+actualPathErrors W p := by
  funext i
  change (W i).normalizedEnergy p=(W i).straightNormalizedEnergy p+
    ((W i).normalizedEnergy p-(W i).straightNormalizedEnergy p)
  ring

theorem actual_strict_weighted_hinge_remainder
    (W : ι→UniformChart P E) (p : P) (H : ∀ i,MetricTubeBounds (W i) p)
    (D : (ι→ℝ)→ℝ) (U K : Set (ι→ℝ)) (hU : IsOpen U) (hK : Convex ℝ K) (hKU : K⊆U)
    (hD : ContDiffOn ℝ 2 D U)
    (base flat affinePart rem : ι→ℝ) (hbase : base∈K) (hflat : flat∈K) (hConst : D base=0)
    (a r tubeC metricM Hess Aff Ref Rem Garea AreaWeight FlatSize TestSize : ℝ)
    (positive : 0≤a ∧ 0≤r ∧ 0≤tubeC ∧ 0≤metricM ∧ 0≤Hess ∧ 0≤Aff ∧
      0≤Ref ∧ 0≤Rem ∧ 0≤Garea ∧ 0≤AreaWeight ∧ 0≤FlatSize ∧ 0≤TestSize)
    (small : a≤r ∧ a*r≤1)
    (hscale : ∀ i, |(W i).scale p|=a) (hmetric : ∀ i,(H i).M≤metricM)
    (hκ : ∀ i,(H i).κ≤tubeC*r)
    (hHess : ∀ x∈K, ‖iteratedFDeriv ℝ 2 D x‖≤Hess)
    (hStraight : trueStraightLengthVector W p=base+affinePart+rem)
    (lengthSegment : ∀ t∈Icc (0:ℝ) 1,base+t • (affinePart+rem+actualPathErrors W p)∈K)
    (affineSize : ‖affinePart‖≤Aff*a*r)
    (constantsNear : ‖base-flat‖≤Ref*r^2) (tailSize : ‖rem‖≤Rem*a^2)
    (affineKills : (fderiv ℝ D base) affinePart=0 ∧ (fderiv ℝ D flat) affinePart=0)
    (A Aflat test : ℝ)
    (areaSize : |A|≤AreaWeight*a^2) (areaChange : |A-Aflat|≤Garea*a^2*r^2)
    (flatDefect : |(fderiv ℝ D flat) (affinePart+rem)|≤FlatSize*a^2) (testBound : |test|≤TestSize) :
    let G := (metricM+4)*tubeC^2
    let B := Hess*(Aff+Rem+G)^2/2 + ‖fderiv ℝ D base‖*G + Hess*Ref*Rem
    |2*test*(A*D (trueGeodesicLengthVector W p))-
      2*test*(Aflat*(fderiv ℝ D flat) (affinePart+rem))|≤
      (2*TestSize*(AreaWeight*B+Garea*FlatSize))*a^4*r^2 := by
  obtain ⟨ha,hr,hC,hM,hH,hAff,hRef,hRem,hGarea,hArea,hFlat,hTest⟩ := positive
  obtain ⟨hs,har⟩ := small
  let G := (metricM+4)*tubeC^2
  have hG : 0≤G := by dsimp [G]; positivity
  let B := Hess*(Aff+Rem+G)^2/2 + ‖fderiv ℝ D base‖*G + Hess*Ref*Rem
  have hB : 0≤B := by dsimp [B]; positivity
  let Egeo := actualPathErrors W p
  have hErr : ‖Egeo‖≤G*a^2*r^2 :=
    actualPathErrors_bound W p H a r tubeC metricM hr hC hM hscale hmetric hκ
  have hInc : ‖affinePart+rem+Egeo‖≤(Aff+Rem+G)*a*r := by
    have hR : Rem*a^2≤Rem*a*r := by nlinarith [mul_nonneg (mul_nonneg hRem ha) (sub_nonneg.mpr hs)]
    have hE : G*a^2*r^2≤G*a*r := by
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hG ha) hr) (sub_nonneg.mpr har)]
    calc
      _ ≤ ‖affinePart‖+‖rem‖+‖Egeo‖ := (norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ Aff*a*r+Rem*a*r+G*a*r :=
        add_le_add (add_le_add affineSize (tailSize.trans hR)) (hErr.trans hE)
      _ = _ := by ring
  have hθ := strict_branch_nonlinear_defect_error D U K hU hK hKU hD base flat affinePart rem Egeo
    hbase hflat hConst a r Hess (Aff+Rem+G) Ref Rem G ha hr hH (by positivity)
    hRef hRem hG hHess lengthSegment hInc constantsNear tailSize hErr affineKills
  have htrue : trueGeodesicLengthVector W p=base+(affinePart+rem+Egeo) := by
    rw [trueGeodesicLengthVector_eq,hStraight]
    change base+affinePart+rem+Egeo=_
    abel
  have hDθ : |D (trueGeodesicLengthVector W p)-(fderiv ℝ D flat) (affinePart+rem)|≤B*a^2*r^2 := by
    rw [htrue]
    exact hθ
  exact weighted_hinge_error A Aflat (D (trueGeodesicLengthVector W p))
    ((fderiv ℝ D flat) (affinePart+rem)) test a r B Garea AreaWeight FlatSize TestSize
    ⟨ha,hr,hB,hGarea,hArea,hFlat,hTest⟩ areaSize areaChange hDθ flatDefect testBound

end
end SAQG.Sections.Gravity.GeodesicRescaled
