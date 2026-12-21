import Gravity.Section27WeldAnnulusChart
import Gravity.Section27QuietArea
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Actual Cartesian derivatives and signed determinants on the circular
weld: outside, the raw signed square has absolute determinant 4σ²;
inside, the genuine radial weld has determinant 2σ³/ρ. Hence both area
densities expressed in the old annular chart are 1/(4·cornerRad Z). -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
open Filter Topology
namespace SAQG.Full.Gravity.ProductScreen

def oldWeldChartWeight (Z : ℝ×ℝ) : ℝ := 1 / (4 * cornerRad Z)

def rawCornerSquareDerivative (s : Bool) (z : ℝ×ℝ) : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![2*z.1, -2*z.2; 2*sheetSign s*z.2, 2*sheetSign s*z.1]).toContinuousLinearMap

theorem actual_raw_corner_square_hasFDerivAt (s : Bool) (z : ℝ×ℝ) :
    HasFDerivAt (rawCornerSquare s) (rawCornerSquareDerivative s z) z := by
  unfold rawCornerSquareDerivative rawCornerSquare
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hX : HasFDerivAt (Prod.fst : ℝ×ℝ→ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hY : HasFDerivAt (Prod.snd : ℝ×ℝ→ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hp := ((hX.pow 2).sub (hY.pow 2)).prodMk
    (((hX.mul hY).const_mul 2).const_mul (sheetSign s))
  convert hp using 1 <;> ext v <;> simp [smul_smul,smul_neg,neg_smul] <;> ring_nf <;> simp

theorem actual_raw_corner_square_abs_det (s : Bool) (z : ℝ×ℝ) :
    |(rawCornerSquareDerivative s z).det|=4*cornerNormSq z := by
  have hN : 0≤4*cornerNormSq z := mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have he : (rawCornerSquareDerivative s z).det=sheetSign s*(4*cornerNormSq z) := by
    unfold rawCornerSquareDerivative
    simp only [LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
    unfold cornerNormSq
    ring
  rw [he,abs_mul,sheet_sign_abs,one_mul,abs_of_nonneg hN]

private def radiusLine (z : ℝ×ℝ) : (ℝ×ℝ) →L[ℝ] ℝ :=
  (cornerRad z)⁻¹ •
    (z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ+z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem actual_corner_rad_hasFDerivAt (z : ℝ×ℝ) (hz : 0<cornerNormSq z) :
    HasFDerivAt cornerRad (radiusLine z) z := by
  have hX : HasFDerivAt (Prod.fst : ℝ×ℝ→ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hY : HasFDerivAt (Prod.snd : ℝ×ℝ→ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hn := (hX.pow 2).add (hY.pow 2)
  have hz' : ((fun x : ℝ×ℝ => x.1^2)+(fun x : ℝ×ℝ => x.2^2)) z≠0 := hz.ne'
  unfold radiusLine
  convert hn.sqrt hz' using 1 <;> ext v <;>
    simp [cornerRad,cornerNormSq,div_eq_mul_inv] <;> ring

def concreteCollarFactor (r : ℝ) : ℝ := (r+concreteWeldIntercept)^2/r

def concreteCollarFactorSlope (r : ℝ) : ℝ :=
    (2*(r+concreteWeldIntercept)*r-(r+concreteWeldIntercept)^2)/r^2

private theorem actual_collar_factor_hasDerivAt (r : ℝ) (hr : r≠0) :
    HasDerivAt concreteCollarFactor (concreteCollarFactorSlope r) r := by
  unfold concreteCollarFactor concreteCollarFactorSlope
  convert (((hasDerivAt_id r).add_const concreteWeldIntercept).pow 2).div
    (hasDerivAt_id r) hr using 1 <;> (try funext t) <;> simp <;> ring

def capCollarDerivative (z : ℝ×ℝ) : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) :=
  let d := concreteCollarFactor (cornerRad z)
  let a := concreteCollarFactorSlope (cornerRad z)/cornerRad z
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![d+a*z.1^2, a*z.1*z.2; a*z.2*z.1, d+a*z.2^2]).toContinuousLinearMap

theorem actual_cap_weld_hasFDerivAt (z : ℝ×ℝ) (hz : 3<cornerRad z) :
    HasFDerivAt actual_cap_disk_weld (capCollarDerivative z) z := by
  have hr : 0<cornerRad z := (by norm_num : (0:ℝ)<3).trans hz
  have hq : 0<cornerNormSq z := Real.sqrt_pos.mp hr
  have hF := (actual_collar_factor_hasDerivAt (cornerRad z) hr.ne').comp_hasFDerivAt z
    (actual_corner_rad_hasFDerivAt z hq)
  have hG := (hF.mul (hasFDerivAt_fst (p:=z))).prodMk (hF.mul (hasFDerivAt_snd (p:=z)))
  have hj : HasFDerivAt (fun q=>cornerScale (concreteCollarFactor (cornerRad q)) q)
      (capCollarDerivative z) z := by
    unfold capCollarDerivative
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    convert hG using 1
    all_goals ext v <;> simp [radiusLine,div_eq_mul_inv,cornerScale] <;> ring
  apply hj.congr_of_eventuallyEq
  have hCont : Continuous cornerRad := by unfold cornerRad cornerNormSq; fun_prop
  have hmem : z∈{q : ℝ×ℝ | (3:ℝ)<cornerRad q} := hz
  filter_upwards [(isOpen_lt continuous_const hCont).mem_nhds hmem] with q hq
  have hq' : 3<cornerRad q := hq
  have hrq : cornerRad q≠0 := ((by norm_num : (0:ℝ)<3).trans hq').ne'
  simp [actual_cap_disk_weld,capWeldFactor,concreteCollarFactor,hrq,
    concreteWeldRadius_collar _ (by linarith only [hq'])]

theorem actual_cap_weld_det (z : ℝ×ℝ) (hz : 3<cornerRad z) :
    (capCollarDerivative z).det=2*(cornerRad z+concreteWeldIntercept)^3/cornerRad z := by
  let r := cornerRad z
  let c := concreteWeldIntercept
  let d := concreteCollarFactor r
  let a := concreteCollarFactorSlope r/r
  have hr : 0<r := (by norm_num : (0:ℝ)<3).trans hz
  have ht : r^2=z.1^2+z.2^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have he : (capCollarDerivative z).det = d*(d+a*r^2) := by
    unfold capCollarDerivative
    simp only [LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
    change (d+a*z.1^2)*(d+a*z.2^2)-(a*z.1*z.2)*(a*z.2*z.1)=d*(d+a*r^2)
    linear_combination -(d*a)*ht
  rw [he]
  unfold d a concreteCollarFactor concreteCollarFactorSlope
  change (r+c)^2/r*((r+c)^2/r+((2*(r+c)*r-(r+c)^2)/r^2/r)*r^2)=2*(r+c)^3/r
  field_simp [hr.ne'] <;> ring

theorem actual_flat_branch_area_weld_balance (s : Bool) (z : ℝ×ℝ)
    (hz : 0<cornerNormSq z) :
    |(rawCornerSquareDerivative s z).det| * oldWeldChartWeight (rawCornerSquare s z)=1 := by
  rw [actual_raw_corner_square_abs_det,oldWeldChartWeight,cornerRad,actual_raw_corner_normSq,
    Real.sqrt_sq hz.le]
  field_simp [hz.ne']

theorem actual_cap_area_weld_balance (z : ℝ×ℝ) (hz : 3<cornerRad z) :
    |(capCollarDerivative z).det| * oldWeldChartWeight (actual_cap_disk_weld z) =
      concreteCapAreaWeight z := by
  have hr : 0<cornerRad z := (by norm_num : (0:ℝ)<3).trans hz
  have hq : 0<cornerNormSq z := Real.sqrt_pos.mp hr
  have hw : concreteWeldRadius (cornerRad z)=cornerRad z+concreteWeldIntercept :=
    concreteWeldRadius_collar _ (by linarith only [hz])
  have hp : 0<cornerRad z+concreteWeldIntercept := by
    linarith only [hr,concreteWeldIntercept_bounds.1]
  have hS : 0≤coreRadius actualSmoothUnitCore.w (1/2) (cornerRad z) :=
    (core_positive_radius actualSmoothUnitCore (1/2) (cornerRad z) (by norm_num) (by norm_num) hr).le
  rw [concreteCapAreaWeight,actual_cartesian_cap_det_away z hq,Real.sqrt_sq (div_nonneg hS hr.le),
    concreteWeldRadius_metric_collar _ hz.le, actual_cap_weld_det z hz,
    abs_of_pos (div_pos (mul_pos (by norm_num) (pow_pos hp _)) hr),
    oldWeldChartWeight,actual_cap_disk_weld_radius,hw]
  field_simp [hr.ne',hp.ne'] <;> ring

#print axioms actual_raw_corner_square_hasFDerivAt
#print axioms actual_raw_corner_square_abs_det
#print axioms actual_cap_weld_hasFDerivAt
#print axioms actual_cap_weld_det
#print axioms actual_flat_branch_area_weld_balance
#print axioms actual_cap_area_weld_balance
end SAQG.Full.Gravity.ProductScreen
