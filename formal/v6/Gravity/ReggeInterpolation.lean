import Gravity.GeodesicRescaled
import Gravity.AffineStar
import Mathlib.Analysis.Calculus.MeanValue

/-! Lowest-order real Regge interpolation on a physical affine 4-simplex.
Lengths of *all* physical edges are at most h. The inverse normalized
linear frame is the independent shape-regularity control; the metric
moments are line integrals on the actual oriented straight edges. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set MeasureTheory AffineStar GeodesicEdge
open scoped BigOperators Interval ContDiff
noncomputable section

abbrev Vtx := Option (Fin 4)

def refVertex : Vtx → Coord
  | none => 0
  | some i => axis i

structure AffineCell where
  base : Coord
  h : ℝ
  h_nonneg : 0≤h
  frame : Coord ≃L[ℝ] Coord
  unitEdge : ∀ i j : Vtx, ‖frame (refVertex j-refVertex i)‖≤1

def AffineCell.dir (S : AffineCell) (i j : Vtx) : Coord :=
  S.frame (refVertex j-refVertex i)

def AffineCell.vertex (S : AffineCell) (i : Vtx) : Coord :=
  S.base+S.h • S.frame (refVertex i)

def AffineCell.along (S : AffineCell) (i j : Vtx) (t : ℝ) : Coord :=
  S.vertex i+t • (S.vertex j-S.vertex i)

theorem AffineCell.side_vector (S : AffineCell) (i j : Vtx) :
    S.vertex j-S.vertex i=S.h • S.dir i j := by
  unfold AffineCell.vertex AffineCell.dir
  rw [map_sub,smul_sub]
  abel

theorem AffineCell.side_length_le (S : AffineCell) (i j : Vtx) :
    ‖S.vertex j-S.vertex i‖≤S.h := by
  rw [S.side_vector,norm_smul,Real.norm_eq_abs,abs_of_nonneg S.h_nonneg]
  exact mul_le_of_le_one_right S.h_nonneg (S.unitEdge i j)

theorem AffineCell.spoke_bound (S : AffineCell) (i : Vtx) :
    ‖S.frame (refVertex i)‖≤1 := by
  simpa [refVertex] using S.unitEdge none i

theorem AffineCell.simplex_subset_ball (S : AffineCell) :
    convexHull ℝ (range S.vertex) ⊆ Metric.closedBall S.base S.h := by
  apply convexHull_min _ (convex_closedBall S.base S.h)
  rintro _ ⟨i,rfl⟩
  apply mem_closedBall_iff_norm.mpr
  unfold AffineCell.vertex
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg S.h_nonneg]
  exact mul_le_of_le_one_right S.h_nonneg (S.spoke_bound i)

theorem AffineCell.along_bound (S : AffineCell) (i j : Vtx) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ‖S.along i j t-S.base‖≤S.h := by
  have He : S.along i j t-S.base =
      S.h • ((1-t) • S.frame (refVertex i)+t • S.frame (refVertex j)) := by
    unfold AffineCell.along
    rw [S.side_vector]
    unfold AffineCell.vertex AffineCell.dir
    rw [map_sub]
    module
  rw [He,norm_smul,Real.norm_eq_abs,abs_of_nonneg S.h_nonneg]
  apply mul_le_of_le_one_right S.h_nonneg
  calc
    ‖(1-t) • S.frame (refVertex i)+t • S.frame (refVertex j)‖ ≤
        ‖(1-t) • S.frame (refVertex i)‖+‖t • S.frame (refVertex j)‖ := norm_add_le _ _
    _ ≤ (1-t)*1+t*1 := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
      exact add_le_add (mul_le_mul_of_nonneg_left (S.spoke_bound i) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (S.spoke_bound j) ht.1)
    _ = 1 := by ring

theorem AffineCell.along_continuous (S : AffineCell) (i j : Vtx) :
    Continuous (S.along i j) := by
  unfold AffineCell.along
  fun_prop

def moment (S : AffineCell) (g : Coord → EdgeMetric Coord) (i j : Vtx) : ℝ :=
  ∫ t in (0:ℝ)..1, g (S.along i j t) (S.dir i j) (S.dir i j)

def physicalMoment (S : AffineCell) (g : Coord → EdgeMetric Coord) (i j : Vtx) : ℝ :=
  ∫ t in (0:ℝ)..1, g (S.along i j t) (S.vertex j-S.vertex i) (S.vertex j-S.vertex i)

theorem physicalMoment_normalize (S : AffineCell) (g : Coord → EdgeMetric Coord) (i j : Vtx) :
    physicalMoment S g i j=S.h^2*moment S g i j := by
  unfold physicalMoment moment
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [S.side_vector,map_smul]
  rw [map_smul]
  change S.h*(S.h*g (S.along i j t) (S.dir i j) (S.dir i j)) = _
  ring

theorem moment_same (S : AffineCell) (g : Coord → EdgeMetric Coord) (i : Vtx) :
    moment S g i i=0 := by
  simp [moment,AffineCell.dir]

theorem moment_reverse (S : AffineCell) (g : Coord → EdgeMetric Coord) (i j : Vtx) :
    moment S g i j=moment S g j i := by
  have ht (t : ℝ) : S.along j i (1-t)=S.along i j t := by
    unfold AffineCell.along
    module
  have hd : S.dir j i = -S.dir i j := by
    unfold AffineCell.dir
    rw [←map_neg,neg_sub]
  unfold moment
  have hs := intervalIntegral.integral_comp_sub_left
    (f:=fun t => g (S.along j i t) (S.dir j i) (S.dir j i)) (a:=0) (b:=1) 1
  rw [sub_self,sub_zero] at hs
  rw [←hs]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [ht,hd,map_neg]
  change _ = -(g (S.along i j t) (-S.dir i j) (S.dir i j))
  rw [map_neg]
  change _ = -(-(g (S.along i j t) (S.dir i j) (S.dir i j)))
  rw [neg_neg]

def coefficients (S : AffineCell) (g : Coord → EdgeMetric Coord) (i j : Fin 4) : ℝ :=
  (moment S g none (some i)+moment S g none (some j)-moment S g (some i) (some j))/2

def interpolant (S : AffineCell) (g : Coord → EdgeMetric Coord) (u v : Coord) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, coefficients S g i j*(S.frame.symm u i)*(S.frame.symm v j)

theorem coefficients_symm (S : AffineCell) (g : Coord → EdgeMetric Coord) (i j : Fin 4) :
    coefficients S g i j=coefficients S g j i := by
  unfold coefficients
  rw [moment_reverse S g (some j) (some i)]
  ring

theorem coefficients_diag (S : AffineCell) (g : Coord → EdgeMetric Coord) (i : Fin 4) :
    coefficients S g i i=moment S g none (some i) := by
  rw [coefficients,moment_same]
  ring

theorem interpolant_frame_eval (S : AffineCell) (g : Coord → EdgeMetric Coord) (i j : Fin 4) :
    interpolant S g (S.frame (axis i)) (S.frame (axis j))=coefficients S g i j := by
  simp [interpolant,axis,mul_ite]

theorem interpolant_direction_moment (S : AffineCell) (g : Coord → EdgeMetric Coord) (i j : Vtx) :
    interpolant S g (S.dir i j) (S.dir i j)=moment S g i j := by
  rcases i with _|i <;> rcases j with _|j
  · simp [interpolant,AffineCell.dir,refVertex,moment_same]
  · simpa only [AffineCell.dir,refVertex,sub_zero,coefficients_diag] using interpolant_frame_eval S g j j
  · rw [moment_reverse S g (some i) none,←coefficients_diag S g i]
    unfold AffineCell.dir interpolant
    simp [refVertex,axis,mul_ite]
  · unfold AffineCell.dir interpolant
    simp only [ContinuousLinearEquiv.symm_apply_apply,refVertex,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,
      axis,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [coefficients_diag,coefficients_diag,coefficients_symm S g j i]
    unfold coefficients
    ring

def metricLipschitzOn (g : Coord → EdgeMetric Coord) (D : Set Coord) (L : ℝ) : Prop :=
  ∀ x∈D, ∀ y∈D, ‖g y-g x‖≤L*‖y-x‖

theorem metricLipschitzOn_of_derivative (g : Coord → EdgeMetric Coord) (D : Set Coord) (L : ℝ)
    (hD : Convex ℝ D) (hL : 0≤L)
    (hd : ∀ u v, ∀ x∈D, DifferentiableAt ℝ (fun y => g y u v) x)
    (hb : ∀ u v, ∀ x∈D, ‖fderiv ℝ (fun y => g y u v) x‖≤L*‖u‖*‖v‖) :
    metricLipschitzOn g D L := by
  intro x hx y hy
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL (norm_nonneg _))
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hL (norm_nonneg _)) (norm_nonneg _))
  intro v
  change ‖g y u v-g x u v‖≤_
  calc
    _ ≤ (L*‖u‖*‖v‖)*‖y-x‖ := hD.norm_image_sub_le_of_norm_fderiv_le (hd u v) (hb u v) hx hy
    _ = _ := by ring

private theorem bilinear_eval_bound (G : EdgeMetric Coord) (u v : Coord) :
    ‖G u v‖≤‖G‖*‖u‖*‖v‖ :=
  (ContinuousLinearMap.le_opNorm (G u) v).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm G u) (norm_nonneg _))

set_option maxHeartbeats 500000 in
theorem moment_error (S : AffineCell) (g : Coord → EdgeMetric Coord) (D : Set Coord)
    (L : ℝ) (hL : 0≤L) (hLip : metricLipschitzOn g D L) (hg : Continuous g)
    (hDom : Metric.closedBall S.base S.h ⊆ D) (x : Coord) (hx : x∈Metric.closedBall S.base S.h)
    (i j : Vtx) :
    |moment S g i j-g x (S.dir i j) (S.dir i j)| ≤ 2*L*S.h := by
  let d := S.dir i j
  have hf : Continuous (fun t : ℝ => g (S.along i j t) d d) :=
    ((hg.comp (S.along_continuous i j)).clm_apply continuous_const).clm_apply continuous_const
  have int_eq : moment S g i j-g x d d =
      ∫ t in (0:ℝ)..1, (g (S.along i j t)-g x) d d := by
    unfold moment
    change _ = ∫ t in (0:ℝ)..1, g (S.along i j t) d d-g x d d
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable 0 1) intervalIntegrable_const]
    simp [d]
  rw [show S.dir i j=d by rfl,int_eq,←Real.norm_eq_abs]
  have Hb t (ht : t∈Set.uIcc (0:ℝ) 1) :
      ‖(g (S.along i j t)-g x) d d‖ ≤ 2*L*S.h := by
    have ht' : t∈Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht
    have htB : S.along i j t∈Metric.closedBall S.base S.h :=
      mem_closedBall_iff_norm.mpr (S.along_bound i j ht')
    have hxB := mem_closedBall_iff_norm.mp hx
    have hn := (norm_sub_le (S.along i j t-S.base) (x-S.base)).trans
      (add_le_add (S.along_bound i j ht') hxB)
    have he : S.along i j t-S.base-(x-S.base)=S.along i j t-x := by abel
    rw [he] at hn
    have hDir : ‖d‖≤1 := S.unitEdge i j
    have hN := ContinuousLinearMap.opNorm_nonneg (g (S.along i j t)-g x)
    calc
      _ ≤ ‖g (S.along i j t)-g x‖*‖d‖*‖d‖ := bilinear_eval_bound _ _ _
      _ ≤ ‖g (S.along i j t)-g x‖ :=
        calc
          _ ≤ ‖g (S.along i j t)-g x‖*‖d‖ :=
            mul_le_of_le_one_right (mul_nonneg hN (norm_nonneg _)) hDir
          _ ≤ ‖g (S.along i j t)-g x‖ :=
            mul_le_of_le_one_right hN hDir
      _ ≤ L*‖S.along i j t-x‖ := hLip x (hDom hx) (S.along i j t) (hDom htB)
      _ ≤ L*(S.h+S.h) := mul_le_mul_of_nonneg_left hn hL
      _ = 2*L*S.h := by ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (f:=fun t => (g (S.along i j t)-g x) d d)
    (fun t ht => Hb t (uIoc_subset_uIcc ht))

theorem coefficient_error (S : AffineCell) (g : Coord → EdgeMetric Coord) (D : Set Coord)
    (L : ℝ) (hL : 0≤L) (hLip : metricLipschitzOn g D L) (hg : Continuous g)
    (hSym : ∀ x u v, g x u v=g x v u)
    (hDom : Metric.closedBall S.base S.h ⊆ D) (x : Coord) (hx : x∈Metric.closedBall S.base S.h)
    (i j : Fin 4) :
    |coefficients S g i j-g x (S.frame (axis i)) (S.frame (axis j))|≤3*L*S.h := by
  let u := S.frame (axis i)
  let v := S.frame (axis j)
  have hd : S.dir (some i) (some j)=v-u := by
    unfold AffineCell.dir
    simp only [refVertex,map_sub,u,v]
  have e₁ := moment_error S g D L hL hLip hg hDom x hx none (some i)
  have e₂ := moment_error S g D L hL hLip hg hDom x hx none (some j)
  have e₃ := moment_error S g D L hL hLip hg hDom x hx (some i) (some j)
  rw [hd] at e₃
  have du : S.dir none (some i)=u := by simp [AffineCell.dir,refVertex,u]
  have dv : S.dir none (some j)=v := by simp [AffineCell.dir,refVertex,v]
  rw [du] at e₁
  rw [dv] at e₂
  have hp : g x (v-u) (v-u) = g x v v+g x u u-2*g x u v := by
    rw [map_sub, map_sub (g x) v u]
    change (g x v v-g x u v)-(g x v u-g x u u) = _
    rw [hSym x v u]
    ring
  rw [hp] at e₃
  rw [abs_le] at e₁ e₂ e₃ ⊢
  unfold coefficients
  constructor <;> linarith [e₁.1,e₁.2,e₂.1,e₂.2,e₃.1,e₃.2]

private theorem axis_expand (u : Coord) : (∑ i : Fin 4, u i • axis i)=u := by
  funext j
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,axis,mul_ite,Finset.sum_ite_eq']

theorem form_in_frame (S : AffineCell) (G : EdgeMetric Coord) (u v : Coord) :
    G u v=∑ i : Fin 4, ∑ j : Fin 4,
      G (S.frame (axis i)) (S.frame (axis j))*(S.frame.symm u i)*(S.frame.symm v j) := by
  have he (z : Coord) :
      (∑ i : Fin 4, S.frame.symm z i • S.frame (axis i))=z := by
    simp_rw [←map_smul]
    rw [←map_sum,axis_expand,ContinuousLinearEquiv.apply_symm_apply]
  have hleft : G u v=∑ i : Fin 4, S.frame.symm u i*G (S.frame (axis i)) v := by
    conv_lhs => rw [←he u]
    rw [map_sum]
    simp only [map_smul]
    simp [smul_eq_mul]
  have hright (i : Fin 4) : G (S.frame (axis i)) v =
      ∑ j : Fin 4, S.frame.symm v j*G (S.frame (axis i)) (S.frame (axis j)) := by
    conv_lhs => rw [←he v]
    simp [map_sum, map_smul,smul_eq_mul]
  rw [hleft]
  apply Finset.sum_congr rfl
  intro i _
  rw [hright,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Strong consistency on the physical cell. The factor 48 is explicit
(16 coordinate pairs, bound 3 per polarized coefficient). The operator
norm of the inverse *normalized* frame is independent of h. -/
theorem interpolant_pointwise_error (S : AffineCell) (g : Coord → EdgeMetric Coord) (D : Set Coord)
    (L C : ℝ) (hL : 0≤L) (hC : 0≤C)
    (hShape : ‖(S.frame.symm : Coord →L[ℝ] Coord)‖≤C)
    (hLip : metricLipschitzOn g D L) (hg : Continuous g)
    (hSym : ∀ x u v, g x u v=g x v u)
    (hDom : Metric.closedBall S.base S.h ⊆ D) (x : Coord) (hx : x∈Metric.closedBall S.base S.h)
    (u v : Coord) :
    |interpolant S g u v-g x u v|≤48*L*C^2*S.h*‖u‖*‖v‖ := by
  rw [form_in_frame S (g x) u v]
  unfold interpolant
  simp_rw [←Finset.sum_sub_distrib]
  have hb (z : Coord) (i : Fin 4) : |S.frame.symm z i|≤C*‖z‖ :=
    (norm_le_pi_norm (S.frame.symm z) i).trans
      ((ContinuousLinearMap.le_opNorm (S.frame.symm : Coord →L[ℝ] Coord) z).trans
        (mul_le_mul_of_nonneg_right hShape (norm_nonneg _)))
  have hn (i j : Fin 4) :
      |coefficients S g i j*(S.frame.symm u i)*(S.frame.symm v j)-
        g x (S.frame (axis i)) (S.frame (axis j))*(S.frame.symm u i)*(S.frame.symm v j)|≤
      3*L*S.h*(C*‖u‖)*(C*‖v‖) := by
    rw [←sub_mul,←sub_mul,abs_mul,abs_mul]
    have h3 : 0≤3*L*S.h := mul_nonneg (mul_nonneg (by norm_num) hL) S.h_nonneg
    exact mul_le_mul (mul_le_mul
      (coefficient_error S g D L hL hLip hg hSym hDom x hx i j) (hb u i)
      (abs_nonneg _) h3) (hb v j) (abs_nonneg _) (mul_nonneg h3 (mul_nonneg hC (norm_nonneg _)))
  calc
    _ ≤ ∑ i : Fin 4, |∑ j : Fin 4, _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, |coefficients S g i j*(S.frame.symm u i)*(S.frame.symm v j)-
        g x (S.frame (axis i)) (S.frame (axis j))*(S.frame.symm u i)*(S.frame.symm v j)| :=
      Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (3*L*S.h*(C*‖u‖)*(C*‖v‖)) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hn i j))
    _ = _ := by simp; ring

end
end SAQG.Sections.Gravity.ReggeInterpolation
