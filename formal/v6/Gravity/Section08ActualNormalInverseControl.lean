import Gravity.ReggeQuadraticNormalChart
import Gravity.Section08RechartedSupportCovered
import Gravity.Section08ActualOrientedLocalMesh

/-! Fit-free input for the physical partial atlas: a true inverse of
the exact Koszul quadratic normal chart on a full source ball,
quantitative almost-identity secants, and their actual registered
vertex-Jacobian residual after simplex interpolation. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric ContinuousLinearMap AffineStar GeodesicBVP
open scoped BigOperators Topology ContDiff NNReal
noncomputable section
set_option maxHeartbeats 3000000

theorem quadraticMetricChart_actual_residual_secants (γ : Connection Coord) (c x y : Coord) (r : ℝ)
    (hx : ‖x‖≤r) (hy : ‖y‖≤r) :
    ‖quadraticMetricChart γ c x-quadraticMetricChart γ c y-(x-y)‖≤‖γ‖*r*‖x-y‖ := by
  let d := x-y
  let f := quadraticMetricChart γ c
  have E : f x-f y-d=-(1/2:ℝ) • (γ x d+γ d y) := by
    have h1 : γ x (x-y)=γ x x-γ x y := map_sub (γ x) x y
    have h2 : γ (x-y) y=γ x y-γ y y := by rw [map_sub]; rfl
    dsimp only [f,quadraticMetricChart,d]
    rw [h1,h2]; simp only [smul_add,smul_sub,neg_smul]; abel
  have hEval (u v : Coord) : ‖γ u v‖≤‖γ‖*‖u‖*‖v‖ :=
    ((γ u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (γ.le_opNorm u) (norm_nonneg _))
  rw [E,norm_smul,Real.norm_eq_abs,abs_of_nonpos (by norm_num)]
  norm_num only [neg_neg]
  calc
    _≤(1/2:ℝ)*(‖γ x d‖+‖γ d y‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _≤(1/2:ℝ)*(‖γ‖*r*‖d‖+‖γ‖*‖d‖*r) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add
        ((hEval x d).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx (ContinuousLinearMap.opNorm_nonneg γ)) (norm_nonneg _)))
        ((hEval d y).trans (mul_le_mul_of_nonneg_left hy (by positivity)))
    _=_ := by ring

theorem quadraticMetricChart_actual_operator_error (γ : Connection Coord) (c x : Coord) :
    ‖fderiv ℝ (quadraticMetricChart γ c) x-ContinuousLinearMap.id ℝ Coord‖≤‖γ‖*‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖fderiv ℝ (quadraticMetricChart γ c) x v-v‖≤_
  rw [quadraticMetricChart_differential,sub_sub_cancel_left,norm_neg]
  unfold symConnectionAt
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have L (u v : Coord) : ‖γ u v‖≤‖γ‖*‖u‖*‖v‖ :=
    ((γ u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (γ.le_opNorm u) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (L x v) (L v x))) (by positivity)).trans_eq (by ring)

theorem original_actual_normal_inverse_on_physical_ball
    (γ : Connection Coord) (c : Coord) (r : ℝ) (hr : 0<r) (small : ‖γ‖*r≤1/4) :
    ∃ Ψ : Coord→Coord,
      Ψ c=0 ∧
      (∀ y∈closedBall c (r/2),‖Ψ y‖≤(2/3:ℝ)*r ∧ quadraticMetricChart γ c (Ψ y)=y) ∧
      (∀ y∈ball c (r/2),ContDiffAt ℝ ∞ Ψ y) ∧
      (∀ y∈closedBall c (r/2),∀ z∈closedBall c (r/2),
        ‖Ψ y-Ψ z-(y-z)‖≤(4/3:ℝ)*(‖γ‖*r)*‖y-z‖) := by
  classical
  let f := quadraticMetricChart γ c
  have R (x : Coord) (hx : x∈closedBall 0 r) (y : Coord) (hy : y∈closedBall 0 r) :
      dist (f x-x) (f y-y)≤((1/4:ℝ≥0):ℝ)*dist x y := by
    rw [dist_eq_norm,dist_eq_norm,show f x-x-(f y-y)=f x-f y-(x-y) by abel]
    exact (quadraticMetricChart_actual_residual_secants γ c x y r
      (by simpa only [mem_closedBall,dist_zero_right] using hx)
      (by simpa only [mem_closedBall,dist_zero_right] using hy)).trans
      (mul_le_mul_of_nonneg_right (by simpa using small) (norm_nonneg _))
  have W := original_actual_near_identity_image_contains_ball f 0 r hr.le (1/4:ℝ≥0) (by norm_num) R
  have cover : closedBall c (r/2)⊆f '' closedBall 0 r := by
    intro y hy
    apply W
    rw [show f 0=c from quadraticMetricChart_zero _ _]
    exact closedBall_subset_closedBall (by push_cast; linarith) hy
  have inj : InjOn f (closedBall 0 r) := by
    intro x hx y hy E
    have W := quadraticMetricChart_coLip γ c x y r
      (by simpa only [mem_closedBall,dist_zero_right] using hx)
      (by simpa only [mem_closedBall,dist_zero_right] using hy)
    change (1-‖γ‖*r)*‖x-y‖≤‖f x-f y‖ at W
    rw [E,sub_self,norm_zero] at W
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right W (by linarith [small])))
  let Ψ : Coord→Coord := fun y=>if hy : y∈closedBall c (r/2) then Classical.choose (cover hy) else 0
  have spec (y : Coord) (hy : y∈closedBall c (r/2)) : Ψ y∈closedBall 0 r ∧ f (Ψ y)=y := by
    unfold Ψ
    rw [dite_eq_left hy]
    exact Classical.choose_spec (cover hy)
  have smallPre (y : Coord) (hy : y∈closedBall c (r/2)) : ‖Ψ y‖≤(2/3:ℝ)*r := by
    have H := quadraticMetricChart_coLip γ c (Ψ y) 0 r (by
      simpa only [mem_closedBall,dist_zero_right] using (spec y hy).1) (by simpa using hr.le)
    rw [sub_zero,show quadraticMetricChart γ c= f from rfl,(spec y hy).2,show f 0=c from quadraticMetricChart_zero _ _] at H
    have Q := H.trans (mem_closedBall_iff_norm.mp hy)
    have W : (3/4:ℝ)*‖Ψ y‖≤(1-‖γ‖*r)*‖Ψ y‖ := mul_le_mul_of_nonneg_right (by linarith [small]) (norm_nonneg _)
    linarith only [W.trans Q]
  refine ⟨Ψ,?_,fun y hy=>⟨smallPre y hy,(spec y hy).2⟩,?_,?_⟩
  · have h : c∈closedBall c (r/2) := mem_closedBall_self (by positivity)
    exact inj (spec c h).1 (mem_closedBall_self hr.le) ((spec c h).2.trans (quadraticMetricChart_zero _ _).symm)
  · intro y hy
    let x := Ψ y
    have cy : y∈closedBall c (r/2) := ball_subset_closedBall hy
    have xs : x∈ball 0 r := by rw [mem_ball,dist_zero_right]; linarith [smallPre y cy]
    let G := fderiv ℝ f x
    have hnx : ‖x‖≤r := le_of_lt (by simpa only [mem_ball,dist_zero_right] using xs)
    have N : ‖G-ContinuousLinearMap.id ℝ Coord‖≤1/4 :=
      (quadraticMetricChart_actual_operator_error γ c x).trans ((mul_le_mul_of_nonneg_left
        hnx (ContinuousLinearMap.opNorm_nonneg γ)).trans small)
    have low (v : Coord) : (3/4:ℝ)*‖v‖≤‖G v‖ := by
      simpa only [show (1:ℝ)-1/4=3/4 by norm_num] using
        linear_norm_lower_of_close G (ContinuousLinearMap.id ℝ Coord) 1 (1/4) N (fun _=>by simp) v
    obtain ⟨L,EL,_⟩ := exists_equiv_of_linear_lower G (3/4) (by norm_num) low
    have F : ContDiff ℝ ∞ f := quadraticMetricChart_smooth _ _ _
    have DF : HasFDerivAt f (L : Coord→L[ℝ] Coord) x := by rw [EL]; exact (F.differentiable (by simp) x).hasFDerivAt
    have Hx : ContDiffAt ℝ ∞ f x := F.contDiffAt
    let e := Hx.toOpenPartialHomeomorph f DF (by simp)
    have es : x∈e.source := Hx.mem_toOpenPartialHomeomorph_source DF (by simp)
    have fx : f x=y := (spec y cy).2
    have et : y∈e.target := by rw [←fx]; exact e.map_source es
    have cn : ContDiffAt ℝ ∞ e.symm y := by rw [←fx]; exact Hx.to_localInverse DF (by simp)
    have ey : e.symm y=x := by rw [←fx]; exact e.left_inv es
    have V : ∀ᶠ z in 𝓝 y,z∈ball c (r/2) ∧ z∈e.target ∧ e.symm z∈ball 0 r := by
      have A : ∀ᶠ z in 𝓝 y,z∈ball c (r/2) := isOpen_ball.mem_nhds hy
      have B : ∀ᶠ z in 𝓝 y,z∈e.target := e.open_target.mem_nhds et
      have C : ∀ᶠ z in 𝓝 y,e.symm z∈ball 0 r :=
        cn.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (ey.symm ▸ xs))
      exact A.and (B.and C)
    apply cn.congr_of_eventuallyEq
    filter_upwards [V] with z hz
    have zr : z∈closedBall c (r/2) := ball_subset_closedBall hz.1
    exact (inj (ball_subset_closedBall hz.2.2) (spec z zr).1
      ((show f (e.symm z)=z from e.right_inv hz.2.1).trans (spec z zr).2.symm)).symm
  · intro y hy z hz
    have hy' : ‖Ψ y‖≤r := by simpa only [mem_closedBall,dist_zero_right] using (spec y hy).1
    have hz' : ‖Ψ z‖≤r := by simpa only [mem_closedBall,dist_zero_right] using (spec z hz).1
    have e := quadraticMetricChart_actual_residual_secants γ c (Ψ y) (Ψ z) r hy' hz'
    have low := quadraticMetricChart_coLip γ c (Ψ y) (Ψ z) r hy' hz'
    rw [show quadraticMetricChart γ c=f from rfl,(spec y hy).2,(spec z hz).2] at e low
    have comp : (3/4:ℝ)*‖Ψ y-Ψ z‖≤‖y-z‖ :=
      (mul_le_mul_of_nonneg_right (show (3/4:ℝ)≤1-‖γ‖*r from by linarith [small]) (norm_nonneg _)).trans low
    rw [norm_sub_rev]
    exact (e.trans (mul_le_mul_of_nonneg_left (show ‖Ψ y-Ψ z‖≤(4/3:ℝ)*‖y-z‖ by linarith [comp]) (by positivity))).trans_eq (by ring)

#print axioms quadraticMetricChart_actual_residual_secants
#print axioms quadraticMetricChart_actual_operator_error
#print axioms original_actual_normal_inverse_on_physical_ball
end
end SAQG.Sections.Gravity.ReggeInterpolation
