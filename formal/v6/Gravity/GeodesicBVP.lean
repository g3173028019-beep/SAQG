import Gravity.GeodesicEdge
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.MetricSpace.Contracting

/-! Short affinely parametrized geodesic boundary-value problem in a Banach chart.
The fixed point uses the **sup norm of the velocity deviation** on the unit
interval. All displacements are primitives anchored at zero; on these pairs
the same norm controls the position deviation. -/
set_option linter.unusedSectionVars false

namespace SAQG.Sections.Gravity.GeodesicBVP

open Set MeasureTheory
open scoped Interval
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev UnitParam := Icc (0 : ℝ) 1
abbrev PathFn (E : Type) [NormedAddCommGroup E] := C(UnitParam, E)

def clamp (t : ℝ) : UnitParam := projIcc 0 1 zero_le_one t

theorem clamp_of_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : clamp t = ⟨t, ht⟩ :=
  projIcc_of_mem _ ht

def extend (f : PathFn E) (t : ℝ) : E := f (clamp t)

theorem extend_cont (f : PathFn E) : Continuous (extend f) :=
  f.continuous.comp (continuous_projIcc (h:=zero_le_one))

@[simp] theorem extend_apply (f : PathFn E) (t : UnitParam) : extend f t = f t := by
  simp [extend, clamp_of_mem _ t.property]

@[simp] theorem extend_sub (f g : PathFn E) (t : ℝ) :
    extend (f-g) t = extend f t-extend g t := rfl

def prim (f : ℝ → E) (t : ℝ) : E := ∫ s in (0:ℝ)..t, f s

theorem prim_deriv {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (prim f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem prim_cont {f : ℝ → E} (hf : Continuous f) : Continuous (prim f) :=
  continuous_iff_continuousAt.mpr (fun t => (prim_deriv hf t).continuousAt)

@[simp] theorem prim_zero (f : ℝ → E) : prim f 0 = 0 := by simp [prim]

theorem prim_sub {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    prim (fun s => f s-g s) t = prim f t - prim g t :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem prim_bound {f : ℝ → E} (t : UnitParam) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ s : UnitParam, ‖f s‖ ≤ R) : ‖prim f t‖ ≤ R := by
  calc
    ‖prim f t‖ ≤ R * |(t:ℝ)-0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
        rw [uIoc_of_le t.property.1] at hs
        exact hf ⟨s, hs.1.le, hs.2.trans t.property.2⟩
    _ ≤ R := by
      rw [sub_zero, abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_right hR t.property.2

theorem displacement_bound (f : PathFn E) (t : UnitParam) :
    ‖prim (extend f) t‖ ≤ ‖f‖ :=
  prim_bound t (norm_nonneg _) (fun s => by simpa using f.norm_coe_le_norm s)

theorem displacement_sub_bound (f g : PathFn E) (t : UnitParam) :
    ‖prim (extend f) t - prim (extend g) t‖ ≤ ‖f-g‖ := by
  rw [← prim_sub (extend_cont f) (extend_cont g)]
  exact displacement_bound (f-g) t

def center (f : PathFn E) : E := prim (prim (extend f)) 1

def greenVel (f : PathFn E) (t : ℝ) : E := prim (extend f) t - center f

def greenPos (f : PathFn E) (t : ℝ) : E := prim (greenVel f) t

theorem greenVel_deriv (f : PathFn E) (t : ℝ) :
    HasDerivAt (greenVel f) (extend f t) t :=
  (prim_deriv (extend_cont f) t).sub_const (center f)

theorem greenVel_cont (f : PathFn E) : Continuous (greenVel f) :=
  continuous_iff_continuousAt.mpr (fun t => (greenVel_deriv f t).continuousAt)

theorem greenPos_deriv (f : PathFn E) (t : ℝ) :
    HasDerivAt (greenPos f) (greenVel f t) t :=
  prim_deriv (greenVel_cont f) t

theorem greenPos_ends (f : PathFn E) :
    greenPos f 0 = 0 ∧ greenPos f 1 = 0 := by
  refine ⟨prim_zero _, ?_⟩
  unfold greenPos greenVel
  rw [prim_sub (prim_cont (extend_cont f)) continuous_const]
  simp [center, prim, intervalIntegral.integral_const]

def greenMap (f : PathFn E) : PathFn E :=
  ⟨fun t => greenVel f t, (greenVel_cont f).comp continuous_subtypeVal⟩

theorem greenVel_sub (f g : PathFn E) (t : ℝ) :
    greenVel (f-g) t = greenVel f t - greenVel g t := by
  have hp (s : ℝ) : prim (extend (f-g)) s = prim (extend f) s - prim (extend g) s :=
    prim_sub (extend_cont f) (extend_cont g) s
  have hc : center (f-g) = center f - center g := by
    unfold center
    have hf : prim (extend (f-g)) = fun s => prim (extend f) s - prim (extend g) s :=
      funext hp
    rw [hf]
    exact prim_sub (prim_cont (extend_cont f)) (prim_cont (extend_cont g)) 1
  simp only [greenVel, hp, hc]
  abel

@[simp] theorem greenMap_sub (f g : PathFn E) : greenMap (f-g) = greenMap f - greenMap g := by
  ext t
  exact greenVel_sub f g t

theorem greenMap_bound (f : PathFn E) : ‖greenMap f‖ ≤ 2*‖f‖ := by
  apply (ContinuousMap.norm_le (greenMap f) (by positivity)).2
  intro t
  change ‖prim (extend f) t-center f‖ ≤ _
  have hc : ‖center f‖ ≤ ‖f‖ :=
    prim_bound ⟨1, zero_le_one, le_rfl⟩ (norm_nonneg _) (displacement_bound f)
  calc
    _ ≤ ‖prim (extend f) t‖+‖center f‖ := norm_sub_le _ _
    _ ≤ ‖f‖+‖f‖ := add_le_add (displacement_bound f t) hc
    _ = 2*‖f‖ := (two_mul _).symm

end
end SAQG.Sections.Gravity.GeodesicBVP

namespace SAQG.Sections.Gravity.GeodesicBVP

open Set MeasureTheory
open scoped Interval
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev Connection (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] E

/-- Local coefficient control for the quadratic chart equation. Continuity is
global for the supplied extension; only the displayed tube bounds are used.
For a physical geodesic the caller must use the Christoffel field of its metric. -/
structure EdgeTube (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  start : E
  e : E
  Γ : E → Connection E
  cΓ : Continuous Γ
  a : ℝ
  r : ℝ
  K : ℝ
  L : ℝ
  a_nonneg : 0 ≤ a
  r_nonneg : 0 ≤ r
  K_nonneg : 0 ≤ K
  L_nonneg : 0 ≤ L
  edge_bound : ‖e‖ ≤ a
  gamma_bound : ∀ x, ‖x-start‖ ≤ a+r → ‖Γ x‖ ≤ K
  gamma_lipschitz : ∀ x y, ‖x-start‖ ≤ a+r → ‖y-start‖ ≤ a+r →
    ‖Γ x-Γ y‖ ≤ L*‖x-y‖
  maps_ball : 2*K*(a+r)^2 ≤ r
  contraction : 2*(L*(a+r)^2+2*K*(a+r)) < 1

def EdgeTube.pos (D : EdgeTube E) (v : PathFn E) (t : ℝ) :=
  straight D.start D.e t + prim (extend v) t

def EdgeTube.vel (D : EdgeTube E) (v : PathFn E) (t : ℝ) :=
  D.e + extend v t

def EdgeTube.force (D : EdgeTube E) (v : PathFn E) : PathFn E :=
  ⟨fun t => -(D.Γ (D.pos v t)) (D.vel v t) (D.vel v t), by
    have hp : Continuous (D.pos v) :=
      (continuous_const.add (continuous_id.smul continuous_const)).add
        (prim_cont (extend_cont v))
    have hv : Continuous (D.vel v) := continuous_const.add (extend_cont v)
    exact ((((D.cΓ.comp hp).clm_apply hv).clm_apply hv).neg).comp continuous_subtypeVal⟩

theorem EdgeTube.pos_bound (D : EdgeTube E) (v : PathFn E) (hv : ‖v‖ ≤ D.r)
    (t : UnitParam) : ‖D.pos v t - D.start‖ ≤ D.a + D.r := by
  have hp : D.pos v t - D.start = (t:ℝ) • D.e + prim (extend v) t := by
    unfold EdgeTube.pos straight
    abel
  rw [hp]
  apply (norm_add_le _ _).trans
  apply add_le_add _ ((displacement_bound v t).trans hv)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans D.edge_bound

theorem EdgeTube.vel_bound (D : EdgeTube E) (v : PathFn E) (hv : ‖v‖ ≤ D.r)
    (t : UnitParam) : ‖D.vel v t‖ ≤ D.a + D.r := by
  unfold EdgeTube.vel
  rw [extend_apply]
  exact (norm_add_le _ _).trans
    (add_le_add D.edge_bound ((v.norm_coe_le_norm t).trans hv))

theorem EdgeTube.pos_sub_bound (D : EdgeTube E) (v w : PathFn E) (t : UnitParam) :
    ‖D.pos v t-D.pos w t‖ ≤ ‖v-w‖ := by
  convert displacement_sub_bound v w t using 2
  unfold EdgeTube.pos
  abel

theorem EdgeTube.vel_sub_bound (D : EdgeTube E) (v w : PathFn E) (t : UnitParam) :
    ‖D.vel v t-D.vel w t‖ ≤ ‖v-w‖ := by
  have hv : D.vel v t-D.vel w t = (v-w) t := by
    calc
      _ = extend v t-extend w t := by unfold EdgeTube.vel; abel
      _ = (v-w) t := by rw [← extend_sub, extend_apply]
  rw [hv]
  exact (v-w).norm_coe_le_norm t

private theorem op_bound (Γ : Connection E) (v w : E) : ‖Γ v w‖ ≤ ‖Γ‖*‖v‖*‖w‖ :=
  ((Γ v).le_opNorm w).trans (mul_le_mul_of_nonneg_right (Γ.le_opNorm v) (norm_nonneg w))

private theorem clm_sub {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : E →L[ℝ] V) (x : E) : (f-g) x = f x-g x := rfl

private theorem quad_sub (Γ Δ : Connection E) (v w : E) :
    Γ v v-Δ w w = (Γ-Δ) v v+Δ (v-w) v+Δ w (v-w) := by
  rw [clm_sub, clm_sub, map_sub,
    clm_sub, map_sub]
  abel

theorem EdgeTube.force_bound (D : EdgeTube E) (v : PathFn E) (hv : ‖v‖ ≤ D.r) :
    ‖D.force v‖ ≤ D.K*(D.a+D.r)^2 := by
  apply (ContinuousMap.norm_le (D.force v) (by positivity [D.K_nonneg])).2
  intro t
  change ‖-(D.Γ (D.pos v t)) (D.vel v t) (D.vel v t)‖ ≤ _
  rw [norm_neg, pow_two, ← mul_assoc]
  exact (op_bound _ _ _).trans
    (mul_le_mul
      (mul_le_mul (D.gamma_bound _ (D.pos_bound v hv t)) (D.vel_bound v hv t)
        (norm_nonneg _) D.K_nonneg) (D.vel_bound v hv t)
      (norm_nonneg _) (mul_nonneg D.K_nonneg (add_nonneg D.a_nonneg D.r_nonneg)))

def EdgeTube.forceLip (D : EdgeTube E) : ℝ := D.L*(D.a+D.r)^2+2*D.K*(D.a+D.r)

theorem EdgeTube.forceLip_nonneg (D : EdgeTube E) : 0 ≤ D.forceLip := by
  unfold EdgeTube.forceLip
  positivity [D.L_nonneg, D.K_nonneg, D.a_nonneg, D.r_nonneg]

theorem EdgeTube.force_sub_bound (D : EdgeTube E) (v w : PathFn E) (hv : ‖v‖ ≤ D.r)
    (hw : ‖w‖ ≤ D.r) : ‖D.force v-D.force w‖ ≤ D.forceLip*‖v-w‖ := by
  apply (ContinuousMap.norm_le (D.force v-D.force w) (mul_nonneg D.forceLip_nonneg (norm_nonneg _))).2
  intro t
  let Γ := D.Γ (D.pos v t)
  let Δ := D.Γ (D.pos w t)
  let V := D.vel v t
  let W := D.vel w t
  let b := D.a+D.r
  let q := ‖v-w‖
  change ‖-Γ V V - -Δ W W‖ ≤ D.forceLip*q
  have hsign : -Γ V V - -Δ W W = -(Γ V V - Δ W W) := by abel
  rw [hsign, norm_neg, quad_sub]
  have hb : 0 ≤ b := add_nonneg D.a_nonneg D.r_nonneg
  have hq : 0 ≤ q := norm_nonneg _
  have hV : ‖V‖ ≤ b := D.vel_bound _ hv _
  have hW : ‖W‖ ≤ b := D.vel_bound _ hw _
  have hVW : ‖V-W‖ ≤ q := D.vel_sub_bound _ _ _
  have hΔ : ‖Δ‖ ≤ D.K := D.gamma_bound _ (D.pos_bound _ hw _)
  have hΓΔ : ‖Γ-Δ‖ ≤ D.L*q :=
    (D.gamma_lipschitz _ _ (D.pos_bound _ hv _) (D.pos_bound _ hw _)).trans
      (mul_le_mul_of_nonneg_left (D.pos_sub_bound _ _ _) D.L_nonneg)
  have h₁ : ‖(Γ-Δ) V V‖ ≤ (D.L*q)*b*b := (op_bound _ _ _).trans
    (mul_le_mul (mul_le_mul hΓΔ hV (norm_nonneg _) (mul_nonneg D.L_nonneg hq)) hV
      (norm_nonneg _) (mul_nonneg (mul_nonneg D.L_nonneg hq) hb))
  have h₂ : ‖Δ (V-W) V‖ ≤ D.K*q*b := (op_bound _ _ _).trans
    (mul_le_mul (mul_le_mul hΔ hVW (norm_nonneg _) D.K_nonneg) hV (norm_nonneg _)
      (mul_nonneg D.K_nonneg hq))
  have h₃ : ‖Δ W (V-W)‖ ≤ D.K*b*q := (op_bound _ _ _).trans
    (mul_le_mul (mul_le_mul hΔ hW (norm_nonneg _) D.K_nonneg) hVW (norm_nonneg _)
      (mul_nonneg D.K_nonneg hb))
  calc
    _ ≤ ‖(Γ-Δ) V V‖ + ‖Δ (V-W) V‖ + ‖Δ W (V-W)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (D.L*q)*b*b + D.K*q*b + D.K*b*q := add_le_add (add_le_add h₁ h₂) h₃
    _ = D.forceLip*q := by dsimp [EdgeTube.forceLip, b]; ring

def EdgeTube.Ball (D : EdgeTube E) := Metric.closedBall (0 : PathFn E) D.r

instance (D : EdgeTube E) : CompleteSpace D.Ball :=
  Metric.isClosed_closedBall.completeSpace_coe

instance (D : EdgeTube E) : Nonempty D.Ball :=
  ⟨0, by simpa [EdgeTube.Ball, Metric.mem_closedBall] using D.r_nonneg⟩

theorem EdgeTube.ball_iff (D : EdgeTube E) (v : PathFn E) : v∈D.Ball ↔ ‖v‖≤D.r := by
  simp [EdgeTube.Ball, Metric.mem_closedBall, dist_eq_norm]

def EdgeTube.iterate (D : EdgeTube E) (v : D.Ball) : D.Ball :=
  ⟨greenMap (D.force v), (D.ball_iff _).mpr <|
    (greenMap_bound _).trans <|
    (mul_le_mul_of_nonneg_left (D.force_bound _ ((D.ball_iff _).mp v.property))
      (by norm_num : (0:ℝ)≤2)).trans (by
        convert D.maps_ball using 1; ring)⟩

def EdgeTube.lipNN (D : EdgeTube E) : NNReal :=
  ⟨2*D.forceLip, mul_nonneg (by norm_num) D.forceLip_nonneg⟩

theorem EdgeTube.is_contraction (D : EdgeTube E) : ContractingWith D.lipNN D.iterate := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
  · exact D.contraction
  · intro v w
    change dist (greenMap (D.force v)) (greenMap (D.force w)) ≤
      (2*D.forceLip)*dist (v : PathFn E) (w : PathFn E)
    rw [dist_eq_norm, dist_eq_norm, ← greenMap_sub]
    exact (greenMap_bound _).trans
      ((mul_le_mul_of_nonneg_left (D.force_sub_bound _ _ ((D.ball_iff _).mp v.property)
        ((D.ball_iff _).mp w.property)) (by norm_num)).trans (by ring_nf; exact le_rfl))

def EdgeTube.fixed (D : EdgeTube E) : D.Ball :=
  D.is_contraction.fixedPoint D.iterate

theorem EdgeTube.fixed_eq (D : EdgeTube E) :
    greenMap (D.force D.fixed) = (D.fixed : PathFn E) :=
  congrArg Subtype.val D.is_contraction.fixedPoint_isFixedPt

end
end SAQG.Sections.Gravity.GeodesicBVP

namespace SAQG.Sections.Gravity.GeodesicBVP
open Set MeasureTheory
open scoped Interval
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem prim_congr_unit {f g : ℝ → E} (t : UnitParam)
    (h : ∀ s : UnitParam, f s = g s) : prim f t = prim g t := by
  unfold prim
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  exact h ⟨s, hs.1, hs.2.trans t.property.2⟩

theorem prim_from_deriv {u f : ℝ → E} (t : UnitParam)
    (cf : Continuous f) (df : ∀ s : UnitParam, HasDerivAt u (f s) s) :
    prim f t = u t-u 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (cf.intervalIntegrable _ _)
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  exact df ⟨s, hs.1, hs.2.trans t.property.2⟩

/-- Geodesic equation on the physical segment, with continuous real extensions
so endpoint derivatives are genuine. Uniqueness below compares restrictions
to the segment; the extensions themselves need not coincide off the segment. -/
structure EdgeTube.Solves (D : EdgeTube E) (δ v : ℝ → E) : Prop where
  cont_pos : Continuous δ
  cont_vel : Continuous v
  ends : δ 0=0 ∧ δ 1=0
  deriv : ∀ t : UnitParam, HasDerivAt δ (v t) t
  acceleration : ∀ t : UnitParam, HasDerivAt v
    (-(D.Γ (straight D.start D.e t+δ t)) (D.e+v t) (D.e+v t)) t
  speed : ∀ t : UnitParam, ‖v t‖ ≤ D.r

def EdgeTube.accel (D : EdgeTube E) : PathFn E := D.force D.fixed

def EdgeTube.deviation (D : EdgeTube E) : ℝ → E := greenPos D.accel

def EdgeTube.deviationVel (D : EdgeTube E) : ℝ → E := greenVel D.accel

theorem EdgeTube.vel_eq_fixed (D : EdgeTube E) (t : UnitParam) :
    D.deviationVel t = (D.fixed : PathFn E) t :=
  congrArg (fun f : PathFn E => f t) D.fixed_eq

theorem EdgeTube.pos_eq_fixed (D : EdgeTube E) (t : UnitParam) :
    D.deviation t = prim (extend D.fixed) t := by
  apply prim_congr_unit
  intro s
  rw [extend_apply]
  exact D.vel_eq_fixed s

theorem EdgeTube.solves (D : EdgeTube E) : D.Solves D.deviation D.deviationVel := by
  refine ⟨prim_cont (greenVel_cont _), greenVel_cont _, greenPos_ends _,
    fun t => greenPos_deriv _ _, ?_, ?_⟩
  · intro t
    have h := greenVel_deriv D.accel (t:ℝ)
    rw [show extend D.accel t = D.accel t from extend_apply _ t] at h
    rw [D.pos_eq_fixed t, D.vel_eq_fixed t,
      ← show extend (D.fixed : PathFn E) t = D.fixed.val t from extend_apply _ t]
    exact h
  · intro t
    rw [D.vel_eq_fixed t]
    exact ((D.fixed : PathFn E).norm_coe_le_norm t).trans ((D.ball_iff _).mp D.fixed.property)

/-- The centered Green velocity is the only velocity satisfying the acceleration
equation and the two endpoint conditions on its position primitive. -/
theorem green_inverse (f : PathFn E) {δ v : ℝ → E} (cv : Continuous v)
    (ends : δ 0=0 ∧ δ 1=0)
    (dδ : ∀ t : UnitParam, HasDerivAt δ (v t) t)
    (dv : ∀ t : UnitParam, HasDerivAt v (extend f t) t) (t : UnitParam) :
    greenVel f t = v t := by
  have hp (s : UnitParam) : prim (extend f) s = v s-v 0 :=
    prim_from_deriv s (extend_cont _) dv
  have h0 : prim v 1 = 0 := by
    have h := prim_from_deriv ⟨1, zero_le_one, le_rfl⟩ cv dδ
    simpa [ends.1, ends.2] using h
  have hC : center f = -(v 0) := by
    unfold center
    rw [prim_congr_unit ⟨1, zero_le_one, le_rfl⟩ (g := fun s => v s-v 0) hp,
      prim_sub cv continuous_const, h0]
    simp [prim, intervalIntegral.integral_const]
  rw [greenVel, hp, hC]
  abel

theorem EdgeTube.unique (D : EdgeTube E) {δ v : ℝ → E} (h : D.Solves δ v)
    (t : UnitParam) : δ t = D.deviation t ∧ v t = D.deviationVel t := by
  let w : PathFn E := ⟨fun t => v t, h.cont_vel.comp continuous_subtypeVal⟩
  have hw : w ∈ D.Ball := (D.ball_iff _).mpr
    ((ContinuousMap.norm_le w D.r_nonneg).mpr h.speed)
  let w' : D.Ball := ⟨w, hw⟩
  have hpos (s : UnitParam) : δ s = prim (extend w) s := by
    rw [prim_congr_unit s (g:=v) (fun p => extend_apply w p)]
    simpa [h.ends.1] using (prim_from_deriv s h.cont_vel h.deriv).symm
  have has (s : UnitParam) : HasDerivAt v (extend (D.force w) s) s := by
    rw [extend_apply]
    have h := h.acceleration s
    rw [hpos s, show v s = extend w s from (extend_apply w s).symm] at h
    exact h
  have hfix : Function.IsFixedPt D.iterate w' := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro s
    exact green_inverse (D.force w) h.cont_vel h.ends h.deriv has s
  have he : w' = D.fixed := D.is_contraction.fixedPoint_unique hfix
  have hw' : w = (D.fixed : PathFn E) := congrArg Subtype.val he
  refine ⟨?_, ?_⟩
  · rw [hpos t, D.pos_eq_fixed t, hw']
  · exact (congrArg (fun f : PathFn E => f t) hw').trans (D.vel_eq_fixed t).symm

theorem EdgeTube.exists_unique_on_interval (D : EdgeTube E) :
    ∃ δ v : ℝ → E, D.Solves δ v ∧
      ∀ δ' v' : ℝ → E, D.Solves δ' v' → ∀ t : UnitParam, δ' t = δ t ∧ v' t = v t :=
  ⟨_, _, D.solves, fun _ _ h => D.unique h⟩

def EdgeTube.metricEdge (D : EdgeTube E) (base : EdgeMetric E) (pert : E → EdgeMetric E)
    (hb : SymEdge base) (hp : ∀ x, SymEdge (pert x)) (cp : Continuous pert) : GeodesicEdge E where
  start := D.start
  e := D.e
  base := base
  pert := pert
  δ := D.deviation
  dδ := D.deviationVel
  hbase := hb
  hpert := hp
  cpert := cp
  cδ := D.solves.cont_pos
  cv := D.solves.cont_vel
  deriv := fun t ht => D.solves.deriv ⟨t, ht⟩
  ends := D.solves.ends

theorem EdgeTube.metricEdge_deviation (D : EdgeTube E) (base : EdgeMetric E)
    (pert : E → EdgeMetric E) (hb : SymEdge base) (hp : ∀ x, SymEdge (pert x))
    (cp : Continuous pert) (t : UnitParam) :
    let F := D.metricEdge base pert hb hp cp
    ‖F.dδ t‖ ≤ D.K*(D.a+D.r)^2 ∧ ‖F.δ t‖ ≤ D.K*(D.a+D.r)^2 := by
  let F := D.metricEdge base pert hb hp cp
  apply F.deviation_from_acceleration _ (by positivity [D.K_nonneg])
    (extend D.accel) (fun s _ => greenVel_deriv D.accel s) _ t t.property
  intro s hs
  let s' : UnitParam := ⟨s, hs⟩
  change ‖extend D.accel s'‖ ≤ _
  rw [extend_apply]
  exact (D.accel.norm_coe_le_norm s').trans
    (D.force_bound _ ((D.ball_iff _).mp D.fixed.property))

end
end SAQG.Sections.Gravity.GeodesicBVP

namespace SAQG.Sections.Gravity.GeodesicBVP
open Set
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A useful explicit uniform chart criterion: a coefficient tube of radius
`2a` and `8*L*a²+8*K*a<1` furnish an actual self-mapping ball of radius
`8*K*a²`. No solution-dependent smallness condition is used. -/
def shortTube (start e : E) (Γ : E → Connection E) (cΓ : Continuous Γ)
    (a K L : ℝ) (ha : 0≤a) (hK : 0≤K) (hL : 0≤L) (he : ‖e‖≤a)
    (hb : ∀ x, ‖x-start‖≤2*a → ‖Γ x‖≤K)
    (hLip : ∀ x y, ‖x-start‖≤2*a → ‖y-start‖≤2*a → ‖Γ x-Γ y‖≤L*‖x-y‖)
    (small : 8*L*a^2+8*K*a < 1) : EdgeTube E := by
  let r := 8*K*a^2
  have hr : 0≤r := by dsimp [r]; positivity
  have hr' : r≤a := by
    have hm : 8*K*a≤1 := by nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤8) hL) (sq_nonneg a)]
    dsimp [r]
    nlinarith [mul_le_mul_of_nonneg_right hm ha]
  have har : 0≤a+r := add_nonneg ha hr
  have har' : a+r≤2*a := by linarith
  have hs : (a+r)^2≤(2*a)^2 := by gcongr
  exact {
    start := start
    e := e
    Γ := Γ
    cΓ := cΓ
    a := a
    r := r
    K := K
    L := L
    a_nonneg := ha
    r_nonneg := hr
    K_nonneg := hK
    L_nonneg := hL
    edge_bound := he
    gamma_bound := fun x hx => hb x (hx.trans har')
    gamma_lipschitz := fun x y hx hy => hLip x y (hx.trans har') (hy.trans har')
    maps_ball := by
      calc
        2*K*(a+r)^2 ≤ 2*K*(2*a)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = r := by dsimp [r]; ring
    contraction := by
      calc
        2*(L*(a+r)^2+2*K*(a+r)) ≤ 2*(L*(2*a)^2+2*K*(2*a)) := by gcongr
        _ = 8*L*a^2+8*K*a := by ring
        _ < 1 := small }

/-- Feeding the constructed branch to the energy expansion; `κ` bounds
Christoffels after scaling and the metric perturbation along the small chart.
Here the positional term is obtained by a metric Lipschitz bound, not supplied
as an already-estimated energy remainder. -/
theorem EdgeTube.metricEdge_energy (D : EdgeTube E) (base : EdgeMetric E)
    (pert : E → EdgeMetric E) (hb : SymEdge base) (hp : ∀ x, SymEdge (pert x))
    (cp : Continuous pert) (κ M : ℝ) (hk : 0≤κ) (small : D.a*κ≤1)
    (hbase : ‖base‖≤M) (hacc : D.K*(D.a+D.r)^2≤D.a^2*κ)
    (hpert : ∀ x, ‖x-D.start‖≤D.a+D.r → ‖pert x‖≤D.a*κ)
    (hLip : ∀ x y, ‖x-D.start‖≤D.a+D.r → ‖y-D.start‖≤D.a+D.r →
      ‖pert x-pert y‖≤κ*‖x-y‖) :
    let F := D.metricEdge base pert hb hp cp
    |edgeEnergy (fun x => base+pert x) F.curve F.velocity -
      edgeEnergy (fun x => base+pert x) (straight D.start D.e) (fun _ => D.e)|
        ≤ (M+4)*D.a^4*κ^2 := by
  intro F
  have C (t : UnitParam) : ‖F.curve t-D.start‖ ≤ D.a+D.r := by
    have hf : F.curve t = D.pos D.fixed t := by
      change straight D.start D.e t+D.deviation t = _
      rw [D.pos_eq_fixed t]
      rfl
    rw [hf]
    exact D.pos_bound _ ((D.ball_iff _).mp D.fixed.property) t
  have S (t : UnitParam) : ‖straight D.start D.e t-D.start‖ ≤ D.a+D.r := by
    unfold straight
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans D.edge_bound).trans
      (le_add_of_nonneg_right D.r_nonneg)
  refine F.uniform_error D.a κ M D.a_nonneg hk small D.edge_bound hbase
    (fun t ht => (D.metricEdge_deviation base pert hb hp cp ⟨t, ht⟩).1.trans hacc)
    (fun t ht => hpert _ (C ⟨t, ht⟩)) ?_
  intro t ht
  have hd : ‖F.curve t - straight D.start D.e t‖≤D.a^2*κ := by
    change ‖straight D.start D.e t+F.δ t-straight D.start D.e t‖≤D.a^2*κ
    rw [add_sub_cancel_left]
    exact (D.metricEdge_deviation base pert hb hp cp ⟨t, ht⟩).2.trans hacc
  calc
    _ ≤ κ*‖F.curve t - straight D.start D.e t‖ := hLip _ _ (C ⟨t, ht⟩) (S ⟨t, ht⟩)
    _ ≤ κ*(D.a^2*κ) := mul_le_mul_of_nonneg_left hd hk
    _ = D.a^2*κ^2 := by ring

end
end SAQG.Sections.Gravity.GeodesicBVP
