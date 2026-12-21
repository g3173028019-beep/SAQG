import Gravity.GeodesicParamJet
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Postcomposition on compact parameter paths is Fréchet smooth when its
pointwise map is smooth. The estimate uses continuity of the entire derivative
over a uniform neighborhood of the compact path range; pointwise differentiation
alone would not suffice. -/
namespace SAQG.Sections.Gravity.GeodesicParamJet
open Set Filter ContinuousLinearMap GeodesicBVP
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def pathSuper (f : E → F) (hf : Continuous f) (u : PathFn E) : PathFn F :=
  (⟨f, hf⟩ : C(E,F)).comp u

def pathApplyL : PathFn (E →L[ℝ] F) →L[ℝ] PathFn E →L[ℝ] PathFn F :=
  pathApply_bilinear.toContinuousLinearMap

@[simp] theorem pathApplyL_apply (f : PathFn (E →L[ℝ] F)) (v : PathFn E)
    (t : UnitParam) : pathApplyL f v t = f t (v t) := rfl

theorem path_range_uniform (f : E → F) (hf : Continuous f) (u : PathFn E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (t : UnitParam) (y : E), ‖y-u t‖ < δ → ‖f y-f (u t)‖ ≤ ε := by
  have hs : IsCompact (range u) := isCompact_range u.continuous
  have hb := hs.uniformContinuousAt_of_continuousAt f
    (fun _ _ => hf.continuousAt) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.mp hb
  refine ⟨δ, hδ, fun t y hy => ?_⟩
  have hy' : dist (u t) y < δ := by rwa [dist_comm, dist_eq_norm]
  have hc := h hy' (mem_range_self t)
  change dist (f (u t)) (f y) < ε at hc
  rw [dist_comm, dist_eq_norm] at hc
  exact hc.le

theorem pathSuper_hasFDerivAt (f : E → F) (df : Differentiable ℝ f)
    (cf' : Continuous (fderiv ℝ f)) (u : PathFn E) :
    HasFDerivAt (pathSuper f df.continuous)
      (pathApplyL (pathSuper (fderiv ℝ f) cf' u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, HB⟩ := path_range_uniform (fderiv ℝ f) cf' u ε hε
  have Hn : ∀ᶠ h : PathFn E in 𝓝 0, ‖h‖ < δ := by
    have HH := Metric.ball_mem_nhds (0 : PathFn E) hδ
    change {h : PathFn E | ‖h‖ < δ} ∈ 𝓝 0
    simpa only [Metric.ball, dist_eq_norm, sub_zero] using HH
  filter_upwards [Hn] with h hh
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro t
  let z := u t
  let v := h t
  let G := fun y => f y-(fderiv ℝ f z) y
  let S := Metric.ball z δ
  have HV : ‖v‖ < δ := (h.norm_coe_le_norm t).trans_lt hh
  have hz : z ∈ S := Metric.mem_ball_self hδ
  have hzv : z+v ∈ S := by
    change dist (z+v) z < δ
    rw [dist_eq_norm, add_sub_cancel_left]
    exact HV
  have Hd (y : E) (_ : y ∈ S) :
      HasFDerivWithinAt G (fderiv ℝ f y - fderiv ℝ f z) S y :=
    ((df y).hasFDerivAt.sub (fderiv ℝ f z).hasFDerivAt).hasFDerivWithinAt
  have Hδ (y : E) (hy : y ∈ S) : ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ ε :=
    HB t y (by simpa only [Metric.mem_ball, dist_eq_norm, S, z] using hy)
  have H := (convex_ball z δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    Hd Hδ hz hzv
  change ‖f (z+v)-f z-(fderiv ℝ f z) v‖ ≤ ε * ‖h‖
  have H' : G (z+v)-G z = f (z+v)-f z-(fderiv ℝ f z) v := by
    dsimp only [G]
    rw [map_add]
    abel
  rw [← H']
  rw [add_sub_cancel_left] at H
  exact H.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm _) hε.le)

/-- Compact-path superposition preserves every finite smoothness order.
The analytic proof uses the operator-norm derivative, not just smoothness
after evaluation at individual times. -/
theorem pathSuper_contDiff (n : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (h : ContDiff ℝ n f), ContDiff ℝ n (pathSuper f h.continuous) := by
  induction n with
  | zero =>
    intro F _ _ f h
    exact contDiff_zero.mpr (ContinuousMap.continuous_postcomp ⟨f, h.continuous⟩)
  | succ n ih =>
    intro F _ _ f h
    have h' : ContDiff ℝ ((n : ℕ∞ω)+1) f := by
      simpa only [Nat.cast_succ] using h
    have H := contDiff_succ_iff_fderiv.mp h' 
    have df := H.1
    have cf := H.2.2
    have HH (u : PathFn E) := pathSuper_hasFDerivAt f df cf.continuous u
    have J : fderiv ℝ (pathSuper f h.continuous) =
        fun u => pathApplyL (pathSuper (fderiv ℝ f) cf.continuous u) :=
      funext fun u => (HH u).fderiv
    have Hcont : ContDiff ℝ (n : ℕ∞ω) (fderiv ℝ (pathSuper f h.continuous)) := by
      rw [J]
      have hLin : IsBoundedLinearMap ℝ
          (fun a : PathFn (E →L[ℝ] F) => (pathApplyL a : PathFn E →L[ℝ] PathFn F)) := by
        refine ⟨⟨?_, ?_⟩, ⟨1, zero_lt_one, ?_⟩⟩
        · exact fun a b => (pathApplyL (E:=E) (F:=F)).map_add a b
        · exact fun c a => (pathApplyL (E:=E) (F:=F)).map_smul c a
        · intro a
          rw [one_mul]
          apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
          intro u
          apply (ContinuousMap.norm_le_of_nonempty _).mpr
          intro t
          rw [pathApplyL_apply]
          exact ((a t).le_opNorm (u t)).trans
            (mul_le_mul (a.norm_coe_le_norm t) (u.norm_coe_le_norm t)
              (norm_nonneg _) (norm_nonneg _))
      exact hLin.contDiff.comp (ih (E →L[ℝ] F) (fderiv ℝ f) cf)
    have Hout : ContDiff ℝ ((n : ℕ∞ω)+1) (pathSuper f h.continuous) :=
      contDiff_succ_iff_fderiv.mpr
        ⟨fun u => (HH u).differentiableAt, fun hw => by norm_cast at hw, Hcont⟩
    simpa only [Nat.cast_succ] using Hout

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

def pathZip (u : PathFn P × PathFn E) : PathFn (P × E) :=
  ⟨fun t => (u.1 t, u.2 t), u.1.continuous.prodMk u.2.continuous⟩

def pathZipL : (PathFn P × PathFn E) →L[ℝ] PathFn (P × E) :=
  LinearMap.mkContinuous
    { toFun := pathZip
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun z => by
      rw [one_mul]
      apply (ContinuousMap.norm_le_of_nonempty _).mpr
      intro t
      change ‖(z.1 t,z.2 t)‖ ≤ ‖z‖
      rw [Prod.norm_def, Prod.norm_def]
      exact max_le_max (z.1.norm_coe_le_norm _) (z.2.norm_coe_le_norm _))

/-- Actual smoothness of the Green–Christoffel map for a jointly smooth
Christoffel field on the product chart. This is not restricted to affine
spatial coefficients. Only the endpoint controls and Christoffels must be
smooth; the proof does not assume differentiability of a path or fixed point. -/
theorem smooth_tube_update_contDiffAt (D : P → EdgeTube E) (Γ : P × E → Connection E)
    (n : ℕ) (q : P × PathFn E)
    (hstart : ContDiffAt ℝ n (fun p => (D p).start) q.1)
    (hedge : ContDiffAt ℝ n (fun p => (D p).e) q.1)
    (hΓ : ContDiff ℝ n Γ) (hdef : ∀ p x, (D p).Γ x = Γ (p,x)) :
    ContDiffAt ℝ n (fun a : P × PathFn E => greenMap ((D a.1).force a.2)) q := by
  let Q := P × PathFn E
  have hs : ContDiffAt ℝ n (fun a : Q => (D a.1).start) q :=
    hstart.comp q contDiffAt_fst
  have he : ContDiffAt ℝ n (fun a : Q => (D a.1).e) q :=
    hedge.comp q contDiffAt_fst
  have hX : ContDiffAt ℝ n (fun a : Q => positionPath (D a.1) a.2) q := by
    unfold positionPath
    exact (((pathConstL E).contDiff.contDiffAt.comp q hs).add
      (rampL.contDiff.contDiffAt.comp q he)).add
      (pathPrimL.contDiff.contDiffAt.comp q contDiffAt_snd)
  have hV : ContDiffAt ℝ n (fun a : Q => velocityPath (D a.1) a.2) q :=
    ((pathConstL E).contDiff.contDiffAt.comp q he).add contDiffAt_snd
  let J : Q → PathFn (Connection E) :=
    fun a => pathSuper Γ hΓ.continuous
      (pathZipL (pathConstL P a.1, positionPath (D a.1) a.2))
  have hZ : ContDiffAt ℝ n
      (fun a : Q => pathZipL (pathConstL P a.1, positionPath (D a.1) a.2)) q :=
    (pathZipL (P:=P) (E:=E)).contDiff.contDiffAt.comp q
      (((pathConstL P).contDiff.contDiffAt.comp q contDiffAt_fst).prodMk hX)
  have hJ : ContDiffAt ℝ n J q :=
    (pathSuper_contDiff n _ Γ hΓ).contDiffAt.comp q hZ
  have hJR := pathApply_bilinear.contDiff.contDiffAt.comp q (hJ.prodMk hV)
  have hJRR := pathApply_bilinear.contDiff.contDiffAt.comp q (hJR.prodMk hV)
  have hh := greenL.contDiff.contDiffAt.comp q hJRR.neg
  convert hh using 1
  funext a
  simp only [Function.comp_apply, greenL_apply]
  congr 1
  apply ContinuousMap.ext
  intro t
  change -((D a.1).Γ ((D a.1).pos a.2 t)) ((D a.1).vel a.2 t) ((D a.1).vel a.2 t) =
    -(Γ (a.1, positionPath (D a.1) a.2 t))
      (velocityPath (D a.1) a.2 t) (velocityPath (D a.1) a.2 t)
  rw [hdef, velocityPath_apply, positionPath_apply]

theorem smooth_tube_fixed_C3 (D : P → EdgeTube E) (Γ : P × E → Connection E)
    (p₀ : P) (r k : ℝ) (hk₀ : 0 ≤ k) (hk : k < 1)
    (hinside : ‖((D p₀).fixed : PathFn E)‖ < r)
    (hr : ∀ᶠ p in 𝓝 p₀, (D p).r = r)
    (hK : ∀ᶠ p in 𝓝 p₀, 2*(D p).forceLip ≤ k)
    (hstart : ContDiffAt ℝ 3 (fun p => (D p).start) p₀)
    (hedge : ContDiffAt ℝ 3 (fun p => (D p).e) p₀)
    (hΓ : ContDiff ℝ 3 Γ) (hdef : ∀ p x, (D p).Γ x = Γ (p,x)) :
    ContDiffAt ℝ 3 (fun p => ((D p).fixed : PathFn E)) p₀ :=
  tube_fixed_contDiffAt D p₀ 3 (by norm_num) r k hk₀ hk hinside hr hK <|
    smooth_tube_update_contDiffAt D Γ 3 _ hstart hedge hΓ hdef

/-- The physical segment and its actual affine velocity as a pair of paths.
On the unit interval the primitive and fixed velocity agree with the previously
proved real extensions of the solution. -/
theorem tube_paths_contDiffAt (D : P → EdgeTube E) (n : ℕ∞ω) (p₀ : P)
    (hs : ContDiffAt ℝ n (fun p => (D p).start) p₀)
    (he : ContDiffAt ℝ n (fun p => (D p).e) p₀)
    (hv : ContDiffAt ℝ n (fun p => ((D p).fixed : PathFn E)) p₀) :
    ContDiffAt ℝ n (fun p => (positionPath (D p) (D p).fixed,
      velocityPath (D p) (D p).fixed)) p₀ := by
  unfold positionPath velocityPath
  exact ((((pathConstL E).contDiff.contDiffAt.comp p₀ hs).add
    (rampL.contDiff.contDiffAt.comp p₀ he)).add
    (pathPrimL.contDiff.contDiffAt.comp p₀ hv)).prodMk
    (((pathConstL E).contDiff.contDiffAt.comp p₀ he).add hv)

def chartSignedEnergy (D : P → EdgeTube E) (g : P × E → EdgeMetric E) (p : P) : ℝ :=
  edgeEnergy (fun x => g (p,x))
    (fun t => straight (D p).start (D p).e t+(D p).deviation t)
    (fun t => (D p).e+(D p).deviationVel t)

theorem chartSignedEnergy_contDiffAt (D : P → EdgeTube E) (g : P × E → EdgeMetric E)
    (n : ℕ) (p₀ : P) (hg : ContDiff ℝ n g)
    (hs : ContDiffAt ℝ n (fun p => (D p).start) p₀)
    (he : ContDiffAt ℝ n (fun p => (D p).e) p₀)
    (hv : ContDiffAt ℝ n (fun p => ((D p).fixed : PathFn E)) p₀) :
    ContDiffAt ℝ n (chartSignedEnergy D g) p₀ := by
  have h := tube_paths_contDiffAt D n p₀ hs he hv
  have hX : ContDiffAt ℝ n (fun p => positionPath (D p) (D p).fixed) p₀ :=
    contDiffAt_fst.comp p₀ h
  have hV : ContDiffAt ℝ n (fun p => velocityPath (D p) (D p).fixed) p₀ :=
    contDiffAt_snd.comp p₀ h
  let J : P → PathFn (EdgeMetric E) := fun p =>
    pathSuper g hg.continuous (pathZipL (pathConstL P p, positionPath (D p) (D p).fixed))
  have hZ : ContDiffAt ℝ n
      (fun p => pathZipL (pathConstL P p, positionPath (D p) (D p).fixed)) p₀ :=
    (pathZipL (P:=P) (E:=E)).contDiff.contDiffAt.comp p₀ ((pathConstL P).contDiff.contDiffAt.prodMk hX)
  have hJ : ContDiffAt ℝ n J p₀ := (pathSuper_contDiff n _ g hg).contDiffAt.comp p₀ hZ
  have hJV := pathApply_bilinear.contDiff.contDiffAt.comp p₀ (hJ.prodMk hV)
  have hJVV := pathApply_bilinear.contDiff.contDiffAt.comp p₀ (hJV.prodMk hV)
  let I : PathFn ℝ →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ (⟨1, zero_le_one, le_rfl⟩ : UnitParam)).comp pathPrimL
  have hEnergy := I.contDiff.contDiffAt.comp p₀ hJVV
  convert hEnergy using 1
  funext p
  unfold chartSignedEnergy edgeEnergy
  apply prim_congr_unit ⟨1, zero_le_one, le_rfl⟩
  intro t
  rw [extend_apply]
  change g (p, straight (D p).start (D p).e t+(D p).deviation t)
    ((D p).e+(D p).deviationVel t) ((D p).e+(D p).deviationVel t) =
     g (p, positionPath (D p) (D p).fixed t)
       (velocityPath (D p) (D p).fixed t) (velocityPath (D p) (D p).fixed t)
  rw [positionPath_apply, velocityPath_apply, (D p).pos_eq_fixed t,
    (D p).vel_eq_fixed t, EdgeTube.pos, EdgeTube.vel, extend_apply]

end
end SAQG.Sections.Gravity.GeodesicParamJet
