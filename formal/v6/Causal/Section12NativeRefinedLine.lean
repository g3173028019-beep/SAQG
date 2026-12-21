import Causal.Section12SecantRefinement
/-! Universal mesh convergence of the actual finite off-axis Hessian
Schur intervals in the single physical neighborhood of the cut p=2. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12 Filter Set
open scoped Topology Interval
noncomputable section
set_option maxHeartbeats 950000

def geometryC (c : ℝ) := 16*√referenceCellVolumeSquare/(9*c)
def lineRate (h b p : ℝ) := measuredRate p (h+b*p) b
def srcRawStep (h b c : ℝ) (a : RegisteredOpenHinge→ℝ) (x y : ℝ) :=
  if x=y then 0 else -1/(x*y*srcTiltedMixed (lateralLineRegistration x y h b) c a)

theorem secant_diag (h b p : ℝ) : tiltNormalizedSecant ((p,p),(h,b))=lineRate h b p := by
  unfold tiltNormalizedSecant lineRate measuredRate
  have E := actual_zero_width_lengths p (h+b*p) b
  rw [add_sub_cancel_right] at E
  dsimp only
  rw [add_sub_cancel_right,E,pow_two]

theorem secant_continuous_near : ∀ᶠ q : TiltArgs in 𝓝 tOrigin, ContinuousAt tiltNormalizedSecant q := by
  let L:=fun q : TiltArgs=>measuredStarL q.1.1 q.1.2 q.2.1 q.2.2
  let E:=fun q=>(L q).E; let U:=fun q=>(L q).U; let V:=fun q=>(L q).V
  let H:=fun q : TiltArgs=>q.2.1
  have ce : Continuous E := (((lineLength_continuous .E₁).add (lineLength_continuous .E₂)).add (lineLength_continuous .E₃)).div_const 3
  have cu : Continuous U := lineLength_continuous .U
  have cv : Continuous V := lineLength_continuous .V
  have ch : Continuous H := continuous_fst.comp continuous_snd
  have X : Continuous (fun q : TiltArgs=>q.1.1) := continuous_fst.comp continuous_fst
  have Y : Continuous (fun q : TiltArgs=>q.1.2) := continuous_snd.comp continuous_fst
  have dh := ch.continuousAt (x:=tOrigin)
  have H₀ : H tOrigin=0 := rfl
  have m := (continuousAt_const.sub dh).eventually_ne (y:=0) (by rw [H₀];norm_num : (1:ℝ)-H tOrigin≠0)
  have p := (continuousAt_const.add dh).eventually_ne (y:=0) (by rw [H₀];norm_num : (1:ℝ)+H tOrigin≠0)
  have x := X.continuousAt.eventually_ne (show tOrigin.1.1≠0 by norm_num [tOrigin])
  have y := Y.continuousAt.eventually_ne (show tOrigin.1.2≠0 by norm_num [tOrigin])
  filter_upwards [tOrigin_uniform_positivity,m,p,x,y] with q z m p x y
  have M := ((show ContinuousAt (fun _ : TiltArgs=>(1:ℝ)) q from continuousAt_const).sub (ch.continuousAt (x:=q)))
  have P := ((show ContinuousAt (fun _ : TiltArgs=>(1:ℝ)) q from continuousAt_const).add (ch.continuousAt (x:=q)))
  have A := (((P.pow 2).mul cu.continuousAt).div M m).add (((M.pow 2).mul cv.continuousAt).div P p)
  have B := ce.continuousAt.add ((ch.continuousAt.mul cu.continuousAt).div M m)
  have C := ce.continuousAt.sub ((ch.continuousAt.mul cv.continuousAt).div P p)
  exact (((((show ContinuousAt (fun _ : TiltArgs=>(2:ℝ)) q from continuousAt_const).mul ce.continuousAt).add (A.div_const 2)).div (B.mul C)
    (mul_ne_zero z.2.2.2.1 z.2.2.2.2)).div (X.continuousAt.mul Y.continuousAt) (mul_ne_zero x y))

theorem actual_native_line_mesh (c : ℝ) (hc : 0<c) (a : RegisteredOpenHinge→ℝ) :
  ∃ ρ : ℝ,0<ρ ∧ ∀ x y h b : ℝ, x≤y → |x-2|<ρ → |y-2|<ρ → |h|<ρ → |b|<ρ →
    ∀ ε : ℝ,0<ε→∃ δ : ℝ,0<δ ∧ ∀ p : TimePartition x y,p.fine δ →
      |finiteSum (srcRawStep h b c a) p-(∫ u in x..y, geometryC c*lineRate h b u)|<ε := by
  obtain ⟨ρ,pos,N⟩:=Metric.mem_nhds_iff.mp ((native_schur_uniform_thin c hc a).and secant_continuous_near)
  refine ⟨ρ,pos,?_⟩
  intro x y h b xy X Y H B
  have I (u : ℝ) (z : u∈Icc x y) : |u-2|<ρ := by
    exact abs_lt.mpr ⟨by linarith only [(abs_lt.mp X).1,z.1],by linarith only [(abs_lt.mp Y).2,z.2]⟩
  have F (q : ℝ×ℝ) (u : q.1∈Icc x y) (v : q.2∈Icc x y) :
      ((q,(h,b)):TiltArgs)∈Metric.ball tOrigin ρ := by
    change dist (q,(h,b)) ((2,2),(0,0))<ρ
    simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff,sub_zero];exact ⟨⟨I _ u,I _ v⟩,H,B⟩
  let G := fun q : ℝ×ℝ=>geometryC c*tiltNormalizedSecant (q,(h,b))
  have fold : ∀ u∈Icc x y,∀ v∈Icc x y,u≤v→srcRawStep h b c a u v=(v-u)*G (u,v) := by
    intro u i v j k
    by_cases p : u=v
    · subst v;simp [srcRawStep]
    · have K := (N (F (u,v) i j)).1 (lt_of_le_of_ne k p)
      unfold srcRawStep;rw [if_neg p];change -1/(u*v*srcTiltedMixed (tReg ((u,v),(h,b))) c a)=_
      rw [K];dsimp [G,geometryC];ring
  have cont : ContinuousOn G (Icc x y ×ˢ Icc x y) := by
    intro uv M
    have P := (N (F uv M.1 M.2)).2
    have f : Continuous (fun q : ℝ×ℝ=>(q,(h,b))) := continuous_id.prodMk continuous_const
    have f' : Tendsto (fun q : ℝ×ℝ=>(q,(h,b))) (𝓝 uv) (𝓝 (uv,(h,b))) := f.continuousAt
    have g : Tendsto tiltNormalizedSecant (𝓝 (uv,(h,b))) (𝓝 (tiltNormalizedSecant (uv,(h,b)))) := P
    have g' := g.comp f'
    exact (((show ContinuousAt (fun _ : ℝ×ℝ=>geometryC c) uv from continuousAt_const).mul (show ContinuousAt (fun q : ℝ×ℝ=>tiltNormalizedSecant (q,(h,b))) uv from g'))).continuousWithinAt
  intro ε e
  have A := arbitrary_mesh_secant_integral xy G (srcRawStep h b c a) cont fold ε e
  simpa only [G,secant_diag] using A

#print axioms secant_diag
#print axioms secant_continuous_near
#print axioms actual_native_line_mesh
end
end SAQG.Causal.FacetTransport
