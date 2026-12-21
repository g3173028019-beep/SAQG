import Gravity.QuietAnalyticMeridian
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic

/-! Original §9 lines 2695–2705. The initial velocity problem has one
quadratic Gram row and independent completed linear rows. From the
inverse of the genuine differential it has an exact local analytic
nonlinear solution without dividing by a candidate null control norm.
This supplies Cauchy data, not a CK evolution. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Filter Set
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialInitialVelocity
open SAQG.Sections.Gravity.QuietAnalyticMeridian

def velocityDisc (a b c : ℝ) : ℝ := b^2-4*a*c
def stableVelocityRoot (a b c : ℝ) : ℝ := -2*c/(b+Real.sqrt (velocityDisc a b c))

theorem original_velocity_quadratic_root (a b c : ℝ) (hb : 0<b)
    (hd : 0<velocityDisc a b c) :
    let r := stableVelocityRoot a b c
    a*r^2+b*r+c=0 ∧ b+2*a*r=Real.sqrt (velocityDisc a b c) := by
  dsimp only
  let d := Real.sqrt (velocityDisc a b c)
  have hs : d^2=velocityDisc a b c := Real.sq_sqrt hd.le
  have hn : b+d≠0 := (add_pos_of_pos_of_nonneg hb (Real.sqrt_nonneg _)).ne'
  constructor
  · change a*(-2*c/(b+d))^2+b*(-2*c/(b+d))+c=0
    have h : a*(-2*c/(b+d))^2+b*(-2*c/(b+d))+c=
        c*(d^2-(b^2-4*a*c))/(b+d)^2 := by field_simp [hn]; ring
    rw [h,hs,velocityDisc,sub_self,mul_zero,zero_div]
  · change b+2*a*(-2*c/(b+d))=d
    have h : b+2*a*(-2*c/(b+d))=
        d+((b^2-4*a*c)-d^2)/(b+d) := by field_simp [hn]; ring
    rw [h,hs,velocityDisc,sub_self,zero_div,add_zero]

theorem original_velocity_root_unique_positive_slope (a b c : ℝ) (hb : 0<b)
    (hd : 0<velocityDisc a b c) (r : ℝ) (hroot : a*r^2+b*r+c=0)
    (hslope : 0<b+2*a*r) :
    r=stableVelocityRoot a b c := by
  let w := stableVelocityRoot a b c
  have hw : a*w^2+b*w+c=0 ∧ b+2*a*w=Real.sqrt (velocityDisc a b c) :=
    original_velocity_quadratic_root a b c hb hd
  have hwPos : 0<b+2*a*w := by rw [hw.2]; exact Real.sqrt_pos.mpr hd
  have hp : 0<a*(r+w)+b := by nlinarith only [hslope,hwPos]
  have h : (r-w)*(a*(r+w)+b)=0 := by
    calc
      _ = (a*r^2+b*r+c)-(a*w^2+b*w+c) := by ring
      _ = 0 := by rw [hroot,hw.1,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp.ne')

theorem original_velocity_quadratic_root_analytic {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X}
    {a b c : X→ℝ} (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hc : AnalyticAt ℝ c p)
    (hb0 : 0<b p) (hd0 : 0<velocityDisc (a p) (b p) (c p)) :
    AnalyticAt ℝ (fun q=>stableVelocityRoot (a q) (b q) (c q)) p := by
  let d (q : X) := velocityDisc (a q) (b q) (c q)
  have hd : AnalyticAt ℝ d p := by
    exact (hb.pow 2).sub (((analyticAt_const : AnalyticAt ℝ (fun _ : X=>(4:ℝ)) p).mul ha).mul hc)
  have hs := (positive_sqrt_analytic (d p) hd0).comp hd
  have ht : AnalyticAt ℝ (fun q=>b q+Real.sqrt (d q)) p := hb.add hs
  have hn : b p+Real.sqrt (d p)≠0 := (add_pos_of_pos_of_nonneg hb0 (Real.sqrt_nonneg _)).ne'
  have hnume : AnalyticAt ℝ (fun q=>(-2:ℝ)*c q) p := analyticAt_const.mul hc
  exact hnume.div ht hn

section LinearRows
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One component of D is the first variation of the norm row; its
second component contains all fixed linear and completion readings. -/
def velocityControl (D : E≃L[ℝ]ℝ×F) : E := D.symm (1,0)

/-- The named completed D really is the differential of the nonlinear
launch map when its first row is the source Gram linearization. -/
theorem original_actual_launch_readout_differential (G : E→L[ℝ]E→L[ℝ]ℝ)
    (D : E≃L[ℝ]ℝ×F) (v₀ : E)
    (hFirst : ∀ w, (D w).1=G v₀ w+G w v₀) :
    HasFDerivAt (fun v=> (G v v,(D v).2)) (D : E→L[ℝ]ℝ×F) v₀ := by
  let J : E→L[ℝ]F := (ContinuousLinearMap.snd ℝ ℝ F).comp (D : E→L[ℝ]ℝ×F)
  have hG := G.hasFDerivAt (x:=v₀)
  have hId := hasFDerivAt_id (𝕜:=ℝ) v₀
  have hNorm := hG.clm_apply hId
  have hFull := hNorm.prodMk (J.hasFDerivAt (x:=v₀))
  have hLin :
      (((G v₀).comp (ContinuousLinearMap.id ℝ E)+G.flip v₀).prod J)=
        (D : E→L[ℝ]ℝ×F) := by
    ext1 w
    apply Prod.ext
    · exact (hFirst w).symm
    · rfl
  simp only [id_eq] at hFull
  rw [hLin] at hFull
  exact hFull

def velocityAtLinearReadings (D : E≃L[ℝ]ℝ×F) (v₀ : E) (r : F) : E :=
  v₀+D.symm (0,r-(D v₀).2)

def actualCompatibleVelocity (G : E→L[ℝ]E→L[ℝ]ℝ) (D : E≃L[ℝ]ℝ×F)
    (v₀ : E) (r : F) (gss : ℝ) : E :=
  let v := velocityAtLinearReadings D v₀ r
  let u := velocityControl D
  v+stableVelocityRoot (G u u) (G v u+G u v) (G v v-gss) • u

theorem original_actual_compatible_velocity_reads_both
    (G : E→L[ℝ]E→L[ℝ]ℝ) (D : E≃L[ℝ]ℝ×F) (v₀ : E) (r : F) (gss : ℝ)
    (hb : let v := velocityAtLinearReadings D v₀ r; let u := velocityControl D
      0<G v u+G u v)
    (hd : let v := velocityAtLinearReadings D v₀ r; let u := velocityControl D
      0<velocityDisc (G u u) (G v u+G u v) (G v v-gss)) :
    let V := actualCompatibleVelocity G D v₀ r gss
    (D V).2=r ∧ G V V=gss := by
  dsimp only
  let v := velocityAtLinearReadings D v₀ r
  let u := velocityControl D
  let t := stableVelocityRoot (G u u) (G v u+G u v) (G v v-gss)
  have hu : D u=(1,0) := D.apply_symm_apply (1,0)
  have hv : (D v).2=r := by
    unfold v velocityAtLinearReadings
    rw [map_add,D.apply_symm_apply]
    change (D v₀).2+(r-(D v₀).2)=r
    abel
  have hV : actualCompatibleVelocity G D v₀ r gss=v+t • u := rfl
  rw [hV]
  constructor
  · rw [map_add,map_smul,hu]
    change (D v).2+t • (0:F)=r
    rw [smul_zero,add_zero,hv]
  · have hq : G u u*t^2+(G v u+G u v)*t+(G v v-gss)=0 :=
      (original_velocity_quadratic_root _ _ _ hb hd).1
    calc
      _ = gss+(G u u*t^2+(G v u+G u v)*t+(G v v-gss)) := by
        simp only [map_add,map_smul,add_apply,smul_apply,
          smul_eq_mul]
        ring
      _ = _ := by rw [hq,add_zero]

theorem original_actual_reference_velocity_returns
    (G : E→L[ℝ]E→L[ℝ]ℝ) (D : E≃L[ℝ]ℝ×F) (v₀ : E)
    (hFirst : ∀ w, (D w).1=G v₀ w+G w v₀) :
    let u := velocityControl D
    G v₀ u+G u v₀=1 ∧
    actualCompatibleVelocity G D v₀ (D v₀).2 (G v₀ v₀)=v₀ := by
  dsimp only
  let u := velocityControl D
  have hu : D u=(1,0) := D.apply_symm_apply (1,0)
  have hb : G v₀ u+G u v₀=1 := by rw [←hFirst,hu]
  have hv : velocityAtLinearReadings D v₀ (D v₀).2=v₀ := by
    unfold velocityAtLinearReadings
    rw [sub_self]
    change v₀+D.symm 0=v₀
    rw [map_zero,add_zero]
  refine ⟨hb,?_⟩
  unfold actualCompatibleVelocity
  rw [hv]
  change v₀+stableVelocityRoot (G u u) (G v₀ u+G u v₀) (G v₀ v₀-G v₀ v₀) • u=v₀
  rw [hb,sub_self]
  simp [stableVelocityRoot]

private theorem analytic_clm_eval
    {X L M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {p : X}
    {A : X→L→L[ℝ]M} {x : X→L}
    (hA : AnalyticAt ℝ A p) (hx : AnalyticAt ℝ x p) :
    AnalyticAt ℝ (fun q=>A q (x q)) p := by
  have hb : AnalyticAt ℝ (fun z:(L→L[ℝ]M)×L=>z.1 z.2) (A p,x p) :=
    (isBoundedBilinearMap_apply (𝕜:=ℝ) (E:=L) (F:=M)).toContinuousLinearMap.analyticAt_bilinear _
  exact AnalyticAt.comp (f:=fun q=>(A q,x q)) hb (hA.prod hx)

/-- Both the coefficients and the prescribed readings may depend on
the preceding analytic stage. The checked matrix inverse gives the
analytic L-inverse input; the nonlinear norm is not among assumptions. -/
theorem original_actual_compatible_velocity_family_analytic
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X}
    (G : X→E→L[ℝ]E→L[ℝ]ℝ) (D : X→(E≃L[ℝ] ℝ×F))
    (v₀ : X→E) (r : X→F) (gss : X→ℝ)
    (hG : AnalyticAt ℝ G p)
    (hD : AnalyticAt ℝ (fun q=>(D q : E→L[ℝ]ℝ×F)) p)
    (hDinv : AnalyticAt ℝ (fun q=>((D q).symm : (ℝ×F)→L[ℝ]E)) p)
    (hv₀ : AnalyticAt ℝ v₀ p) (hr : AnalyticAt ℝ r p) (hgss : AnalyticAt ℝ gss p)
    (hAt : r p=(D p (v₀ p)).2 ∧ gss p=G p (v₀ p) (v₀ p))
    (hFirst : ∀ w, (D p w).1=G p (v₀ p) w+G p w (v₀ p)) :
    AnalyticAt ℝ (fun q=>actualCompatibleVelocity (G q) (D q) (v₀ q) (r q) (gss q)) p ∧
    (∀ᶠ q in 𝓝 p,
      let V := actualCompatibleVelocity (G q) (D q) (v₀ q) (r q) (gss q)
      (D q V).2=r q ∧ G q V V=gss q) := by
  let v (q : X) := velocityAtLinearReadings (D q) (v₀ q) (r q)
  let u (q : X) := velocityControl (D q)
  let a (q : X) := G q (u q) (u q)
  let b (q : X) := G q (v q) (u q)+G q (u q) (v q)
  let c (q : X) := G q (v q) (v q)-gss q
  have hu : AnalyticAt ℝ u p := by
    change AnalyticAt ℝ (fun q=>((D q).symm : (ℝ×F)→L[ℝ]E) (1,0)) p
    exact analytic_clm_eval hDinv (analyticAt_const : AnalyticAt ℝ (fun _ : X=>((1:ℝ),(0:F))) p)
  have hv : AnalyticAt ℝ v p := by
    let f (q : X) := (D q (v₀ q)).2
    have hL : AnalyticAt ℝ f p := analyticAt_snd.comp (analytic_clm_eval hD hv₀)
    exact hv₀.add (analytic_clm_eval hDinv ((analyticAt_const : AnalyticAt ℝ (fun _ : X=>(0:ℝ)) p).prod (hr.sub hL)))
  have ha : AnalyticAt ℝ a p := analytic_clm_eval (analytic_clm_eval hG hu) hu
  have hb : AnalyticAt ℝ b p := (analytic_clm_eval (analytic_clm_eval hG hv) hu).add (analytic_clm_eval (analytic_clm_eval hG hu) hv)
  have hc : AnalyticAt ℝ c p := (analytic_clm_eval (analytic_clm_eval hG hv) hv).sub hgss
  have hvRef : v p=v₀ p := by
    change v₀ p+(D p).symm (0,r p-(D p (v₀ p)).2)=v₀ p
    rw [hAt.1,sub_self]
    change v₀ p+(D p).symm 0=v₀ p
    rw [map_zero,add_zero]
  have hbRef : b p=1 := by
    change G p (v p) (u p)+G p (u p) (v p)=1
    rw [hvRef,←hFirst]
    exact congrArg Prod.fst ((D p).apply_symm_apply (1,0))
  have hcRef : c p=0 := by
    change G p (v p) (v p)-gss p=0
    rw [hvRef,hAt.2,sub_self]
  have hbPos : 0<b p := by rw [hbRef]; norm_num
  have hdPos : 0<velocityDisc (a p) (b p) (c p) := by rw [hbRef,hcRef]; norm_num [velocityDisc]
  have hDsc : AnalyticAt ℝ (fun q=>velocityDisc (a q) (b q) (c q)) p :=
    (hb.pow 2).sub (((analyticAt_const : AnalyticAt ℝ (fun _ : X=>(4:ℝ)) p).mul ha).mul hc)
  have hroot := original_velocity_quadratic_root_analytic ha hb hc hbPos hdPos
  refine ⟨hv.add (hroot.smul hu),?_⟩
  have hbN := hb.continuousAt.eventually (Ioi_mem_nhds hbPos)
  have hdN := hDsc.continuousAt.eventually (Ioi_mem_nhds hdPos)
  filter_upwards [hbN,hdN] with q hqb hqd
  exact original_actual_compatible_velocity_reads_both (G q) (D q) (v₀ q) (r q) (gss q) hqb hqd

end LinearRows

#print axioms original_velocity_quadratic_root
#print axioms original_velocity_root_unique_positive_slope
#print axioms original_velocity_quadratic_root_analytic
#print axioms original_actual_compatible_velocity_reads_both
#print axioms original_actual_reference_velocity_returns
#print axioms original_actual_launch_readout_differential
#print axioms original_actual_compatible_velocity_family_analytic
end SAQG.Sections.Gravity.MaterialInitialVelocity
