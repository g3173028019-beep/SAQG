import Causal.Section12RealObstruction
/-! Compare the four actual limiting endpoint integrals, with the offsets of
both tilted straight lines fixed by their common moving intermediate point. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12 Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section
set_option maxHeartbeats 550000

private theorem slice_integrable (f : ℝ×ℝ→ℝ) (C : ContDiffAt ℝ 1 f (0,0)) :
    ∃ η : ℝ,0<η ∧ ∀ δ : ℝ,0≤δ→δ<η→IntervalIntegrable (fun s=>f (δ,s)) volume 0 δ := by
  obtain ⟨η,p,F⟩:=Metric.mem_nhds_iff.mp (C.eventually (by norm_num))
  refine ⟨η,p,?_⟩
  intro δ d e
  apply ContinuousOn.intervalIntegrable_of_Icc d
  intro s w
  have m : (δ,s)∈Metric.ball (0,0) η := by
    change dist (δ,s) (0,0)<η;rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simpa [abs_of_nonneg d,abs_of_nonneg w.1,max_eq_left w.2] using e
  have S : ContDiffAt ℝ 1 f (δ,s) := F m
  have T : ContinuousAt f (δ,s) := S.continuousAt
  have U : ContinuousAt (fun s : ℝ=>(δ,s)) s := (continuous_const.prodMk continuous_id).continuousAt
  exact (T.comp U).continuousWithinAt

def physicalLineInt (c h b p q : ℝ) := ∫ t in p..q,geometryC c*lineRate h b t

theorem actual_endpoint_difference (p b c : ℝ) (a : rateOK p 0 b)
    (n : rateOK p 0 (-b)) (d : rateOK p 0 0) :
    ∃ η : ℝ,0<η ∧ ∀ δ : ℝ,0≤δ→δ<η →
      (physicalLineInt c (-p*b) b p (p+δ)+physicalLineInt c ((p+2*δ)*b) (-b) (p+δ) (p+2*δ))-
      (physicalLineInt c 0 0 p (p+δ)+physicalLineInt c 0 0 (p+δ) (p+2*δ)) =
      geometryC c*(∫ s in (0:ℝ)..δ,legDensity p b (δ,s)) := by
  obtain ⟨f,g,j,k⟩:=actual_leg_components p b a n d
  obtain ⟨e,E,F⟩:=slice_integrable _ f
  obtain ⟨m,M,G⟩:=slice_integrable _ g
  obtain ⟨u,U,J⟩:=slice_integrable _ j
  obtain ⟨v,V,K⟩:=slice_integrable _ k
  refine ⟨min (min e m) (min u v),lt_min (lt_min E M) (lt_min U V),?_⟩
  intro δ q t
  rcases lt_min_iff.mp t with ⟨s,t⟩
  rcases lt_min_iff.mp s with ⟨s₁,s₂⟩;rcases lt_min_iff.mp t with ⟨t₁,t₂⟩
  let f:=fun s=>measuredRate (p+s) (b*s) b
  let g:=fun s=>measuredRate (p+δ+s) (b*(δ-s)) (-b)
  let j:=fun s=>measuredRate (p+s) 0 0
  let k:=fun s=>measuredRate (p+δ+s) 0 0
  have fi : IntervalIntegrable f volume 0 δ := F δ q s₁
  have gi : IntervalIntegrable g volume 0 δ := G δ q s₂
  have ji : IntervalIntegrable j volume 0 δ := J δ q t₁
  have ki : IntervalIntegrable k volume 0 δ := K δ q t₂
  have left (h b P : ℝ) : physicalLineInt c h b P (P+δ)=geometryC c*(∫ s in (0:ℝ)..δ,lineRate h b (P+s)) := by
    unfold physicalLineInt
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_left,add_zero]
  have E : p+2*δ=p+δ+δ := by ring
  have gL (s : ℝ) : lineRate (-p*b) b (p+s)=f s := by
    change measuredRate _ _ _=measuredRate _ _ _;congr 1;ring
  have gR (s : ℝ) : lineRate ((p+2*δ)*b) (-b) (p+δ+s)=g s := by
    change measuredRate _ _ _=measuredRate _ _ _;congr 1;ring
  have gJ (s : ℝ) : lineRate 0 0 (p+s)=j s := by simp [lineRate,j]
  have gK (s : ℝ) : lineRate 0 0 (p+δ+s)=k s := by simp [lineRate,k]
  have R (h b : ℝ) : physicalLineInt c h b (p+δ) (p+2*δ)=geometryC c*(∫ s in (0:ℝ)..δ,lineRate h b (p+δ+s)) := by
    rw [E,left]
  rw [left,R,left,R]
  simp_rw [gL,gR,gJ,gK]
  change _=geometryC c*(∫ s in (0:ℝ)..δ, (f s+g s)-(j s+k s))
  rw [intervalIntegral.integral_sub (fi.add gi) (ji.add ki),intervalIntegral.integral_add fi gi,intervalIntegral.integral_add ji ki]
  ring

theorem physical_broken_limit_strict (c : ℝ) (hc : 0<c) (a : RegisteredOpenHinge→ℝ) :
    ∀ᶠ b : ℝ in 𝓝 0,b≠0→∃ η : ℝ,0<η ∧ ∀ δ : ℝ,0<δ→δ<η →
      physicalLineInt c 0 0 2 (2+δ)+physicalLineInt c 0 0 (2+δ) (2+2*δ) <
        physicalLineInt c (-2*b) b 2 (2+δ)+physicalLineInt c ((2+2*δ)*b) (-b) (2+δ) (2+2*δ) ∧
      lineLimit c a 2 (2+δ) (-2*b) b ∧ lineLimit c a (2+δ) (2+2*δ) ((2+2*δ)*b) (-b) ∧
      lineLimit c a 2 (2+δ) 0 0 ∧ lineLimit c a (2+δ) (2+2*δ) 0 0 := by
  have P : ∀ᶠ b : ℝ in 𝓝 0,rateOK 2 0 b := by
    let L:=measuredStarL 2 2 0 0
    have H : ContinuousAt (fun b : ℝ=>0-b*2) 0 := by fun_prop
    have m : ContinuousAt (fun b : ℝ=>L.E+(0-b*2)*L.U/(1-(0-b*2))) 0 := by fun_prop (disch:=norm_num)
    have n : ContinuousAt (fun b : ℝ=>L.E-(0-b*2)*L.V/(1+(0-b*2))) 0 := by fun_prop (disch:=norm_num)
    have A := m.eventually_ne (y:=0) (by simpa using tOrigin_measurements.1.ne')
    have B := n.eventually_ne (y:=0) (by simpa using tOrigin_measurements.1.ne')
    have C := (show ContinuousAt (fun b : ℝ=>1-(0-b*2)) 0 by fun_prop).eventually_ne (y:=0) (by norm_num)
    have D := (show ContinuousAt (fun b : ℝ=>1+(0-b*2)) 0 by fun_prop).eventually_ne (y:=0) (by norm_num)
    filter_upwards [A,B,C,D] with b l n m p;exact ⟨by norm_num,m,p,l,n⟩
  have M : Tendsto (fun b : ℝ=>-b) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  filter_upwards [actual_small_bent_routes c hc a,P,M.eventually P] with b B U V z
  obtain ⟨τ,t,S⟩:=(B z).2
  obtain ⟨ε,e,H⟩:=actual_endpoint_difference 2 b c U V P.self_of_nhds
  refine ⟨min τ ε,lt_min t e,?_⟩
  intro δ d w;obtain ⟨α,β⟩:=lt_min_iff.mp w
  obtain ⟨p,q⟩:=S δ d α
  have C : 0<geometryC c := div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num [referenceCellVolumeSquare]))) (by positivity)
  exact ⟨sub_pos.mp ((H δ d.le β) ▸ (mul_pos C p)),q⟩

#print axioms actual_endpoint_difference
#print axioms physical_broken_limit_strict
end
end SAQG.Causal.FacetTransport
