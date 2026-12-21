import Causal.Section12NativeRefinedLine
/-! The source's actual open reference metric, not an unattained isotropic
geometry: for every sufficiently small fixed nonzero b, the exact positive
integrated excess and the four physical refinement limits coexist. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12 Filter Set
open scoped Topology Interval
noncomputable section
set_option maxHeartbeats 650000

private theorem ok_near {p : ℝ} (P : p≠0) (E : 0<(measuredStarL p p 0 0).E) :
    ∀ᶠ b : ℝ in 𝓝 0, rateOK p 0 b := by
  let L := measuredStarL p p 0 0; let H := fun b : ℝ=>0-b*p
  have n (b : ℝ) : H b= -b*p := by dsimp [H];ring
  have g : Continuous H := by unfold H;fun_prop
  have zero : H 0=0 := by simp [H]
  have m := (show Continuous (fun b=>1-H b) by fun_prop)
  have f := (show Continuous (fun b=>1+H b) by fun_prop)
  have M : (1:ℝ)-H 0≠0 := by rw [zero];norm_num
  have F : (1:ℝ)+H 0≠0 := by rw [zero];norm_num
  have a : ContinuousAt (fun b=>L.E+H b*L.U/(1-H b)) 0 :=
    continuousAt_const.add ((g.continuousAt.mul continuousAt_const).div m.continuousAt M)
  have z : ContinuousAt (fun b=>L.E-H b*L.V/(1+H b)) 0 :=
    continuousAt_const.sub ((g.continuousAt.mul continuousAt_const).div f.continuousAt F)
  have U := a.eventually_ne (y:=0) (by simpa only [zero,zero_mul,zero_div,add_zero] using E.ne')
  have V := z.eventually_ne (y:=0) (by simpa only [zero,zero_mul,zero_div,sub_zero] using E.ne')
  filter_upwards [m.continuousAt.eventually_ne M,f.continuousAt.eventually_ne F,U,V] with b g h u v
  exact ⟨P,g,h,u,v⟩

def lineLimit (c : ℝ) (a : RegisteredOpenHinge→ℝ) (x y h b : ℝ) : Prop :=
  ∀ ε : ℝ,0<ε→∃ η : ℝ,0<η ∧ ∀ p : TimePartition x y,p.fine η →
      |finiteSum (srcRawStep h b c a) p-(∫ u in x..y, geometryC c*lineRate h b u)|<ε

theorem actual_small_bent_routes (c : ℝ) (hc : 0<c) (a : RegisteredOpenHinge→ℝ) :
    ∀ᶠ b : ℝ in 𝓝 0,b≠0 →
      (∃ K : ℝ, 0≤K ∧ ∃ ε : ℝ, 0<ε ∧ ∀ δ : ℝ, 0≤δ→δ<ε→
       |(∫ s in (0:ℝ)..δ, legDensity 2 b (δ,s))-δ*legDensity 2 b (0,0)|≤K*δ^2) ∧
      (∃ ε : ℝ,0<ε ∧ ∀ δ : ℝ,0<δ→δ<ε →
        0<(∫ s in (0:ℝ)..δ, legDensity 2 b (δ,s)) ∧
        lineLimit c a 2 (2+δ) (-2*b) b ∧ lineLimit c a (2+δ) (2+2*δ) ((2+2*δ)*b) (-b) ∧
        lineLimit c a 2 (2+δ) 0 0 ∧ lineLimit c a (2+δ) (2+2*δ) 0 0) := by
  let L:=measuredStarL 2 2 0 0
  obtain ⟨e,u,v⟩:=tOrigin_measurements
  obtain ⟨ρ,r,R⟩:=actual_native_line_mesh c hc a
  have O := ok_near (p:=2) (by norm_num) e
  have M := (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  rw [neg_zero] at M
  have J (k : ℝ) {t : ℝ} (pos : 0<t) : ∀ᶠ b : ℝ in 𝓝 0, |(2*b)*k|<t :=
    (show Continuous (fun b : ℝ=>|(2*b)*k|) by fun_prop).continuousAt.eventually
      (eventually_lt_nhds (by simpa using pos : |(2*0)*k|<t))
  have bc : ∀ᶠ b : ℝ in 𝓝 0, |b|<ρ/8 := continuous_abs.continuousAt.eventually
    (eventually_lt_nhds (show |(0:ℝ)|<ρ/8 by rw [abs_zero];positivity))
  filter_upwards [O,M.eventually O,J 1 (by norm_num : (0:ℝ)<1),J (L.U-L.E) e,J (L.V-L.E) e,bc]
    with b o v' j k l bound B
  simp only [mul_one] at j
  obtain ⟨Q,S⟩:=measured_integrated_path_obstruction 2 b (by norm_num) B o v'
    O.self_of_nhds ⟨e,u,v,j,k,l⟩
  obtain ⟨τ,t,T⟩:=S
  refine ⟨Q,min τ (min (ρ/4) (1/2)),lt_min t (lt_min (by positivity) (by norm_num)),?_⟩
  intro δ d h; obtain ⟨t₁,t₂⟩:=lt_min_iff.mp h
  obtain ⟨d₁,d₂⟩:=lt_min_iff.mp t₂
  have xy : |2+δ-2|<ρ := by rw [show 2+δ-2=δ by ring,abs_of_pos d];linarith
  have yz : |2+2*δ-2|<ρ := by rw [show 2+2*δ-2=2*δ by ring,abs_of_pos (by positivity)];linarith
  have zero : |(0:ℝ)|<ρ := by simp [r]
  have zz : |(2:ℝ)-2|<ρ := by simpa using r
  have B₁ : |b|<ρ := by linarith
  have B₂ : |-2*b|<ρ := by rw [abs_mul];norm_num;linarith
  have B₃ : |(2+2*δ)*b|<ρ := by
    rw [abs_mul,abs_of_pos (by positivity)]
    nlinarith only [bound,d₂, mul_lt_mul_of_pos_right d₂ (abs_pos.mpr B),r]
  exact ⟨T δ d t₁,R _ _ _ _ (by linarith) zz xy B₂ B₁,
    R _ _ _ _ (by linarith) xy yz B₃ (by simpa using B₁),
    R _ _ _ _ (by linarith) zz xy zero zero,R _ _ _ _ (by linarith) xy yz zero zero⟩

#print axioms actual_small_bent_routes
end
end SAQG.Causal.FacetTransport
