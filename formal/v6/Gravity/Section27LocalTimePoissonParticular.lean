import Gravity.Section27LocalTimePoissonPreparation
import Gravity.Section27LocalPoissonParticular
import Gravity.Section27TorusTimeEven

/-! A single jointly smooth local solution for an arbitrary time-dependent
Euclidean Poisson source. No condition on the physical source mean or
any smooth outside continuation is imposed. -/
namespace SAQG.Gravity.Section27Fourier
open Set Filter Metric Function
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 650000

private def timedToPhysical (c : Plane) (r : ℝ) (x : Plane) : Plane :=
  c+r • (x-chartCenter)

private def timedToUnit (c : Plane) (r : ℝ) (x : Plane) : Plane :=
  chartCenter+r⁻¹ • (x-c)

private theorem timedToPhysical_smooth (c : Plane) (r : ℝ) :
    ContDiff ℝ ∞ (timedToPhysical c r) := by
  unfold timedToPhysical
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul r)

private theorem timedToUnit_smooth (c : Plane) (r : ℝ) :
    ContDiff ℝ ∞ (timedToUnit c r) := by
  unfold timedToUnit
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul r⁻¹)

private theorem timedToPhysical_unit (c : Plane) {r : ℝ} (R : r≠0) (x : Plane) :
    timedToPhysical c r (timedToUnit c r x)=x := by
  unfold timedToPhysical timedToUnit
  rw [add_comm chartCenter,add_sub_cancel_right,smul_smul,mul_inv_cancel₀ R,one_smul]
  abel

private theorem timedToPhysical_maps (c : Plane) {r : ℝ} (R : 0<r) :
    MapsTo (timedToPhysical c r) (ball chartCenter (1/8)) (ball c r) := by
  intro x X
  rw [mem_ball_iff_norm] at X ⊢
  unfold timedToPhysical
  rw [add_comm c,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos R]
  exact (mul_lt_mul_of_pos_left X R).trans (by nlinarith only [R])

private theorem timedToUnit_maps_small (c : Plane) {r : ℝ} (R : 0<r) :
    MapsTo (timedToUnit c r) (ball c (r/32)) (closedBall chartCenter (1/32)) := by
  intro x X
  rw [mem_ball_iff_norm] at X
  rw [mem_closedBall_iff_norm]
  unfold timedToUnit
  rw [add_comm chartCenter,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 R)]
  rw [←div_eq_inv_mul]
  exact ((div_lt_iff₀ R).2 (by linarith only [X])).le

/-- Fixed spatial radius and one solution for the whole given open time set.
The exact physical Laplacian follows by the genuine quadratic change of
scale; no time slice solution is chosen separately. -/
theorem actual_local_time_euclidean_poisson_particular
    (Q : SpaceTime→ℝ) (I : Set ℝ) (IO : IsOpen I) (O : Set Plane) (HO : IsOpen O)
    (c : Plane) (cO : c∈O) (HQ : ContDiffOn ℝ ∞ Q (I ×ˢ O)) :
    ∃ ρ : ℝ, 0<ρ ∧ ball c ρ⊆O ∧ ∃ U : SpaceTime→ℝ,
      ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Plane)) ∧
      ∀ t∈I, ContDiff ℝ ∞ (fun x=>U (t,x)) ∧
        EqOn (euclideanLap (fun y=>U (t,y))) (fun x=>Q (t,x)) (ball c ρ) := by
  obtain ⟨r,R,RO⟩ := Metric.isOpen_iff.1 HO c cO
  let A := fun p : SpaceTime=>(p.1,timedToPhysical c r p.2)
  let Q₀ := fun p : SpaceTime=>r^2*Q (A p)
  have HA : ContDiff ℝ ∞ A := contDiff_fst.prodMk ((timedToPhysical_smooth c r).comp contDiff_snd)
  have MA : MapsTo A (I ×ˢ ball chartCenter (1/8)) (I ×ˢ O) :=
    fun _ h=>⟨h.1,RO (timedToPhysical_maps c R h.2)⟩
  have H₀ : ContDiffOn ℝ ∞ Q₀ (I ×ˢ ball chartCenter (1/8)) :=
    contDiffOn_const.mul (HQ.comp HA.contDiffOn MA)
  obtain ⟨G,HG,PG,ZG,EG⟩ := actual_time_unitSquare_mean_zero_local_preparation Q₀ I IO H₀
  let V := canonicalRealTimeSolution G (fun _=>1)
  obtain ⟨HV,HVs⟩ := actual_real_timeRectangularPoisson G I IO HG PG ZG (fun _=>1) (fun _=>by norm_num)
  let B := fun p : SpaceTime=>(p.1,timedToUnit c r p.2)
  let U := fun p : SpaceTime=>V (B p)
  have HB : ContDiff ℝ ∞ B := contDiff_fst.prodMk ((timedToUnit_smooth c r).comp contDiff_snd)
  have MB : MapsTo B (I ×ˢ (univ : Set Plane)) (I ×ˢ (univ : Set Plane)) :=
    fun _ p=>⟨p.1,mem_univ _⟩
  refine ⟨r/32,by positivity,
    (ball_subset_ball (by linarith only [R] : r/32≤r)).trans RO,U,
    HV.comp HB.contDiffOn MB,?_⟩
  intro t T
  obtain ⟨_,HS,VS⟩ := HVs t T
  let v : Plane→ℝ := fun x=>V (t,x)
  change ContDiff ℝ ∞ v at HS
  change ContDiff ℝ ∞ (fun x=>v (timedToUnit c r x)) ∧
    EqOn (euclideanLap (fun y=>v (timedToUnit c r y))) (fun x=>Q (t,x)) (ball c (r/32))
  refine ⟨HS.comp (timedToUnit_smooth c r),?_⟩
  intro x X
  have XV : timedToUnit c r x∈closedBall chartCenter (1/32) := timedToUnit_maps_small c R X
  have Alias : (fun y=>v ((chartCenter-r⁻¹ • c)+r⁻¹ • y))=fun y=>v (timedToUnit c r y) := by
    funext y
    unfold timedToUnit
    rw [smul_sub]
    congr 1
    abel
  have Y : (chartCenter-r⁻¹ • c)+r⁻¹ • x = timedToUnit c r x := by
    unfold timedToUnit
    rw [smul_sub]
    abel
  have S := euclideanLap_affine v (HS.of_le (by simp)) (chartCenter-r⁻¹ • c) x r⁻¹
  rw [Alias,Y] at S
  change euclideanLap (fun y=>v (timedToUnit c r y)) x=Q (t,x)
  rw [S]
  change (r⁻¹)^2*rectangularLap (fun _=>1) (fun y=>V (t,y)) (timedToUnit c r x)=_
  have GQ : G (t,timedToUnit c r x) = Q₀ (t,timedToUnit c r x) := EG t T XV
  rw [VS,GQ]
  change (r⁻¹)^2*(r^2*Q (t,timedToPhysical c r (timedToUnit c r x)))=Q (t,x)
  rw [timedToPhysical_unit c R.ne']
  field_simp [R.ne']

/-- Open jointly smooth germs are handled on a genuine smaller time-space
product contained in the original joint open set. -/
theorem actual_local_time_euclidean_poisson_germ
    (Q : SpaceTime→ℝ) (W : Set SpaceTime) (WO : IsOpen W)
    (t₀ : ℝ) (c : Plane) (TC : (t₀,c)∈W) (HQ : ContDiffOn ℝ ∞ Q W) :
    ∃ ε ρ : ℝ, 0<ε ∧ 0<ρ ∧ ball t₀ ε ×ˢ ball c ρ ⊆ W ∧ ∃ U : SpaceTime→ℝ,
      ContDiffOn ℝ ∞ U (ball t₀ ε ×ˢ (univ : Set Plane)) ∧
      ∀ t∈ball t₀ ε, ContDiff ℝ ∞ (fun x=>U (t,x)) ∧
        EqOn (euclideanLap (fun y=>U (t,y))) (fun x=>Q (t,x)) (ball c ρ) := by
  obtain ⟨I,O,IO,OO,T,C,Sub⟩ := isOpen_prod_iff.1 WO t₀ c TC
  obtain ⟨ε,HE,HEI⟩ := Metric.isOpen_iff.1 IO t₀ T
  obtain ⟨ρ,R,RO,U,HU,HV⟩ := actual_local_time_euclidean_poisson_particular Q I IO O OO c C
    (HQ.mono Sub)
  exact ⟨ε,ρ,HE,R,(fun _ z=>Sub ⟨HEI z.1,RO z.2⟩),U,
    HU.mono (fun _ z=>⟨HEI z.1,z.2⟩),fun t z=>HV t (HEI z)⟩

/-- This optional centered projection preserves the same local source if it
is even there, and keeps all joint-time regularity. -/
theorem actual_even_local_time_euclidean_poisson_particular
    (Q : SpaceTime→ℝ) (I : Set ℝ) (IO : IsOpen I) (O : Set Plane) (HO : IsOpen O)
    (O₀ : (0:Plane)∈O) (HQ : ContDiffOn ℝ ∞ Q (I ×ˢ O))
    (E : ∀ t∈I, ∀ x∈O, Q (t,-x)=Q (t,x)) :
    ∃ ρ : ℝ, 0<ρ ∧ ball (0:Plane) ρ⊆O ∧ ∃ U : SpaceTime→ℝ,
      ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Plane)) ∧
      ∀ t∈I, ContDiff ℝ ∞ (fun x=>U (t,x)) ∧ Function.Even (fun x=>U (t,x)) ∧
        EqOn (euclideanLap (fun y=>U (t,y))) (fun x=>Q (t,x)) (ball 0 ρ) := by
  obtain ⟨ρ,R,RO,V,HV,HVs⟩ :=
    actual_local_time_euclidean_poisson_particular Q I IO O HO 0 O₀ HQ
  let U := fun p : SpaceTime=>spatialEvenPart (fun x=>V (p.1,x)) p.2
  let A := fun p : SpaceTime=>(p.1,-p.2)
  have HA : ContDiff ℝ ∞ A := contDiff_fst.prodMk contDiff_snd.neg
  have MA : MapsTo A (I ×ˢ (univ : Set Plane)) (I ×ˢ (univ : Set Plane)) :=
    fun _ a=>⟨a.1,mem_univ _⟩
  refine ⟨ρ,R,RO,U,(HV.add (HV.comp HA.contDiffOn MA)).const_smul (1/2:ℝ),?_⟩
  intro t T
  let v : Plane→ℝ := fun x=>V (t,x)
  obtain ⟨S,L⟩ := HVs t T
  refine ⟨spatialEvenPart_smooth v S,spatialEvenPart_even v,?_⟩
  intro x X
  have X₀ : -x∈ball (0:Plane) ρ := by
    rw [mem_ball_zero_iff] at X ⊢
    rwa [norm_neg]
  have LX : euclideanLap v x=Q (t,x) := L X
  have LY : euclideanLap v (-x)=Q (t,-x) := L X₀
  change euclideanLap (spatialEvenPart v) x=Q (t,x)
  unfold euclideanLap at LX LY ⊢
  rw [rectangularLap_spatialEvenPart _ v (S.of_le (by simp)),LX,LY,E t T x (RO X),smul_eq_mul]
  ring

#print axioms actual_local_time_euclidean_poisson_particular
#print axioms actual_local_time_euclidean_poisson_germ
#print axioms actual_even_local_time_euclidean_poisson_particular

end
end SAQG.Gravity.Section27Fourier
