import Gravity.Section27LocalPoissonCutoff
import Gravity.Section27TorusTimeCoefficients
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! A fixed spatial cutoff and a disjoint compensating bump prepare an
arbitrary jointly smooth source for the genuine flat Fourier inverse.
The compensating amplitude is its literal time-dependent integral over the
normalized square, shown smooth by compact parametric differentiation. -/
namespace SAQG.Gravity.Section27Fourier
open MeasureTheory Set Filter Metric Function
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 650000

private def timedCutBump : ContDiffBump chartCenter := ⟨1/32,1/16,by norm_num,by norm_num⟩
private def timedMeanBump : ContDiffBump correctionCenter := ⟨1/32,1/16,by norm_num,by norm_num⟩

private theorem fixed_bump_ball_in_openUnit (a : ℝ) (A : 1/8≤a) (B : a≤7/8) :
    ball (fun _ : Fin 2=>a) (1/16) ⊆ openUnit := by
  intro x X i
  have X₀ : ‖x-(fun _ : Fin 2=>a)‖<1/16 := mem_ball_iff_norm.1 X
  have XX : |x i-a|<1/16 := (norm_le_pi_norm (x-(fun _ : Fin 2=>a)) i).trans_lt X₀
  obtain ⟨J,K⟩ := abs_lt.1 XX
  exact ⟨by linarith only [J,A],by linarith only [K,B]⟩

private theorem timedUnit_inclusion : openUnit ⊆ unitSquare := by
  intro x X i _
  exact ⟨(X i).1.le,(X i).2.le⟩

private theorem timedChart_in_openUnit : ball chartCenter (1/16) ⊆ openUnit :=
  fixed_bump_ball_in_openUnit (1/4) (by norm_num) (by norm_num)

private theorem timedCorrection_in_openUnit : ball correctionCenter (1/16) ⊆ openUnit :=
  fixed_bump_ball_in_openUnit (3/4) (by norm_num) (by norm_num)

private theorem timedMeanBump_zero_on_patch {x : Plane} (X : x∈closedBall chartCenter (1/32)) :
    timedMeanBump x=0 := by
  have Low : (1/2:ℝ)≤dist chartCenter correctionCenter := by
    rw [dist_eq_norm]
    have T := norm_le_pi_norm (chartCenter-correctionCenter) (0:Fin 2)
    change |(1:ℝ)/4-3/4|≤_ at T
    norm_num at T
    exact T
  have J : dist x chartCenter≤1/32 := X
  exact timedMeanBump.zero_of_le_dist (by
    change 1/16≤dist x correctionCenter
    have K := dist_triangle chartCenter x correctionCenter
    rw [dist_comm chartCenter x] at K
    linarith only [J,K,Low])

private theorem timedMeanBump_mass_pos : 0<(∫ x in unitSquare,timedMeanBump x) := by
  have J : IntegrableOn (fun x=>timedMeanBump x) unitSquare :=
    timedMeanBump.continuous.continuousOn.integrableOn_compact unitSquare_compact
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall timedMeanBump.nonneg') J).2 ?_
  rw [timedMeanBump.support_eq]
  have E : ball correctionCenter (1/16) ∩ unitSquare = ball correctionCenter (1/16) :=
    inter_eq_left.2 (timedCorrection_in_openUnit.trans timedUnit_inclusion)
  change 0<volume (ball correctionCenter (1/16) ∩ unitSquare)
  rw [E]
  exact measure_ball_pos volume correctionCenter (by norm_num)

private def timedWaveBox (N : ℕ) : Finset Wave :=
  ((Finset.Icc (-(N:ℤ)) (N:ℤ)).product (Finset.Icc (-(N:ℤ)) (N:ℤ))).map
    (finTwoArrowEquiv ℤ).symm.toEmbedding

private theorem timedWaveBox_mem {N : ℕ} {k : Wave}
    (H : ∀ i, -(N:ℤ)≤k i ∧ k i≤N) : k∈timedWaveBox N := by
  apply Finset.mem_map.mpr
  refine ⟨(k 0,k 1),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (H 0),
    Finset.mem_Icc.mpr (H 1)⟩,?_⟩
  exact (finTwoArrowEquiv ℤ).symm_apply_apply k

/-- The set of contributing lattice translates is bounded uniformly
in the time parameter, because only the spatial coordinate moves. -/
theorem local_spatial_lattice_support_uniform (x : Plane) :
    ∃ S : Finset Wave, ∀ y∈ball x 1, ∀ k∉S, y+lattice k∉openUnit := by
  obtain ⟨N,HN⟩ := exists_nat_gt (‖x‖+2)
  refine ⟨timedWaveBox N,?_⟩
  intro y Y k K Q
  have Ynorm := mem_ball_iff_norm.1 Y
  apply K
  apply timedWaveBox_mem
  intro i
  have yx : |(y-x) i|<1 := (norm_le_pi_norm (y-x) i).trans_lt Ynorm
  have bx : |x i|≤‖x‖ := norm_le_pi_norm x i
  have hy : |y i| < 1+‖x‖ := by
    calc
      |y i| = |(y i-x i)+x i| := by rw [sub_add_cancel]
      _ ≤ |(y-x) i|+|x i| := abs_add_le _ _
      _ < 1+‖x‖ := add_lt_add_of_lt_of_le yx bx
  have q₀ : (0:ℝ)< y i+(k i:ℝ) := (Q i).1
  have q₁ : y i+(k i:ℝ)<1 := (Q i).2
  have KA : |(k i:ℝ)|<(N:ℝ) := by
    rw [abs_lt]
    obtain ⟨y₁,y₂⟩ := abs_lt.mp hy
    exact ⟨by linarith only [y₂,q₀,HN],by linarith only [y₁,q₁,HN]⟩
  obtain ⟨K₀,K₁⟩ := abs_lt.mp KA
  exact ⟨by exact_mod_cast K₀.le,by exact_mod_cast K₁.le⟩

def timeSpatialPeriodize (F : SpaceTime→ℝ) (p : SpaceTime) : ℝ :=
  periodize (fun x=>F (p.1,x)) p.2

theorem time_spatial_periodization_joint_smooth (F : SpaceTime→ℝ) (I : Set ℝ)
    (IO : IsOpen I) (H : ContDiffOn ℝ ∞ F (I ×ˢ (univ : Set Plane)))
    (Z : ∀ t∈I, SeamZero (fun x=>F (t,x))) :
    ContDiffOn ℝ ∞ (timeSpatialPeriodize F) (I ×ˢ (univ : Set Plane)) := by
  have W : IsOpen (I ×ˢ (univ : Set Plane)) := IO.prod isOpen_univ
  apply W.contDiffOn_iff.2
  intro p P
  obtain ⟨S,A⟩ := local_spatial_lattice_support_uniform p.2
  let B := fun q : SpaceTime=>∑ k∈S,F (q.1,q.2+lattice k)
  have E : timeSpatialPeriodize F =ᶠ[𝓝 p] B := by
    have Op : IsOpen (I ×ˢ ball p.2 1) := IO.prod isOpen_ball
    have N : p∈I ×ˢ ball p.2 1 := ⟨P.1,mem_ball_self (by norm_num)⟩
    filter_upwards [Op.mem_nhds N] with q Q
    change (∑' k : Wave,F (q.1,q.2+lattice k)) = _
    exact tsum_eq_sum fun k K=>Z q.1 Q.1 _ (A q.2 Q.2 k K)
  have HS : ContDiffOn ℝ ∞ B (I ×ˢ (univ : Set Plane)) := by
    unfold B
    apply ContDiffOn.sum
    intro k _
    let f := fun q : SpaceTime=>(q.1,q.2+lattice k)
    have CF : ContDiff ℝ ∞ f := contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
    have MF : MapsTo f (I ×ˢ (univ : Set Plane)) (I ×ˢ (univ : Set Plane)) :=
      fun _ q=>⟨q.1,mem_univ _⟩
    exact H.comp CF.contDiffOn MF
  exact (HS.contDiffAt (W.mem_nhds P)).congr_of_eventuallyEq E

private theorem timed_cutoff_joint_smooth (Q : SpaceTime→ℝ) (I : Set ℝ) (IO : IsOpen I)
    (HQ : ContDiffOn ℝ ∞ Q (I ×ˢ ball chartCenter (1/8))) :
    ContDiffOn ℝ ∞ (fun p : SpaceTime=>timedCutBump p.2*Q p) (I ×ˢ (univ : Set Plane)) := by
  apply (IO.prod isOpen_univ).contDiffOn_iff.2
  intro p P
  by_cases X : p.2∈ball chartCenter (1/8)
  · have J : p∈I ×ˢ ball chartCenter (1/8) := ⟨P.1,X⟩
    exact ((timedCutBump.contDiff.comp contDiff_snd).contDiffAt).mul
      (HQ.contDiffAt ((IO.prod isOpen_ball).mem_nhds J))
  · have R : p.2∉closedBall chartCenter (1/16) := by
      intro J
      exact X (mem_ball.2 ((mem_closedBall.1 J).trans_lt (by norm_num)))
    have O : IsOpen (Prod.snd ⁻¹' (closedBall chartCenter (1/16))ᶜ : Set SpaceTime) :=
      isClosed_closedBall.isOpen_compl.preimage continuous_snd
    have E : (fun q : SpaceTime=>timedCutBump q.2*Q q) =ᶠ[𝓝 p] (fun _=>0) := by
      filter_upwards [O.mem_nhds R] with q T
      have Y : 1/16≤dist q.2 chartCenter :=
        (not_le.1 (fun h=>T (mem_closedBall.2 h))).le
      rw [timedCutBump.zero_of_le_dist Y,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq E

theorem actual_time_unitSquare_mean_zero_local_preparation (Q : SpaceTime→ℝ)
    (I : Set ℝ) (IO : IsOpen I) (HQ : ContDiffOn ℝ ∞ Q (I ×ˢ ball chartCenter (1/8))) :
    ∃ G : SpaceTime→ℝ, ContDiffOn ℝ ∞ G (I ×ˢ (univ : Set Plane)) ∧
      (∀ t∈I, LatticePeriodic (fun x=>G (t,x))) ∧
      (∀ t∈I, (∫ x in unitSquare,G (t,x))=0) ∧
      ∀ t∈I, EqOn (fun x=>G (t,x)) (fun x=>Q (t,x)) (closedBall chartCenter (1/32)) := by
  let P := fun p : SpaceTime=>timedCutBump p.2*Q p
  let m := fun t : ℝ=>∫ x in unitSquare,P (t,x)
  let b := ∫ x in unitSquare,timedMeanBump x
  let K := fun p : SpaceTime=>P p-(m p.1/b)*timedMeanBump p.2
  have b0 : 0<b := timedMeanBump_mass_pos
  have HP : ContDiffOn ℝ ∞ P (I ×ˢ (univ : Set Plane)) := timed_cutoff_joint_smooth Q I IO HQ
  have HS : ContDiffOn ℝ ∞ P (I ×ˢ unitSquare) :=
    HP.mono (fun _ h=>⟨h.1,mem_univ _⟩)
  have MS : (volume : Measure Plane) unitSquare≠⊤ := by rw [unitSquare_volume]; simp
  have HM : ContDiffOn ℝ ∞ m I :=
    ContDiffOn.parametric_integral (f:=fun t x=>P (t,x)) IO unitSquare_compact
      (Subset.rfl) HS MS
  have MT : MapsTo (Prod.fst : SpaceTime→ℝ) (I ×ˢ (univ : Set Plane)) I := fun _ p=>p.1
  have HM' : ContDiffOn ℝ ∞ (fun p : SpaceTime=>m p.1/b) (I ×ˢ (univ : Set Plane)) :=
    (HM.comp contDiff_fst.contDiffOn MT).div_const _
  have HB : ContDiff ℝ ∞ (fun p : SpaceTime=>timedMeanBump p.2) :=
    timedMeanBump.contDiff.comp contDiff_snd
  have HK : ContDiffOn ℝ ∞ K (I ×ˢ (univ : Set Plane)) := HP.sub (HM'.mul HB.contDiffOn)
  have Z (t : ℝ) : SeamZero (fun x=>K (t,x)) := by
    intro x X
    have A : timedCutBump x=0 := timedCutBump.zero_of_le_dist (by
      change 1/16≤dist x chartCenter
      exact not_lt.1 (fun L=>X (timedChart_in_openUnit L)))
    have B : timedMeanBump x=0 := timedMeanBump.zero_of_le_dist (by
      change 1/16≤dist x correctionCenter
      exact not_lt.1 (fun L=>X (timedCorrection_in_openUnit L)))
    simp only [K,P,A,B,zero_mul,mul_zero,sub_zero]
  have IK (t : ℝ) (T : t∈I) : (∫ x in unitSquare,K (t,x))=0 := by
    have PP : ContDiffOn ℝ ∞ (fun x=>P (t,x)) unitSquare :=
      HS.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h=>⟨T,h⟩)
    have I₁ : IntegrableOn (fun x=>P (t,x)) unitSquare :=
      PP.continuousOn.integrableOn_compact unitSquare_compact
    have I₂ : IntegrableOn (fun x=>timedMeanBump x) unitSquare :=
      timedMeanBump.continuous.continuousOn.integrableOn_compact unitSquare_compact
    change (∫ x in unitSquare,P (t,x)-(m t/b)*timedMeanBump x)=0
    rw [integral_sub I₁ (I₂.const_mul _),integral_const_mul]
    change m t-(m t/b)*b=0
    rw [div_mul_cancel₀ _ b0.ne',sub_self]
  refine ⟨timeSpatialPeriodize K,time_spatial_periodization_joint_smooth K I IO HK (fun t _=>Z t),
    fun t _=>periodize_periodic (fun x=>K (t,x)),fun t T=>?_,fun t _ x X=>?_⟩
  · exact (periodize_integral_unitSquare (fun x=>K (t,x)) (Z t)).trans (IK t T)
  · have B : x∈ball chartCenter (1/16) := mem_ball.2 ((mem_closedBall.1 X).trans_lt (by norm_num))
    change periodize (fun y=>K (t,y)) x=Q (t,x)
    rw [periodize_eq_on_unitSquare _ (Z t) (timedUnit_inclusion (timedChart_in_openUnit B))]
    have O : timedCutBump x=1 := timedCutBump.one_of_mem_closedBall X
    simp only [K,P,O,timedMeanBump_zero_on_patch X,one_mul,mul_zero,sub_zero]

#print axioms local_spatial_lattice_support_uniform
#print axioms time_spatial_periodization_joint_smooth
#print axioms actual_time_unitSquare_mean_zero_local_preparation

end
end SAQG.Gravity.Section27Fourier
