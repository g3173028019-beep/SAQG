import Gravity.Section27TorusTimeCoefficients

/-! Uniform all-order spatial decay after any number of actual time
derivatives. Compact support in time is the tool used to localize
an arbitrary smooth source on an open time interval. -/
namespace SAQG.Gravity.Section27Fourier
open MeasureTheory Complex Function Set Filter
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 2000000

def TimeSlab {E : Type*} [Zero E] (R : ℝ) (F : SpaceTime→E) : Prop :=
  ∀ p : SpaceTime, p.1∉Icc (-R) R → F p=0

def dirPartial (d : SpaceTime) (F : SpaceTime→ℂ) (p : SpaceTime) : ℂ :=
  fderiv ℝ F p d

def spatialPower (i : Fin 2) (k : ℕ) (F : SpaceTime→ℂ) : SpaceTime→ℂ :=
  ((dirPartial (0,axisVector i))^[k]) F

theorem dirPartial_smooth (d : SpaceTime) (F : SpaceTime→ℂ) (H : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (dirPartial d F) :=
  (H.fderiv_right (by simp : (∞ : ℕ∞ω)+1≤∞)).clm_apply contDiff_const

theorem dirPartial_spatialPeriodic (d : SpaceTime) (F : SpaceTime→ℂ)
    (P : SpatiallyPeriodic F) : SpatiallyPeriodic (dirPartial d F) := by
  intro t k x
  let s : SpaceTime := (0,lattice k)
  have Eq : (fun p : SpaceTime=>F (p+s))=F := by
    funext p
    change F (p.1+0,p.2+lattice k)=F p
    rw [add_zero]
    exact P p.1 k p.2
  have E := fderiv_comp_add_right (𝕜:=ℝ) (f:=F) (x:=(t,x)) s
  have V : ((t,x):SpaceTime)+s=(t,x+lattice k) := by ext <;> simp [s]
  rw [Eq,V] at E
  exact congrArg (fun A : SpaceTime →L[ℝ] ℂ => A d) E.symm

theorem dirPartial_timeSlab (R : ℝ) (d : SpaceTime) (F : SpaceTime→ℂ)
    (P : TimeSlab R F) : TimeSlab R (dirPartial d F) := by
  intro p Hp
  have C : IsClosed {q : SpaceTime | q.1∈Icc (-R) R} :=
    isClosed_Icc.preimage continuous_fst
  have E : F =ᶠ[𝓝 p] (fun _ : SpaceTime=>0) := by
    filter_upwards [C.isOpen_compl.mem_nhds Hp] with q Q
    exact P q Q
  have J := E.fderiv_eq (𝕜:=ℝ)
  unfold dirPartial
  rw [J]
  exact congrArg (fun A : SpaceTime →L[ℝ] ℂ=>A d)
    ((hasFDerivAt_const (𝕜:=ℝ) (0:ℂ) p).fderiv)

theorem spatialPower_joint_properties (i : Fin 2) (k : ℕ) (R : ℝ) (F : SpaceTime→ℂ)
    (H : ContDiff ℝ ∞ F) (P : SpatiallyPeriodic F) (S : TimeSlab R F) :
    ContDiff ℝ ∞ (spatialPower i k F) ∧ SpatiallyPeriodic (spatialPower i k F) ∧
      TimeSlab R (spatialPower i k F) := by
  induction k with
  | zero => exact ⟨H,P,S⟩
  | succ k ih =>
    unfold spatialPower at *
    rw [Function.iterate_succ_apply']
    exact ⟨dirPartial_smooth _ _ ih.1,dirPartial_spatialPeriodic _ _ ih.2.1,
      dirPartial_timeSlab _ _ _ ih.2.2⟩

theorem timePower_timeSlab (k : ℕ) (R : ℝ) (F : SpaceTime→ℂ) (S : TimeSlab R F) :
    TimeSlab R (timePower k F) := by
  induction k with
  | zero => exact S
  | succ k ih =>
    unfold timePower at *
    rw [Function.iterate_succ_apply']
    exact dirPartial_timeSlab R (1,0) _ ih

theorem spatial_direction_is_slice (F : SpaceTime→ℂ) (H : Differentiable ℝ F)
    (t : ℝ) (i : Fin 2) (x : Plane) :
    dirPartial (0,axisVector i) F (t,x)=axisPartial (fun y=>F (t,y)) i x := by
  have E : HasFDerivAt (fun y : Plane=>(t,y)) (ContinuousLinearMap.inr ℝ ℝ Plane) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have J := ((H (t,x)).hasFDerivAt.comp x E).fderiv
  change fderiv ℝ (fun y=>F (t,y)) x =
    (fderiv ℝ F (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane) at J
  unfold axisPartial dirPartial axisVector
  rw [J]
  rfl

theorem spatialPower_is_slice (F : SpaceTime→ℂ) (H : ContDiff ℝ ∞ F)
    (P : SpatiallyPeriodic F) (S : TimeSlab R F)
    (t : ℝ) (i : Fin 2) (k : ℕ) :
    (fun x=>spatialPower i k F (t,x))=axisPower i k (fun x=>F (t,x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have H' := (spatialPower_joint_properties i k R F H P S).1
    funext x
    change spatialPower i (k+1) F (t,x)=axisPartial (axisPower i k (fun x=>F (t,x))) i x
    unfold spatialPower
    rw [Function.iterate_succ_apply']
    change dirPartial (0,axisVector i) (spatialPower i k F) (t,x)=_
    rw [spatial_direction_is_slice _ (H'.differentiable (by simp))]
    exact congrArg (fun J : Plane→ℂ=>axisPartial J i x) ih

theorem timeSlab_uniform_on_unitSquare (G : SpaceTime→ℂ)
    (HG : Continuous G) {R : ℝ} (S : TimeSlab R G) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℝ,∀ x∈unitSquare,‖G (t,x)‖≤C := by
  obtain ⟨C,HC,B⟩ := compact_box_uniform_bound G HG (-R) R
  refine ⟨C,HC,fun t x X=>?_⟩
  by_cases H : t∈Icc (-R) R
  · exact B t H x X
  · rw [S (t,x) H,norm_zero]
    exact HC

theorem normL1_le_uniformSquare (F : Plane→ℂ) (P : LatticePeriodic F) (H : Continuous F)
    (C : ℝ) (B : ∀ x∈unitSquare,‖F x‖≤C) : normL1 F≤C := by
  have N : LatticePeriodic (fun x=>‖F x‖) := fun k x=>congrArg norm (P k x)
  change meanReal (fun x=>‖F x‖)≤C
  rw [meanReal_eq_unitSquare _ N]
  have I₁ : IntegrableOn (fun x=>‖F x‖) unitSquare (volume : Measure Plane) :=
    H.norm.continuousOn.integrableOn_compact unitSquare_compact
  have M : (volume : Measure Plane) unitSquare≠⊤ := by rw [unitSquare_volume]; simp
  have I₂ : IntegrableOn (fun _ : Plane=>C) unitSquare := integrableOn_const M
  calc
    _ ≤ ∫ _ in unitSquare,C := setIntegral_mono_on I₁ I₂ unitSquare_measurable B
    _ = _ := by simp [measureReal_def,unitSquare_volume]

theorem normL1_uniform_timeSlab (G : SpaceTime→ℂ)
    (HG : Continuous G) (P : SpatiallyPeriodic G) {R : ℝ} (S : TimeSlab R G) :
    ∃ C : ℝ,0≤C ∧ ∀ t : ℝ,normL1 (fun x=>G (t,x))≤C := by
  obtain ⟨C,C0,B⟩ := timeSlab_uniform_on_unitSquare G HG S
  exact ⟨C,C0,fun t=>normL1_le_uniformSquare _ (P t)
    (HG.comp (continuous_const.prodMk continuous_id)) C (B t)⟩

/-- The actual differentiated Fourier amplitudes all have a common
rapid spatial decay bound on the entire time slab and its zero extension. -/
theorem timedCoeff_uniform_rapid (F : SpaceTime→ℂ) (H : ContDiff ℝ ∞ F)
    (P : SpatiallyPeriodic F) {R : ℝ} (S : TimeSlab R F) (j k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (t : ℝ) (n : Wave),
      weight n^k * ‖iteratedDeriv j (timedCoeff F n) t‖≤C := by
  let G := timePower j F
  obtain ⟨GH,GP⟩ := timePower_smooth_periodic F H P j
  have GS := timePower_timeSlab j R F S
  obtain ⟨C,C0,Base⟩ := normL1_uniform_timeSlab G GH.continuous GP GS
  obtain ⟨C₀,C₀pos,B₀⟩ := normL1_uniform_timeSlab (spatialPower 0 k G)
    (spatialPower_joint_properties 0 k R G GH GP GS).1.continuous
    (spatialPower_joint_properties 0 k R G GH GP GS).2.1
    (spatialPower_joint_properties 0 k R G GH GP GS).2.2
  obtain ⟨C₁,C₁pos,B₁⟩ := normL1_uniform_timeSlab (spatialPower 1 k G)
    (spatialPower_joint_properties 1 k R G GH GP GS).1.continuous
    (spatialPower_joint_properties 1 k R G GH GP GS).2.1
    (spatialPower_joint_properties 1 k R G GH GP GS).2.2
  refine ⟨C+C₀+C₁,by positivity,?_⟩
  intro t n
  rw [timedCoeff_timePower F H P]
  let f := fun x=>G (t,x)
  have fH : ContDiff ℝ ∞ f := GH.comp (contDiff_const.prodMk contDiff_id)
  have fP : LatticePeriodic f := GP t
  change weight n^k*‖sourceCoeff f n‖≤_
  by_cases Z : n=0
  · subst n
    have W : weight (0:Wave)=1 := by simp [weight]
    rw [W,one_pow,one_mul]
    exact (norm_coeff_le_normL1 f 0).trans ((Base t).trans (by linarith only [C₀pos,C₁pos]))
  · obtain ⟨i,I⟩ := weight_le_rate_major n Z
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_pos n).le I k) (norm_nonneg _)).trans
    have B := norm_coeff_le_normL1 (axisPower i k f) n
    rw [torusCoeff_axisPower f fP fH i n k,norm_mul,norm_pow] at B
    change ‖waveRate (n i)‖^k*‖sourceCoeff f n‖≤_ at B
    apply B.trans
    rw [←spatialPower_is_slice G GH GP GS t i k]
    fin_cases i
    · exact (B₀ t).trans (by linarith only [C0,C₁pos])
    · exact (B₁ t).trans (by linarith only [C0,C₀pos])

#print axioms dirPartial_timeSlab
#print axioms spatialPower_is_slice
#print axioms normL1_uniform_timeSlab
#print axioms timedCoeff_uniform_rapid

end
end SAQG.Gravity.Section27Fourier
