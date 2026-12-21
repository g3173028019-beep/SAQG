import Gravity.Section09HamiltonPeriodicRightKernel

/-! The prepared periodic law is the literal fixed donor operator,
including its zero extension. The inactive case uses true forcing
germs, not an assumption that nonsingular coefficients extend there. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Filter Metric
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder

section Germ
variable {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem original_actual_directional_jet_congr_germ (d : Fin 4→H)
    (n : ℕ) {f g : H→F} {x : H} (h : f=ᶠ[𝓝 x] g) :
    actualCorrectionDirectionalJet d n f=ᶠ[𝓝 x] actualCorrectionDirectionalJet d n g := by
  induction n generalizing x with
  | zero => exact h.mono (fun _ hq=>funext (fun _=>hq))
  | succ n ih =>
    have eqJ := ih h
    filter_upwards [eqJ,eqJ.eventuallyEq_nhds] with y e ey
    funext j
    cases hj : j 0 using Fin.cases with
    | zero => simpa only [actualCorrectionDirectionalJet,hj,Fin.cases_zero] using congrFun e (Fin.tail j)
    | succ i =>
      have U : (fun z=>actualCorrectionDirectionalJet d n f z (Fin.tail j))=ᶠ[𝓝 y]
          (fun z=>actualCorrectionDirectionalJet d n g z (Fin.tail j)) :=
        ey.mono (fun _ eq=>congrFun eq _)
      simpa only [actualCorrectionDirectionalJet,hj,Fin.cases_succ] using
        congrArg (fun L : H→L[ℝ]F=>L (d i)) U.fderiv_eq

theorem original_actual_directional_jet_zero (d : Fin 4→H) (n : ℕ) :
    actualCorrectionDirectionalJet d n (0 : H→F)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x j
    unfold actualCorrectionDirectionalJet
    rw [ih]
    cases j 0 using Fin.cases <;> simp

end Germ

namespace ValidPackedDonor

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]

abbrev PreparedDonorRow := Option (Fin 4×Fin 4)

def activeSite (D : ValidPackedDonor) (x : TorusCover) : Prop :=
  hNormalizedSite x∈transportedTargetSupport (hActualAxialMap D.Φ) D.wgt

def preparedDonorCoverForcing (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) :
    TorusCover→PreparedDonorRow→ℝ :=
  fun x j=>actualMovingCorrectionSlots (D.H T k) (D.M T k) j (hNormalizedSite x)

theorem original_prepared_cover_forcing_jet_zero_off_active (D : ValidPackedDonor)
    (T : PhysicalTarget F) (k : F) (n : ℕ) {x : TorusCover} (out : ¬ D.activeSite x) :
    actualCorrectionDirectionalJet coverAxis n (D.preparedDonorCoverForcing T k) x=0 := by
  obtain ⟨H,M⟩ := original_target_split_inputs_zero_germ (hActualAxialMap D.Φ)
    D.smoothΦ.continuous D.L.d D.dual D.wgt
    (actualNativeElevenMetric T k) (actualNativeElevenMark T k) out
  change D.H T k=ᶠ[𝓝 (hNormalizedSite x)] 0 at H
  change D.M T k=ᶠ[𝓝 (hNormalizedSite x)] 0 at M
  have hx : Continuous hNormalizedSite := spacetimeChart.symm.continuous.prodMk continuous_const
  have zero : D.preparedDonorCoverForcing T k=ᶠ[𝓝 x] 0 := by
    filter_upwards [H.comp_tendsto (hx.tendsto x),M.comp_tendsto (hx.tendsto x)] with w hw mw
    change D.H T k (hNormalizedSite w)=0 at hw
    change D.M T k (hNormalizedSite w)=0 at mw
    funext j
    cases j with
    | none => exact mw
    | some j =>
      change D.H T k (hNormalizedSite w) j.1 j.2=0
      rw [hw]
      rfl
  rw [(original_actual_directional_jet_congr_germ coverAxis n zero).eq_of_nhds,
    original_actual_directional_jet_zero]
  rfl

theorem original_fixed_donor_local_zero_off_active (D : ValidPackedDonor)
    (T : PhysicalTarget F) (k : F) {x : TorusCover} (out : ¬ D.activeSite x) :
    packedNativeDonorLocal id (D.W T k) (D.ξ T k) x=0 := by
  classical
  obtain ⟨W,ξ⟩ := D.valid.original_split_correction_zero_off_transported_support
    (hActualAxialMap D.Φ) D.smoothΦ.continuous D.dual D.wgt
      (actualNativeElevenMetric T k) (actualNativeElevenMark T k) out
  have W0 : D.W T k (hNormalizedSite x)=0 := W.eq_of_nhds
  have ξ0 : D.ξ T k (hNormalizedSite x)=0 := ξ.eq_of_nhds
  change packedInteriorLinear x (D.W T k (hNormalizedSite x),D.ξ T k (hNormalizedSite x))=0
  rw [W0,ξ0]
  exact map_zero (packedInteriorLinear x)

end ValidPackedDonor

variable {I A B F E : Type*} [Fintype I]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup B] [Module ℝ B] [UniformSpace B]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact glue for the repacked law used by the original donor tame
composition. There is no locality or smoothness assumption about the
coefficient outside the one true guard. Prepared forcing reads the
literal original H/M, not a second weighted request. -/
theorem original_periodic_fixed_donor_kernel_readback
    (Pre : RealTorusCinf I A) (S : RealTorusCinf PackedSectionSlot B)
    (Target : PhysicalTarget F) (U : Set A) (u : IsOpen U)
    (Base : Set B) (D : B→ValidPackedDonor) (prep : B×F→A)
    (n : ℕ) (state : CorrectionJet (I→ℝ) n→L[ℝ]E)
    (force : CorrectionJet (I→ℝ) n→L[ℝ]CorrectionJet (ValidPackedDonor.PreparedDonorRow→ℝ) n)
    (G : E×TorusCover→CorrectionJet (ValidPackedDonor.PreparedDonorRow→ℝ) n→L[ℝ](PackedSectionSlot→ℝ))
    (O K : Set (E×TorusCover)) (o : IsOpen O) (k : IsCompact K)
    (c : TorusCover) (ρ : ℝ) (small : ρ<1/2)
    (inside : K ⊆ O ∩ Prod.snd ⁻¹' ball c ρ) (sm : ContDiffOn ℝ ∞ G O)
    (positive : ∀ z∈Base ×ˢ (univ : Set F),∀ x,
      (D z.1).activeSite x →
      let v := actualCorrectionDirectionalJet coverAxis n (Pre.read (prep z)) x
      (state v,x)∈K ∧
        G (state v,x) (force v)=
          packedNativeDonorLocal id ((D z.1).W Target z.2) ((D z.1).ξ Target z.2) x)
    (forcing : ∀ z∈Base ×ˢ (univ : Set F),∀ x∈closedBall c ρ,
      force (actualCorrectionDirectionalJet coverAxis n (Pre.read (prep z)) x) =
        actualCorrectionDirectionalJet coverAxis n ((D z.1).preparedDonorCoverForcing Target z.2) x) :
    ∃ law : A→B, Nonempty (RightFiniteJetCoefficient Pre S n U law) ∧
      ∀ z∈Base ×ˢ (univ : Set F),∀ x,
        S.read (law (prep z)) x=(D z.1).fixedRaw Target z.2 x := by
  obtain ⟨law,feature,read,zeroOutside,zeroForce⟩ :=
    original_prepared_periodic_right_finite_jet_kernel Pre S U u n state force G O K o k c ρ small inside sm
  refine ⟨law,feature,?_⟩
  intro z hz x
  let D' := D z.1
  let g := packedNativeDonorLocal id (D'.W Target z.2) (D'.ξ Target z.2)
  let v := actualCorrectionDirectionalJet coverAxis n (Pre.read (prep z))
  have off (y : TorusCover) (hy : ¬ D'.activeSite y) : g y=0 :=
    D'.original_fixed_donor_local_zero_off_active Target z.2 hy
  have cover (y : TorusCover) (hy : D'.activeSite y) : (state (v y),y)∈K :=
    (positive z hz y hy).1
  have support (y : TorusCover) (hy : y∉closedBall c ρ) : g y=0 :=
    off y (fun h=>hy (ball_subset_closedBall (inside (cover y h)).2))
  change S.read (law (prep z)) x=periodize (fun w : ℝ×Coord=>g w.2) (0,x)
  by_cases xIn : x∈translates c ρ
  · obtain ⟨j,jIn⟩ := xIn
    let y := x-latticeVector j
    have E : y+latticeVector j=x := sub_add_cancel x (latticeVector j)
    have eq : v x=v y := by
      have p := original_periodic_actual_directional_jet coverAxis (torusLattice j)
        (Pre.read (prep z)) (fun w=>Pre.periodic (prep z) w j) n y
      change v (y+latticeVector j)=v y at p
      rwa [E] at p
    rw [periodize_chart_readback _ small (fun _=>support) 0 x j jIn]
    by_cases a : D'.activeSite y
    · have h := positive z hz y a
      have ky : (state (v x),x-latticeVector j)∈K := by rw [eq]; exact h.1
      have R := read (prep z) x j ky
      change S.read (law (prep z)) x=G (state (v x),y) (force (v x)) at R
      rw [eq] at R
      exact R.trans h.2
    · have H : force (v y)=0 :=
        (forcing z hz y jIn).trans (D'.original_prepared_cover_forcing_jet_zero_off_active Target z.2 n a)
      rw [←eq] at H
      exact (zeroForce (prep z) x H).trans (off y a).symm
  · rw [zeroOutside _ x xIn,periodize_zero_exterior _ c ρ (fun _=>support) 0 x xIn]

#print axioms original_actual_directional_jet_congr_germ
#print axioms ValidPackedDonor.original_prepared_cover_forcing_jet_zero_off_active
#print axioms ValidPackedDonor.original_fixed_donor_local_zero_off_active
#print axioms original_periodic_fixed_donor_kernel_readback
end SAQG.Sections.Gravity.Hamilton09
