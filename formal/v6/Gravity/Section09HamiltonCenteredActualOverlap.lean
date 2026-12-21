import Gravity.Section09HamiltonAngularOverlapGuard
import Gravity.Section09HamiltonRingCenteredAtlas

/-! On actual ring-centered stopping charts, two representatives of the
same point can differ by at most one physical angular turn. Two valid
sites suffice; no hypothetical regularity on artificial spatial decks
or throughout an angular extension is used. -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask

theorem original_normalized_ring_center_angle {c : Coord} (hc : c∈normalizedRing) :
    c 3∈Icc (0:ℝ) 1 := by
  obtain ⟨⟨a,y⟩,hy,rfl⟩ := hc
  have yB : y∈Icc (0:ℝ) (2*Real.pi) := hy.2
  change y/(2*Real.pi)∈Icc (0:ℝ) 1
  refine ⟨div_nonneg yB.1 (by positivity [Real.pi_pos]),?_⟩
  exact (div_le_iff₀ (by positivity [Real.pi_pos])).mpr (by simpa using yB.2)

variable {ι : Type*} {O : ι→Set Coord}

theorem original_ring_centered_all_rep_bounds (C : NativeMaskChart O)
    (hc : C.center∈normalizedRing) {q : Coord}
    (hq : q∈closedBall C.center C.bump.rOut) :
    (∀ i : Fin 4,i≠3→ |q i|<(1:ℝ)/2) ∧ -(1:ℝ)/2<q 3 ∧ q 3<3/2 := by
  have s : ‖q-C.center‖ ≤ C.bump.rOut := by rwa [←dist_eq_norm]
  have R (i : Fin 4) : |q i-C.center i|<(1:ℝ)/2 := by
    have h := ((norm_le_pi_norm (q-C.center) i).trans s).trans_lt C.small
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using h
  have angle := original_normalized_ring_center_angle hc
  obtain ⟨h₀,h₁⟩ := abs_lt.mp (R 3)
  exact ⟨fun i hi=>by simpa only [normalizedRing_nonangular_center_zero hc i hi,sub_zero] using R i,
    by linarith [angle.1],by linarith [angle.2]⟩

theorem original_ring_centered_at_most_one_angular_overlap (C D : NativeMaskChart O)
    (c : C.center∈normalizedRing) (d : D.center∈normalizedRing)
    (x : Coord) (k l : Lattice)
    (hk : x-latticeVector k∈closedBall C.center C.bump.rOut)
    (hl : x-latticeVector l∈closedBall D.center D.bump.rOut) :
    let q := x-latticeVector k
    let q' := x-latticeVector l
    q=q' ∨ q+angularCoverTranslation=q' ∨ q'+angularCoverTranslation=q := by
  let q := x-latticeVector k
  let q' := x-latticeVector l
  obtain ⟨h₀,q₀,q₁⟩ := original_ring_centered_all_rep_bounds C c hk
  obtain ⟨h₁,qr₀,qr₁⟩ := original_ring_centered_all_rep_bounds D d hl
  have E : q'=q+(k 3-l 3) • angularCoverTranslation :=
    angular_only_deck_of_two_lateral_representatives x k l h₀ h₁
  have ang : q' 3=q 3+((k 3-l 3 : ℤ):ℝ) := by
    simpa [angularCoverTranslation,zsmul_eq_mul] using congrFun E 3
  have lo : (-2:ℤ)<k 3-l 3 := by exact_mod_cast (show (-2:ℝ)<((k 3-l 3:ℤ):ℝ) by change -(1:ℝ)/2<q 3 at q₀; change q' 3<3/2 at qr₁; linarith)
  have hi : k 3-l 3 < (2:ℤ) := by exact_mod_cast (show ((k 3-l 3:ℤ):ℝ)<2 by change q 3<3/2 at q₁; change -(1:ℝ)/2<q' 3 at qr₀; linarith)
  have three : k 3-l 3 = 0 ∨ k 3-l 3 = 1 ∨ k 3-l 3 = -1 := by omega
  rcases three with J|J|J
  · left
    simpa only [J,zero_zsmul,add_zero] using E.symm
  · right; left
    simpa only [J,one_zsmul] using E.symm
  · right; right
    change q' + angularCoverTranslation = q
    rw [E,J,neg_zsmul,one_zsmul]
    abel

theorem original_ring_centered_physical_overlap_from_two_valid_sites
    (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (f : PackedForwardField) (sf : ContDiff ℝ ∞ f)
    (F : Function.Periodic f angularCoverTranslation)
    (C D : NativeMaskChart O) (c : C.center∈normalizedRing) (d : D.center∈normalizedRing)
    (x : Coord) (k l : Lattice)
    (hk : x-latticeVector k∈closedBall C.center C.bump.rOut)
    (hl : x-latticeVector l∈closedBall D.center D.bump.rOut)
    (R R' : MovingInput→CorrectionBackgroundProfile) (V V' : Set MovingInput)
    (a : (currentPackedForwardSite p X₀ f R).Valid V)
    (b : (currentPackedForwardSite p X₀ f R').Valid V')
    (q : hNormalizedSite (x-latticeVector k)∈V)
    (r : hNormalizedSite (packedNativeAxialCover f (x-latticeVector k))∈V)
    (q' : hNormalizedSite (x-latticeVector l)∈V')
    (r' : hNormalizedSite (packedNativeAxialCover f (x-latticeVector l))∈V')
    (reference : ∀ y : Coord,
      y∈closedBall C.center C.bump.rOut ∨ y∈closedBall D.center D.bump.rOut →
      (∀ᶠ z in 𝓝 (hNormalizedSite y), X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)) ∧
      (∀ᶠ z in 𝓝 (hNormalizedSite (packedNativeAxialCover f y)),
        X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z))) :
    packedActualPhysicalPair p X₀ f (x-latticeVector k)=packedActualPhysicalPair p X₀ f (x-latticeVector l) := by
  let t := x-latticeVector k
  let s := x-latticeVector l
  have mkGuard (w : Coord) (R₀ : MovingInput→CorrectionBackgroundProfile) (W : Set MovingInput)
      (H : (currentPackedForwardSite p X₀ f R₀).Valid W) (wq : hNormalizedSite w∈W)
      (wr : hNormalizedSite (packedNativeAxialCover f w)∈W)
      (hc : w∈closedBall C.center C.bump.rOut ∨ w∈closedBall D.center D.bump.rOut) :
      PackedActualAngularTraceAt p X₀ f w := by
    obtain ⟨h₀,h₁⟩ := reference w hc
    exact actual_packed_overlap_trace_guard_from_same_valid_sites p X₀ f R₀ w W H sf wq
      (by simpa only [original_Hamilton_normalized_moved_site] using wr) h₀
      (by simpa only [original_Hamilton_normalized_moved_site] using h₁)
  have e := original_ring_centered_at_most_one_angular_overlap C D c d x k l hk hl
  change t=s ∨ t+angularCoverTranslation=s ∨ s+angularCoverTranslation=t at e
  change packedAngularOverlapPair p X₀ f t=packedAngularOverlapPair p X₀ f s
  rcases e with e|e|e
  · rw [e]
  · rw [←e]
    exact (packed_actual_angular_trace_one_step p X₀ f F t (mkGuard t R V a q r (.inl hk))).symm
  · rw [←e]
    exact packed_actual_angular_trace_one_step p X₀ f F s (mkGuard s R' V' b q' r' (.inr hl))

private theorem continuous_readLiftedPhysicalSite : Continuous readLiftedPhysicalSite := by
  have sp : Continuous (fun q : Spacetime=>![q.1,q.2.1,q.2.2.1]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd.fst
    · exact continuous_snd.snd.fst
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3=>ℝ)).comp sp).prodMk continuous_snd.snd.snd

/-- The actual reference chart lifts the original CK history. On its
real open strip, the original twisted return gives the two needed
ordinary germs by restricting the site, not the formal coefficient. -/
theorem original_hActualHistory_reference_angular_germ
    (f₀ : LiftedTube→FieldOffsets) {W : Set LiftedTube} (oW : IsOpen W)
    (returnLaw : ∀ v∈W,f₀ (materialAngularDeck v)=originalRegisteredOffsetTwist (f₀ v))
    {q : MovingInput} (hq : readLiftedPhysicalSite q.1∈W) :
    ∀ᶠ z in 𝓝 q, hActualHistory f₀ (z+angularPhysicalTranslation)=registeredDeck (hActualHistory f₀ z) := by
  have C : Continuous (fun z : MovingInput=>readLiftedPhysicalSite z.1) :=
    continuous_readLiftedPhysicalSite.comp continuous_fst
  have qW : ∀ᶠ z in 𝓝 q,readLiftedPhysicalSite z.1∈W :=
    C.continuousAt.eventually (oW.mem_nhds hq)
  filter_upwards [qW] with z zW
  have M : (z+angularPhysicalTranslation).1=physicalAngularDeck z.1 := by
    rcases z with ⟨⟨t,x,v,y⟩,a⟩
    simp [angularPhysicalTranslation,physicalAngularDeck,Prod.add_def]
  have A := registered_physical_site_deck (readLiftedPhysicalSite z.1)
  rw [physical_site_readLifted] at A
  have L : readLiftedPhysicalSite (z+angularPhysicalTranslation).1 =
      materialAngularDeck (readLiftedPhysicalSite z.1) := by
    rw [M,←A,readLifted_physical_site]
  unfold hActualHistory
  rw [L]
  exact original_actual_history_input_has_deck (returnLaw _ zW)

#print axioms original_hActualHistory_reference_angular_germ
#print axioms original_ring_centered_at_most_one_angular_overlap
#print axioms original_ring_centered_physical_overlap_from_two_valid_sites
end SAQG.Sections.Gravity.Hamilton09
