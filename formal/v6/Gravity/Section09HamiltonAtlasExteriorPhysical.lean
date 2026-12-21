import Gravity.Section09HamiltonAtlasExteriorSlope
import Gravity.Section09HamiltonPackedNativeExteriorSlope
import Gravity.Section09HamiltonDirectForwardPhysical

/-! Exterior stability of the genuine local physical rows used by the
periodic atlas. The atlas selects a native representative using its
fixed partition; no artificial deck law for the unwrapped immersion
or for its native target fields is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Set Filter Metric
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.Smooth9.RingMask
variable {ι : Type*} {K : Set Coord}
variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

theorem original_atlas_native_physical_pair_exterior_constant
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (x : E) (k : F) (t : ℝ) (q : TorusCover) :
    packedActualPhysicalPair p X₀ (S.read (x+t • originalPackedExteriorCorrection S T k)) q =
      packedActualPhysicalPair p X₀ (S.read x) q := by
  obtain ⟨X,ψ⟩ := original_packed_native_exterior_keeps_true_fields S T X₀ id x k t
  change actualPackedImmersion S X₀ _=actualPackedImmersion S X₀ x at X
  change actualPackedCoordinates S id _=actualPackedCoordinates S id x at ψ
  change actualHamiltonPhysicalOutput p (actualPackedImmersion S X₀ _) (actualPackedCoordinates S id _)
    (hNormalizedSite q)=actualHamiltonPhysicalOutput p (actualPackedImmersion S X₀ x)
      (actualPackedCoordinates S id x) (hNormalizedSite q)
  rw [X,ψ]

private theorem actual_atlas_contains_active_native_chart
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (q : TorusCover)
    (sum : ∑ c∈N.charts,atlasWeight O N c q=1) :
    ∃ c∈N.charts,∃ l : Lattice,q-latticeVector l∈closedBall c.center c.bump.rOut ∧
      atlasWeight O N c q≠0 := by
  classical
  have h : ∃ c∈N.charts,atlasWeight O N c q≠0 := by
    by_contra h
    push Not at h
    have S : ∑ c∈N.charts,atlasWeight O N c q=0 := Finset.sum_eq_zero h
    exact zero_ne_one (S.symm.trans sum)
  obtain ⟨c,hc,hc'⟩ := h
  have H : q∈translates c.center c.bump.rOut := by
    by_contra h
    exact hc' (by simp [atlasWeight,periodicBump_zero O c q h])
  obtain ⟨l,hl⟩ := H
  exact ⟨c,hc,l,hl,hc'⟩

/-- Exact derivative of the actual forward map returned by the direct
physical atlas tame theorem. Its active readbacks are only needed
on the same open neighborhood as the forward proof. -/
theorem original_direct_packed_physical_atlas_exterior_slope
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (w : PhysicalTargetWeight)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (U : Set E) (oU : IsOpen U) (Φ : E→F) (P : E→TorusCover→HamiltonPhysicalRow→ℝ)
    (partition : ∀ q,w.value q≠0→∑ c∈N.charts,atlasWeight O N c q=1)
    (active : ∀ b∈U,∀ q,w.value q≠0→∀ c∈N.charts,∀ l : Lattice,
      q-latticeVector l∈closedBall c.center c.bump.rOut→atlasWeight O N c q≠0→
        encodeHamiltonPhysical (packedActualPhysicalPair p X₀ (S.read b) (q-latticeVector l))=P b q)
    (read : ∀ b∈U,∀ q,T.read (Φ b) q=w.value q • P b q+
        (1-w.value q) • packedForwardExteriorRead (S.read b q))
    (x : E) (hx : x∈U) (k : F) (q : TorusCover) (r : HamiltonPhysicalRow) :
    HasDerivAt (fun t : ℝ=>T.read (Φ (x+t • originalPackedExteriorCorrection S T k)) q r)
      ((1-w.value q)*T.read k q r) 0 := by
  let v:=originalPackedExteriorCorrection S T k
  let : IsTopologicalAddGroup E := S.graded.topologicalAdd
  let : ContinuousSMul ℝ E := S.graded.continuousSMul
  have rc : Continuous (fun t : ℝ=>x+t • v) := continuous_const.add (continuous_id.smul continuous_const)
  have at0 : U∈𝓝 (x+(0:ℝ) • v) := by simpa only [zero_smul,add_zero] using oU.mem_nhds hx
  have near : ∀ᶠ t : ℝ in 𝓝 0,x+t • v∈U := rc.continuousAt.tendsto at0
  have same (t : ℝ) (ht : x+t • v∈U) :
      w.value q * P (x+t • v) q r=w.value q * P x q r := by
    by_cases hw : w.value q=0
    · simp only [hw,zero_mul]
    obtain ⟨c,hc,l,hl,ww⟩:=actual_atlas_contains_active_native_chart O N q (partition q hw)
    have P0:=active x hx q hw c hc l hl ww
    have P1:=active (x+t • v) ht q hw c hc l hl ww
    have Q := original_atlas_native_physical_pair_exterior_constant S T p X₀ x k t (q-latticeVector l)
    rw [←P0,←P1,Q]
  let a:=w.value q * P x q r
  let b:=originalPackedExteriorRows S x q r
  have H := ((((hasDerivAt_id (0:ℝ)).mul_const (T.read k q r)).const_add b).const_mul
    (1-w.value q)).const_add a
  refine (by simpa only [id_eq,one_mul] using H :
    HasDerivAt (fun t : ℝ=>a+(1-w.value q)*(b+t*T.read k q r))
      ((1-w.value q)*T.read k q r) 0).congr_of_eventuallyEq ?_
  filter_upwards [near] with t ht
  rw [congrFun (read (x+t • v) ht q) r]
  change w.value q*P (x+t • v) q r+(1-w.value q)*originalPackedExteriorRows S (x+t • v) q r=_
  rw [same t ht,original_packed_exterior_path_outside]

/-- The same conclusion stated directly for the actual filled periodic
kernel, retaining an arbitrary supported smooth extension that agrees
with the native coefficient on the active jets of the common domain. -/
theorem original_periodic_atlas_exterior_slope_from_active_physical_rows
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (w : PhysicalTargetWeight)
    (p : ChartParameters) (X₀ : MovingInput→MovingInput) (U : Set E) (oU : IsOpen U)
    (C : NativeMaskChart O→ForwardAtlasKernel) (Φ : E→F)
    (read : ∀ b∈U,∀ q,T.read (Φ b) q=periodicFilledForwardKernel O N w C
      (periodicAtlasActualJetPair S b q,q))
    (active : ∀ b∈U,∀ q,w.value q≠0→∀ c∈N.charts,∀ l : Lattice,
      originalNativeTargetWeight O N c (q-latticeVector l)≠0→
      C c (periodicAtlasActualJetPair S b q,q-latticeVector l)=
        encodeHamiltonPhysical (packedActualPhysicalPair p X₀ (S.read b) (q-latticeVector l)))
    (x : E) (hx : x∈U) (k : F) (q : TorusCover) (r : HamiltonPhysicalRow) :
    HasDerivAt (fun t : ℝ=>T.read (Φ (x+t • originalPackedExteriorCorrection S T k)) q r)
      ((1-w.value q)*T.read k q r) 0 := by
  let v:=originalPackedExteriorCorrection S T k
  let : IsTopologicalAddGroup E := S.graded.topologicalAdd
  let : ContinuousSMul ℝ E := S.graded.continuousSMul
  have rc : Continuous (fun t : ℝ=>x+t • v) := continuous_const.add (continuous_id.smul continuous_const)
  have at0 : U∈𝓝 (x+(0:ℝ) • v) := by simpa only [zero_smul,add_zero] using oU.mem_nhds hx
  have near : ∀ᶠ t : ℝ in 𝓝 0,x+t • v∈U := rc.continuousAt.tendsto at0
  refine original_actual_periodic_atlas_exterior_slope_of_native_agreement
    S T O N w C Φ x k q r (near.mono (fun t ht=>read (x+t • v) ht q)) ?_
  refine near.mono (fun t ht hw c hc l wl=>?_ )
  rw [active (x+t • v) ht q hw c hc l wl,active x hx q hw c hc l wl]
  exact congrArg encodeHamiltonPhysical
    (original_atlas_native_physical_pair_exterior_constant S T p X₀ x k t (q-latticeVector l))

#print axioms original_atlas_native_physical_pair_exterior_constant
#print axioms original_direct_packed_physical_atlas_exterior_slope
#print axioms original_periodic_atlas_exterior_slope_from_active_physical_rows
end SAQG.Sections.Gravity.Hamilton09
