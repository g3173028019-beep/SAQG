import Gravity.Section09HamiltonAtlasExteriorJets

/-! The periodic atlas calculation is made after periodizing the
supported native interior coefficients. No raw field is extended
periodically in the artificial transverse lattice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Filter
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.Smooth9.RingMask

variable {ι : Type*} {K : Set Coord}

theorem original_periodic_atlas_same_native_window_sum
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K)
    (F : NativeMaskChart O→ForwardAtlasKernel) (a b : ForwardJetPair) (q : Coord)
    (agree : ∀ C∈N.charts,∀ l : Lattice,
      originalNativeTargetWeight O N C (q-latticeVector l)≠0→
      F C (a,q-latticeVector l)=F C (b,q-latticeVector l)) :
    (∑ C∈N.charts,periodize (nativeSupportedForwardKernel O N C (F C)) (a,q))=
      ∑ C∈N.charts,periodize (nativeSupportedForwardKernel O N C (F C)) (b,q) := by
  apply Finset.sum_congr rfl
  intro C hC
  unfold periodize
  apply finsum_congr
  intro l
  change originalNativeTargetWeight O N C (q-latticeVector l) • F C (a,q-latticeVector l)=
    originalNativeTargetWeight O N C (q-latticeVector l) • F C (b,q-latticeVector l)
  by_cases h : originalNativeTargetWeight O N C (q-latticeVector l)=0
  · simp only [h,zero_smul]
  · rw [agree C hC l h]

theorem original_atlas_exterior_change_of_same_native_values
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (χ : PhysicalTargetWeight)
    (F : NativeMaskChart O→ForwardAtlasKernel) (a b : ForwardJetPair) (q : Coord)
    (agree : χ.value q≠0→∀ C∈N.charts,∀ l : Lattice,
      originalNativeTargetWeight O N C (q-latticeVector l)≠0→
      F C (a,q-latticeVector l)=F C (b,q-latticeVector l)) (r : HamiltonPhysicalRow) :
    periodicFilledForwardKernel O N χ F (a,q) r=
      periodicFilledForwardKernel O N χ F (b,q) r+
        (1-χ.value q)*(a.1 (none,.inr r)-b.1 (none,.inr r)) := by
  by_cases hw : χ.value q=0
  · simp [periodicFilledForwardKernel,hw]
  have W := original_periodic_atlas_same_native_window_sum O N F a b q (agree hw)
  simp only [periodicFilledForwardKernel,Pi.add_apply,Pi.smul_apply,smul_eq_mul,W]
  ring

variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

def periodicAtlasActualJetPair (S : RealTorusCinf PackedSectionSlot E)
    (x : E) (q : TorusCover) : ForwardJetPair :=
  (actualFirstJet (S.read x) q,
    actualFirstJet (S.read x) (packedNativeAxialCover (S.read x) q))

theorem original_actual_periodic_atlas_exterior_slope_of_native_agreement
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (w : PhysicalTargetWeight)
    (C : NativeMaskChart O→ForwardAtlasKernel) (Φ : E→F)
    (x : E) (k : F) (q : TorusCover) (r : HamiltonPhysicalRow)
    (read : ∀ᶠ t in 𝓝 (0:ℝ),T.read (Φ (x+t • originalPackedExteriorCorrection S T k)) q =
      periodicFilledForwardKernel O N w C
        (periodicAtlasActualJetPair S (x+t • originalPackedExteriorCorrection S T k) q,q))
    (agree : ∀ᶠ t in 𝓝 (0:ℝ),w.value q≠0→∀ c∈N.charts,∀ l : Lattice,
      originalNativeTargetWeight O N c (q-latticeVector l)≠0→
      C c (periodicAtlasActualJetPair S (x+t • originalPackedExteriorCorrection S T k) q,q-latticeVector l)=
      C c (periodicAtlasActualJetPair S x q,q-latticeVector l)) :
    HasDerivAt (fun t : ℝ=>T.read (Φ (x+t • originalPackedExteriorCorrection S T k)) q r)
      ((1-w.value q)*T.read k q r) 0 := by
  let base:=periodicFilledForwardKernel O N w C (periodicAtlasActualJetPair S x q,q) r
  let v:=originalPackedExteriorCorrection S T k
  have h := ((hasDerivAt_id (0:ℝ)).mul_const ((1-w.value q)*T.read k q r)).const_add base
  refine (by simpa only [id_eq,one_mul] using h :
    HasDerivAt (fun t : ℝ=>base+t*((1-w.value q)*T.read k q r))
      ((1-w.value q)*T.read k q r) 0).congr_of_eventuallyEq ?_
  filter_upwards [read,agree] with t ht ha
  rw [congrFun ht r,original_atlas_exterior_change_of_same_native_values O N w C _ _ q ha r]
  change base+(1-w.value q)*(originalPackedExteriorRows S (x+t • v) q r-
    originalPackedExteriorRows S x q r)=_
  rw [original_packed_exterior_path_outside]
  ring

theorem original_actual_periodic_atlas_exterior_slope
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (w : PhysicalTargetWeight)
    (C : NativeMaskChart O→ForwardAtlasKernel) (Φ : E→F)
    (independent : ∀ c∈N.charts,atlasExteriorIndependent (C c))
    (x : E) (k : F) (q : TorusCover) (r : HamiltonPhysicalRow)
    (read : ∀ᶠ t in 𝓝 (0:ℝ),T.read (Φ (x+t • originalPackedExteriorCorrection S T k)) q =
      periodicFilledForwardKernel O N w C
        (periodicAtlasActualJetPair S (x+t • originalPackedExteriorCorrection S T k) q,q)) :
    HasDerivAt (fun t : ℝ=>T.read (Φ (x+t • originalPackedExteriorCorrection S T k)) q r)
      ((1-w.value q)*T.read k q r) 0 := by
  refine original_actual_periodic_atlas_exterior_slope_of_native_agreement S T O N w C Φ x k q r read ?_
  exact Eventually.of_forall fun t _ c hc l _=>by
    rw [←independent c hc (periodicAtlasActualJetPair S (x+t • originalPackedExteriorCorrection S T k) q,
      q-latticeVector l),←independent c hc (periodicAtlasActualJetPair S x q,q-latticeVector l)]
    exact congrArg (C c) (original_actual_atlas_exterior_axis_jet_pair S T x k t q (q-latticeVector l))

#print axioms original_periodic_atlas_same_native_window_sum
#print axioms original_atlas_exterior_change_of_same_native_values
#print axioms original_actual_periodic_atlas_exterior_slope_of_native_agreement
#print axioms original_actual_periodic_atlas_exterior_slope
end SAQG.Sections.Gravity.Hamilton09
