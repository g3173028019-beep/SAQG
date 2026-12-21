import Gravity.Section09HamiltonDirectForwardPreparation
import Gravity.Section09HamiltonPackedCarrier
import Gravity.Section09MovingTargetAtlas
import Gravity.Section09HamiltonSplitInverse

/-! Finite smooth native coefficients are supported and periodized
before applying the standard compact-base order-zero operator. The
one exterior block is inserted once, independently of the partition. -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 1200
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.Smooth9.RingMask

abbrev ForwardJetPair := (JetSlot PackedSectionSlot→ℝ)×(JetSlot PackedSectionSlot→ℝ)
abbrev ForwardAtlasKernel := ForwardJetPair×TorusCover→HamiltonPhysicalRow→ℝ

variable {ι : Type*} {K : Set Coord}
variable {E Q A Y : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup Q] [Module ℝ Q] [UniformSpace Q]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y]

def nativeSupportedForwardKernel (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K)
    (C : NativeMaskChart O) (F : ForwardAtlasKernel) : ForwardAtlasKernel :=
  fun z=>originalNativeTargetWeight O N C z.2 • F z

private theorem nativeSupportedForwardKernel_zero (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K)
    (C : NativeMaskChart O) (F : ForwardAtlasKernel) (a : ForwardJetPair) {x : Coord}
    (hx : x∉closedBall C.center C.bump.rOut) :
    nativeSupportedForwardKernel O N C F (a,x)=0 := by
  have w : originalNativeTargetWeight O N C x=0 :=
    Function.notMem_support.mp (fun h=>hx (original_native_target_weight_closed_support O N C
      (subset_tsupport _ h)))
  simp [nativeSupportedForwardKernel,w]

def periodicFilledForwardKernel (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K)
    (χ : PhysicalTargetWeight) (F : NativeMaskChart O→ForwardAtlasKernel) : ForwardAtlasKernel :=
  fun z=>χ.value z.2 •
    (∑ C∈N.charts,periodize (nativeSupportedForwardKernel O N C (F C)) z) +
    (1-χ.value z.2) • (fun r=>z.1.1 (none,.inr r))

theorem original_periodic_filled_forward_kernel_smooth (O : ι→Set Coord)
    (N : FiniteNativeMaskAtlas O K) (χ : PhysicalTargetWeight)
    (F : NativeMaskChart O→ForwardAtlasKernel)
    (s : ∀ C∈N.charts,ContDiff ℝ ∞ (F C)) :
    ContDiff ℝ ∞ (periodicFilledForwardKernel O N χ F) := by
  have Hw : ContDiff ℝ ∞ (fun z : ForwardJetPair×TorusCover=>χ.value z.2) :=
    χ.smooth.comp contDiff_snd
  have H (C : NativeMaskChart O) (hC : C∈N.charts) :
      ContDiff ℝ ∞ (periodize (nativeSupportedForwardKernel O N C (F C))) :=
    periodize_smooth (nativeSupportedForwardKernel O N C (F C)) C.center C.bump.rOut
      (((original_native_target_weight_smooth O N C).comp contDiff_snd).smul (s C hC))
      (fun a x h=>nativeSupportedForwardKernel_zero O N C (F C) a h)
  have E : ContDiff ℝ ∞ (fun z : ForwardJetPair×TorusCover=>
      fun r : HamiltonPhysicalRow=>z.1.1 (none,.inr r)) := by
    apply contDiff_pi.mpr
    intro r
    exact (contDiff_apply ℝ (fun _ : JetSlot PackedSectionSlot=>ℝ) (none,.inr r)).comp contDiff_fst.fst
  exact (Hw.smul (ContDiff.sum H)).add ((contDiff_const.sub Hw).smul E)

theorem original_periodic_filled_forward_kernel_deck (O : ι→Set Coord)
    (N : FiniteNativeMaskAtlas O K) (χ : PhysicalTargetWeight) (F : NativeMaskChart O→ForwardAtlasKernel)
    (a : ForwardJetPair) (x : Coord) (k : Lattice) :
    periodicFilledForwardKernel O N χ F (a,x+torusLattice k) =
      periodicFilledForwardKernel O N χ F (a,x) := by
  unfold periodicFilledForwardKernel
  rw [χ.periodic]
  have h (C : NativeMaskChart O) :
      periodize (nativeSupportedForwardKernel O N C (F C)) (a,x+torusLattice k) =
      periodize (nativeSupportedForwardKernel O N C (F C)) (a,x) :=
    periodize_periodic _ k a x
  simp only [h]

/-- Ordinary smooth tame superposition with a smooth finite-dimensional
position-dependent coefficient on the compact torus (Hamilton II.2).
The abstract gate does not mention a physical field, a cutoff, or SAQG. -/
def StandardPeriodicBasePairSuperposition
    (T : RealTorusCinf (JetSlot PackedSectionSlot) Q) (Y₀ : RealTorusCinf HamiltonPhysicalRow Y) : Prop :=
  ∀ (K : ForwardAtlasKernel), ContDiff ℝ ∞ K →
    (∀ a x k,K (a,x+torusLattice k)=K (a,x)) →
    ∀ f : Q×Q→Y,
      (∀ z x,Y₀.read (f z) x=K ((T.read z.1 x,T.read z.2 x),x)) →
      SmoothTameOn (productGrade T.grade T.grade) Y₀.grade univ f

def periodicForwardPost (T : RealTorusCinf (JetSlot PackedSectionSlot) Q)
    (Y₀ : RealTorusCinf HamiltonPhysicalRow Y)
    (K : ForwardAtlasKernel) (ks : ContDiff ℝ ∞ K)
    (kd : ∀ a x k,K (a,x+torusLattice k)=K (a,x)) (z : Q×Q) : Y :=
  Y₀.pack (fun x=>K ((T.read z.1 x,T.read z.2 x),x))
    (ks.comp (((T.smooth z.1).prodMk (T.smooth z.2)).prodMk contDiff_id))
    (fun x k=>by rw [T.periodic,T.periodic,kd])

theorem periodicForwardPost_exact (T : RealTorusCinf (JetSlot PackedSectionSlot) Q)
    (Y₀ : RealTorusCinf HamiltonPhysicalRow Y)
    (K : ForwardAtlasKernel) (ks : ContDiff ℝ ∞ K)
    (kd : ∀ a x k,K (a,x+torusLattice k)=K (a,x)) (z : Q×Q) (x : TorusCover) :
    Y₀.read (periodicForwardPost T Y₀ K ks kd z) x=K ((T.read z.1 x,T.read z.2 x),x) :=
  congrFun (Y₀.read_pack _ _ _) x

theorem original_direct_periodic_filled_forward_tame
    (S : RealTorusCinf PackedSectionSlot E) (T : RealTorusCinf (JetSlot PackedSectionSlot) Q)
    (A₀ : RealTorusCinf (Fin 4) A) (Y₀ : RealTorusCinf HamiltonPhysicalRow Y)
    (axial : (PackedSectionSlot→ℝ)→ₗ[ℝ](Fin 4→ℝ))
    (jet : StandardPeriodicFirstJet S T) (line : StandardLinearTorusRoute S A₀)
    (comp : StandardDeckComposition T A₀)
    (pair : StandardTamePair S.grade T.grade A₀.grade)
    (chain : StandardTameChain S.grade (productGrade T.grade A₀.grade) T.grade)
    (finish : StandardTamePair S.grade T.grade T.grade)
    (compose : StandardTameChain S.grade (productGrade T.grade T.grade) Y₀.grade)
    (superpose : StandardPeriodicBasePairSuperposition T Y₀)
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (χ : PhysicalTargetWeight)
    (F : NativeMaskChart O→ForwardAtlasKernel) (s : ∀ C∈N.charts,ContDiff ℝ ∞ (F C)) :
    ∃ Φ : E→Y,SmoothTameOn S.grade Y₀.grade univ Φ ∧
      ∀ a x,Y₀.read (Φ a) x=periodicFilledForwardKernel O N χ F
        ((actualFirstJet (S.read a) x,actualFirstJet (S.read a) (x+axial (S.read a x))),x) := by
  let K := periodicFilledForwardKernel O N χ F
  have Ks := original_periodic_filled_forward_kernel_smooth O N χ F s
  have Kd := original_periodic_filled_forward_kernel_deck O N χ F
  let W := preparedActualForwardJets S T A₀ axial
  let P := periodicForwardPost T Y₀ K Ks Kd
  have t := original_prepared_periodic_forward_jets_tame S T A₀ axial jet line comp pair chain finish
  have postT := superpose K Ks Kd P (periodicForwardPost_exact T Y₀ K Ks Kd)
  refine ⟨P ∘ W,compose univ univ W P isOpen_univ isOpen_univ (mapsTo_univ _ _) t postT,?_⟩
  intro a x
  obtain ⟨H,V⟩ := original_prepared_periodic_forward_uses_both_actual_jets S T A₀ axial a x
  change Y₀.read (P (W a)) x=_
  rw [show Y₀.read (P (W a)) x=K ((T.read (W a).1 x,T.read (W a).2 x),x)
    from periodicForwardPost_exact T Y₀ K Ks Kd (W a) x,H,V]

theorem original_periodic_filled_forward_readback
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (χ : PhysicalTargetWeight)
    (F : NativeMaskChart O→ForwardAtlasKernel) (a : ForwardJetPair) (x : Coord)
    (P : HamiltonPhysicalRow→ℝ)
    (partition : χ.value x≠0→∑ C∈N.charts,atlasWeight O N C x=1)
    (physical : χ.value x≠0→∀ C∈N.charts,∀ k : Lattice,
      x-latticeVector k∈closedBall C.center C.bump.rOut →
      atlasWeight O N C x≠0→ F C (a,x-latticeVector k)=P) :
    periodicFilledForwardKernel O N χ F (a,x)=
      χ.value x • P+(1-χ.value x) • (fun r=>a.1 (none,.inr r)) := by
  by_cases w : χ.value x=0
  · simp [periodicFilledForwardKernel,w]
  have W (C : NativeMaskChart O) (hC : C∈N.charts) :
      periodize (nativeSupportedForwardKernel O N C (F C)) (a,x)=atlasWeight O N C x • P := by
    by_cases h : x∈translates C.center C.bump.rOut
    · obtain ⟨k,hk⟩ := h
      have E := original_native_target_weight_periodizes_exactly O N C 0 x
      have E₀ : ∀ p : ℝ,∀ y,y∉closedBall C.center C.bump.rOut →
          (fun z : ℝ×Coord=>originalNativeTargetWeight O N C z.2) (p,y)=0 :=
        fun _ y hy=>Function.notMem_support.mp (fun z=>hy
          (original_native_target_weight_closed_support O N C (subset_tsupport _ z)))
      rw [periodize_chart_readback _ C.small E₀ 0 x k hk] at E
      rw [periodize_chart_readback _ C.small
        (fun p y h=>nativeSupportedForwardKernel_zero O N C (F C) p h) a x k hk]
      change originalNativeTargetWeight O N C (x-latticeVector k) • F C (a,x-latticeVector k)=_
      rw [E]
      by_cases q : atlasWeight O N C x=0
      · simp [q]
      · rw [physical w C hC k hk q]
    · rw [periodize_zero_exterior _ _ _ (fun p y h=>nativeSupportedForwardKernel_zero O N C (F C) p h)
        a x h]
      simp [atlasWeight,periodicBump_zero O C x h]
  unfold periodicFilledForwardKernel
  rw [Finset.sum_congr rfl W,←Finset.sum_smul,
    partition w,one_smul]

/-- The range of a periodic cutoff lies in the lattice saturation of the
native inner tube; only a representative needs to lie in a native ball. -/
theorem original_direct_forward_periodic_partition_of_representative
    (O : ι→Set Coord) (N : FiniteNativeMaskAtlas O K) (x : Coord)
    (rep : ∃ k : Lattice, x-latticeVector k∈⋃ C∈N.charts,C.inner O) :
    ∑ C∈N.charts,atlasWeight O N C x=1 := by
  obtain ⟨k,hk⟩ := rep
  have h := (atlas_no_exterior_on_inner_cover O N (x-latticeVector k) hk).2
  have eq (C : NativeMaskChart O) (_ : C∈N.charts) :
      atlasWeight O N C x=atlasWeight O N C (x-latticeVector k) := by
    have V := (atlasWeights_periodic O N k (x-latticeVector k)).1 C
    rwa [sub_add_cancel] at V
  exact (Finset.sum_congr rfl eq).trans h

#print axioms original_direct_forward_periodic_partition_of_representative
#print axioms original_periodic_filled_forward_kernel_smooth
#print axioms original_periodic_filled_forward_kernel_deck
#print axioms original_direct_periodic_filled_forward_tame
#print axioms original_periodic_filled_forward_readback
end SAQG.Sections.Gravity.Hamilton09
