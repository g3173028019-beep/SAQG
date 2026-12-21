import Gravity.Section09HamiltonNativePullbackPreparation
import Gravity.Section09HamiltonDirectForwardPreparation

/-! The exact inverse-Jacobian contraction is a usual smooth finite
superposition. Apply the ordinary compact-base theorem to the same
periodic inverse and already weighted physical target. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set
open scoped ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection

variable {A F Q M : Type*} [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [AddCommGroup Q] [Module ℝ Q] [UniformSpace Q]
  [AddCommGroup M] [Module ℝ M] [UniformSpace M]

def weightedRowsSample (S : RealTorusCinf (Fin 4) A) (T : PhysicalTarget F) (z : F×A) : F :=
  T.pack (fun x=>T.read z.1 (actualDeckAdvance S z.2 x))
    ((T.smooth z.1).comp (contDiff_id.add (S.smooth z.2)))
    (fun x k=>by rw [original_actual_deck_advance_equivariant,T.periodic])

theorem weightedRowsSample_exact (S : RealTorusCinf (Fin 4) A) (T : PhysicalTarget F)
    (z : F×A) (x : TorusCover) :
    T.read (weightedRowsSample S T z) x=T.read z.1 (actualDeckAdvance S z.2 x) :=
  congrFun (T.read_pack _ _ _) x

def inverseMetricRowKernel :
    ((JetSlot (Fin 4)→ℝ)×(HamiltonPhysicalRow→ℝ)) → HamiltonMetricRows→ℝ :=
  fun z i=>actualInversePullbackKernel (z.1,1,z.2) i.1 i.2

theorem inverseMetricRowKernel_smooth : ContDiff ℝ ∞ inverseMetricRowKernel := by
  apply contDiff_pi.mpr
  intro i
  exact (original_inverse_pullback_kernel_smooth_row i.1 i.2).comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

/-- Ordinary compact-base order-zero superposition for globally smooth
finite-dimensional kernels; no SAQG data occur in the rule. -/
def StandardGlobalFiniteSuperposition {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (S : RealTorusCinf I Q) (T : RealTorusCinf J F) (V : RealTorusCinf K M) : Prop :=
  ∀ (k : ((I→ℝ)×(J→ℝ))→K→ℝ), ContDiff ℝ ∞ k → ∀ f : Q×F→M,
    (∀ z x,V.read (f z) x=k (S.read z.1 x,T.read z.2 x)) →
    SmoothTameOn (productGrade S.grade T.grade) V.grade univ f

def periodicInverseMetricContraction (J : RealTorusCinf (JetSlot (Fin 4)) Q)
    (T : PhysicalTarget F) (V : RealTorusCinf HamiltonMetricRows M) (z : Q×F) : M :=
  V.pack (fun x=>inverseMetricRowKernel (J.read z.1 x,T.read z.2 x))
    (inverseMetricRowKernel_smooth.comp ((J.smooth z.1).prodMk (T.smooth z.2)))
    (fun x k=>by rw [J.periodic,T.periodic])

theorem periodicInverseMetricContraction_exact (J : RealTorusCinf (JetSlot (Fin 4)) Q)
    (T : PhysicalTarget F) (V : RealTorusCinf HamiltonMetricRows M) (z : Q×F) (x : TorusCover) :
    V.read (periodicInverseMetricContraction J T V z) x=
      inverseMetricRowKernel (J.read z.1 x,T.read z.2 x) :=
  congrFun (V.read_pack _ _ _) x

theorem original_prepared_inverse_metric_rows_jointly_tame
    (S : RealTorusCinf (Fin 4) A) (T : PhysicalTarget F)
    (J : RealTorusCinf (JetSlot (Fin 4)) Q) (V : RealTorusCinf HamiltonMetricRows M)
    (U : Set (F×A)) (oU : IsOpen U)
    (jet : StandardPeriodicFirstJet S J) (compose : StandardDeckComposition T S)
    (pr : SmoothTameOn (productGrade T.grade S.grade) S.grade U (Prod.snd : F×A→A))
    (before : StandardTameChain (productGrade T.grade S.grade) S.grade J.grade)
    (pair : StandardTamePair (productGrade T.grade S.grade) J.grade T.grade)
    (after : StandardTameChain (productGrade T.grade S.grade) (productGrade J.grade T.grade) V.grade)
    (rule : StandardGlobalFiniteSuperposition J T V) :
    SmoothTameOn (productGrade T.grade S.grade) V.grade U
      (fun z : F×A=>periodicInverseMetricContraction J T V
        (periodicFirstJetOf S J z.2,weightedRowsSample S T z)) := by
  have jT := before U univ Prod.snd (periodicFirstJetOf S J) oU isOpen_univ
    (mapsTo_univ _ _) pr (jet _ (periodicFirstJetOf_exact S J))
  have mT := compose U (weightedRowsSample S T) oU (fun z _ x=>weightedRowsSample_exact S T z x)
  have pT := pair U _ _ oU jT mT
  have cT := rule inverseMetricRowKernel inverseMetricRowKernel_smooth
    (periodicInverseMetricContraction J T V) (periodicInverseMetricContraction_exact J T V)
  exact after U univ _ _ oU isOpen_univ (mapsTo_univ _ _) pT cT

#print axioms original_prepared_inverse_metric_rows_jointly_tame
end SAQG.Sections.Gravity.Hamilton09
