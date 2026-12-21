import Gravity.Section09HamiltonTameCalculus
import Gravity.Section09HamiltonForwardPair
import Gravity.Section09HamiltonForwardSmoothTable

/-! The actual forward half of the cited Hamilton application. The
moved X jet is composed on the periodic torus, the fixed block
supplies the independent unmoved mark/Jacobian/exterior/cutoff, and
the same literal finite coefficient is applied to the combined table.
This does not assert smooth tameness of the distinct right inverse. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Matrix
open scoped Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.QuietAnalyticMeridian SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark nativeRawMetricJetValue

def assembleActualHamiltonSlots (m : HamiltonMetricSlot→ℝ) (a : HamiltonForwardSlot→ℝ) :
    HamiltonForwardSlot→ℝ
  | .movedX k => m k
  | .jac k => a (.jac k)
  | .nativeMark k => a (.nativeMark k)
  | .exterior k => a (.exterior k)
  | .exteriorMark => a .exteriorMark
  | .window => a .window

def readHamiltonPair (w : MaterialSmallMatrix×ℝ) : Option HamiltonMetricRows→ℝ
  | none => w.2
  | some (i,j) => w.1 i j

theorem original_Hamilton_read_paired_output (p : ChartParameters)
    (a : HamiltonForwardSlot→ℝ) (r : Option HamiltonMetricRows) :
    readHamiltonPair (nativeHamiltonPairedOutput p a) r=nativeHamiltonForwardRow p r a := by
  cases r with
  | none => rfl
  | some r =>
    obtain ⟨i,j⟩ := r
    rfl

structure OriginalHamiltonKernelDomain (p : ChartParameters) (a : HamiltonForwardSlot→ℝ) : Prop where
  metric : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p)
    (hDecode (fun b=>a (.movedX (none,b))))
  radius : AnalyticAt ℝ (movingRadius p) (hMarkJet a).1.1
  azimuth : AnalyticAt ℝ movingAzimuth (hMarkJet a).1.1
  height : AnalyticAt ℝ (literalMovingHeight p) (hMarkJet a).1.1
  compactField : AnalyticAt ℝ (movingU p) (hMarkJet a).1.1
  compactInverse : AnalyticAt ℝ (movingInv p) (hMarkJet a).1.1
  positiveMark : 0<normSq p.κ (lieRate (movingU p) (movingInv p) (hMarkJet a).1.2 (hMarkJet a).1.1)

variable {K : Type*} [Fintype K]

def originalHamiltonKernel (p : ChartParameters) (row : K→Option HamiltonMetricRows)
    (z : (HamiltonMetricSlot→ℝ)×(HamiltonForwardSlot→ℝ)) : K→ℝ :=
  fun k=>nativeHamiltonForwardRow p (row k) (assembleActualHamiltonSlots z.1 z.2)

private theorem assembled_slots_contDiff :
    ContDiff ℝ ∞
      (fun z : (HamiltonMetricSlot→ℝ)×(HamiltonForwardSlot→ℝ)=>assembleActualHamiltonSlots z.1 z.2) := by
  apply contDiff_pi.mpr
  intro k
  cases k
  all_goals
    first
      | exact (contDiff_apply ℝ _ _).comp contDiff_fst
      | exact (contDiff_apply ℝ _ _).comp contDiff_snd

theorem original_Hamilton_kernel_smooth_on_actual_finite_range
    (p : ChartParameters) (row : K→Option HamiltonMetricRows)
    (O : Set ((HamiltonMetricSlot→ℝ)×(HamiltonForwardSlot→ℝ)))
    (reg : ∀ z∈O, OriginalHamiltonKernelDomain p (assembleActualHamiltonSlots z.1 z.2)) :
    ContDiffOn ℝ ∞ (originalHamiltonKernel p row) O := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro k
  change ContDiffAt ℝ ∞ (nativeHamiltonForwardRow p (row k) ∘
    fun z=>assembleActualHamiltonSlots z.1 z.2) z
  have h := reg z hz
  let a := assembleActualHamiltonSlots z.1 z.2
  have ht : ContDiffAt ℝ ∞ (nativeHamiltonForwardRow p (row k)) a := by
    cases hrow : row k with
    | none =>
      simpa only [nativeHamiltonForwardRow] using
        original_Hamilton_mark_coefficient_smooth p a h.radius h.azimuth h.height
          h.compactField h.compactInverse h.positiveMark
    | some ij =>
      obtain ⟨i,j⟩ := ij
      simpa only [nativeHamiltonForwardRow] using
        original_Hamilton_metric_coefficient_smooth p a i j h.metric
  exact ht.comp z assembled_slots_contDiff.contDiffAt

section Model
variable {I X M V A Y : Type*} [Fintype I]
variable [AddCommGroup X] [Module ℝ X] [UniformSpace X]
variable [AddCommGroup M] [Module ℝ M] [UniformSpace M]
variable [AddCommGroup V] [Module ℝ V] [UniformSpace V]
variable [AddCommGroup A] [Module ℝ A] [UniformSpace A]
variable [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y]

/-- Use the physical finite-domain tests to certify the post-operator.
No smoothness or tame post-operator hypothesis is hidden here. -/
def original_Hamilton_post_coefficient_of_native_domain
    (Q : RealTorusCinf HamiltonMetricSlot M) (N : RealTorusCinf HamiltonForwardSlot V)
    (Y₀ : RealTorusCinf K Y) (p : ChartParameters) (rows : K→Option HamiltonMetricRows)
    (U : Set (M×V)) (post : M×V→Y)
    (O K₀ : Set ((HamiltonMetricSlot→ℝ)×(HamiltonForwardSlot→ℝ)))
    (openO : IsOpen O) (compactK : IsCompact K₀) (inside : K₀⊆O)
    (reg : ∀ z∈O,OriginalHamiltonKernelDomain p (assembleActualHamiltonSlots z.1 z.2))
    (rangeActual : ∀ z∈U,∀ x,(Q.read z.1 x,N.read z.2 x)∈K₀)
    (readActual : ∀ z∈U,∀ x,Y₀.read (post z) x=
      originalHamiltonKernel p rows (Q.read z.1 x,N.read z.2 x)) :
    PairCoefficient Q N Y₀ U post (originalHamiltonKernel p rows) :=
  ⟨O,K₀,openO,original_Hamilton_kernel_smooth_on_actual_finite_range p rows O reg,
    compactK,inside,rangeActual,readActual⟩

/-- No whole-map tameness premise. The exact finite slot and
physical-output identities connect the standard coordinate operations
to the original χ-blended metric and mark on the one chart. -/
theorem original_Hamilton_actual_forward_tame_from_cited_calculus
    (S : RealTorusCinf I X) (Q : RealTorusCinf HamiltonMetricSlot M)
    (A₀ : RealTorusCinf (Fin 4) A) (N : RealTorusCinf HamiltonForwardSlot V)
    (Y₀ : RealTorusCinf K Y)
    (jetMove : StandardFirstJetTame S Q) (jetAxial : StandardFirstJetTame S A₀)
    (jetFixed : StandardFirstJetTame S N) (torusComp : StandardDeckComposition Q A₀)
    (pair₁ : StandardTamePair S.grade Q.grade A₀.grade)
    (chain₁ : StandardTameChain S.grade (productGrade Q.grade A₀.grade) Q.grade)
    (pair₂ : StandardTamePair S.grade Q.grade N.grade)
    (chain₂ : StandardTameChain S.grade (productGrade Q.grade N.grade) Y₀.grade)
    (superpose : StandardPairSuperposition Q N Y₀)
    (U : Set X) (openU : IsOpen U)
    (pre : X→M) (ax : X→A) (fixed : X→V)
    (preCoeff : FirstJetCoefficient S Q U pre)
    (axCoeff : FirstJetCoefficient S A₀ U ax)
    (fixedCoeff : FirstJetCoefficient S N U fixed)
    (moveDomain : Set (M×A)) (openMove : IsOpen moveDomain) (move : M×A→M)
    (moveInto : MapsTo (fun x=>(pre x,ax x)) U moveDomain)
    (moveExact : ∀ z∈moveDomain,∀ x,Q.read (move z) x=Q.read z.1 (actualDeckAdvance A₀ z.2 x))
    (joinDomain : Set (M×V)) (openJoin : IsOpen joinDomain)
    (post : M×V→Y) (Φ : X→Y)
    (joinInto : MapsTo (fun x=>(move (pre x,ax x),fixed x)) U joinDomain)
    (p : ChartParameters) (rows : K→Option HamiltonMetricRows)
    (regularPost : PairCoefficient Q N Y₀ joinDomain post (originalHamiltonKernel p rows))
    (Xphys ψphys : X→MovingInput→MovingInput) (χ : MovingInput→ℝ)
    (b : X→MovingInput→MaterialSmallMatrix) (c : X→MovingInput→ℝ) (site : TorusCover→MovingInput)
    (jetsExact : ∀ a∈U,∀ x,assembleActualHamiltonSlots (Q.read (move (pre a,ax a)) x) (N.read (fixed a) x)=
      actualHamiltonFirstJet (Xphys a) (ψphys a) χ (b a) (c a) (site x))
    (hX : ∀ a∈U,∀ x,DifferentiableAt ℝ (Xphys a) (ψphys a (site x)))
    (hL : ∀ a∈U,∀ x i,DifferentiableAt ℝ (fun z=>movingLaboratory p z i) (Xphys a (ψphys a (site x))))
    (hC : ∀ a∈U,∀ x,DifferentiableAt ℝ (movingU p) (Xphys a (ψphys a (site x))))
    (outputExact : ∀ a∈U,∀ x j,Y₀.read (Φ a) x j=
      readHamiltonPair (filledOutput χ (actualHamiltonPhysicalOutput p (Xphys a) (ψphys a))
        (fun z=>(b a z,c a z)) (site x)) (rows j)) :
    SmoothTameOn S.grade Y₀.grade U Φ := by
  have preT := jetMove U pre openU preCoeff
  have axT := jetAxial U ax openU axCoeff
  have fixedT := jetFixed U fixed openU fixedCoeff
  let moved := move ∘ (fun x=>(pre x,ax x))
  have movedT := chain₁ U moveDomain (fun x=>(pre x,ax x)) move openU openMove moveInto
    (pair₁ U pre ax openU preT axT) (torusComp moveDomain move openMove moveExact)
  let joined := fun x=>(moved x,fixed x)
  have allT := chain₂ U joinDomain joined post openU openJoin joinInto
    (pair₂ U moved fixed openU movedT fixedT)
    (superpose joinDomain post (originalHamiltonKernel p rows) openJoin regularPost)
  apply smoothTameOn_congrOn _ _ _ _ allT
  intro a ha
  apply Y₀.separate
  funext x j
  have postE := congrFun (regularPost.formula (joined a) (joinInto ha) x) j
  change Y₀.read (post (joined a)) x j=Y₀.read (Φ a) x j
  rw [postE,outputExact a ha x j]
  change nativeHamiltonForwardRow p (rows j)
    (assembleActualHamiltonSlots (Q.read (move (pre a,ax a)) x) (N.read (fixed a) x))=_
  rw [jetsExact a ha x,←original_Hamilton_finite_table_is_exact_filled_output p (Xphys a)
    (ψphys a) χ (b a) (c a) (site x) (hX a ha x) (hL a ha x) (hC a ha x),
    original_Hamilton_read_paired_output]

end Model
#print axioms original_Hamilton_read_paired_output
#print axioms original_Hamilton_kernel_smooth_on_actual_finite_range
#print axioms original_Hamilton_post_coefficient_of_native_domain
#print axioms original_Hamilton_actual_forward_tame_from_cited_calculus
end SAQG.Sections.Gravity.Hamilton09

