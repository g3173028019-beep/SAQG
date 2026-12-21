import Causal.ActualAllHeightSpacelikeRays
import Causal.ActualAllHeightReducedQuadratic

/-! Strong refinement for the phase-undressed quadratic maps from the
same actual compact shell family. Every step has positive proper
width and its independently established exterior branch. No nonlinear
small-width exchange, zero-width step, or arbitrary spatial recutting
is included. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

inductive ActualPositiveHeightPath : Bool → ℝ → ℝ → Type
  | same (b : Bool) (p : ℝ) : ActualPositiveHeightPath b p p
  | step {b : Bool} {x y z : ℝ} (W : x<y) (tail : ActualPositiveHeightPath (!b) y z) :
      ActualPositiveHeightPath b x z

def ActualPositiveHeightPath.toTimePartition :
    {b : Bool} → {x y : ℝ} → ActualPositiveHeightPath b x y → TimePartition x y
  | _, _, _, .same _ p => .same p
  | _, _, _, .step h P => .step h.le P.toTimePartition

def ActualPositiveHeightPath.measuredTotal (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    {b : Bool} → {x y : ℝ} → ActualPositiveHeightPath b x y → ℝ
  | _, _, _, .same _ _ => 0
  | b, x, _, @ActualPositiveHeightPath.step _ _ q _ _ P =>
      -(1:ℝ)/(x*q*actualHeightSchurRead x q c a b)+P.measuredTotal c a

def ActualPositiveHeightPath.reducedTransfer (ħ c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    {b : Bool} → {x y : ℝ} → ActualPositiveHeightPath b x y → Wave → Wave
  | _, _, _, .same _ _ => id
  | b, x, _, @ActualPositiveHeightPath.step _ _ q _ _ P =>
      fun f => P.reducedTransfer ħ c a (reducedUnitary ħ (-(1:ℝ)/(x*q*actualHeightSchurRead x q c a b)) f)

private theorem actual_reduced_at_zero (ħ : ℝ) (f : Wave) : reducedUnitary ħ 0 f=f := by
  change (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (fourierStep ħ 0 ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) f))=f
  rw [fourierStep_zero,LinearIsometryEquiv.symm_apply_apply]

theorem actual_path_reduced_is_measured_total (ħ c : ℝ) (a : RegisteredOpenHinge→ℝ)
    {b : Bool} {x y : ℝ} (P : ActualPositiveHeightPath b x y) (f : Wave) :
    P.reducedTransfer ħ c a f=reducedUnitary ħ (P.measuredTotal c a) f := by
  induction P generalizing f with
  | same b p => exact (actual_reduced_at_zero ħ f).symm
  | @step b x q y W T ih =>
    simp only [ActualPositiveHeightPath.reducedTransfer,ActualPositiveHeightPath.measuredTotal,ih,
      reducedUnitary_semigroup]
    rw [add_comm]

def actualRefinementClockCoeff (c : ℝ) (hc : 0<c) : ℝ :=
  16*(sourceReferenceStep c hc).volume*(sourceReferenceStep c hc).sqrtA/(9*c)

theorem actual_path_interval_total_reads_source (c : ℝ) (hc : 0<c) (a : RegisteredOpenHinge→ℝ)
    {b : Bool} {x y : ℝ} (P : ActualPositiveHeightPath b x y) (X : 1≤x) (Y : y≤3) :
    P.measuredTotal c a=P.toTimePartition.total (actualRefinementClockCoeff c hc) heightMetricA
      (sourceReferenceEquatorRat:ℝ) (sourceReferencePolesRat:ℝ) := by
  induction P with
  | same b p => rfl
  | @step b x q y W T ih =>
    have Y' : q≤3 := T.toTimePartition.increases.trans Y
    have X' : 1≤q := X.trans W.le
    have Q := actual_real_height_interval_from_measured_rows
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) X) W (actual_all_height_exterior_branch X W Y')
      c a hc b
    simp only [ActualPositiveHeightPath.measuredTotal,ActualPositiveHeightPath.toTimePartition,TimePartition.total,
      ih X' Y]
    exact congrArg (fun s : ℝ => s+_) Q

theorem actual_positive_height_path_exists_fine {b : Bool} {x y δ : ℝ} (W : x<y) (hδ : 0<δ) :
    ∃ P : ActualPositiveHeightPath b x y, P.toTimePartition.fine δ := by
  have S (w : ℝ) (hw : 0<w) (hwd : w<δ) (n : ℕ) (x : ℝ) (b : Bool) :
      ∃ P : ActualPositiveHeightPath b x (x+(n:ℝ)*w), P.toTimePartition.fine δ := by
    induction n generalizing x b with
    | zero =>
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact ⟨.same b x,trivial⟩
    | succ n ih =>
      obtain ⟨P,hP⟩ := ih (x+w) (!b)
      have E : x+w+(n:ℝ)*w=x+((n+1:ℕ):ℝ)*w := by push_cast; ring
      refine ⟨E ▸ .step (lt_add_of_pos_right x hw) P,?_⟩
      generalize x+w+(n:ℝ)*w=z at E P ⊢
      cases E
      exact ⟨by linarith,hP⟩
  obtain ⟨n,N⟩ := exists_nat_gt ((y-x)/δ)
  have P : 0<(n:ℝ) := (div_pos (sub_pos.2 W) hδ).trans N
  let w := (y-x)/(n:ℝ)
  have hw : 0<w := div_pos (sub_pos.2 W) P
  have D : w<δ := (div_lt_iff₀ P).2 (by
    have H := (div_lt_iff₀ hδ).1 N
    linarith)
  have E : x+(n:ℝ)*w=y := by
    dsimp only [w]
    field_simp [P.ne']
    ring
  rw [← E]
  exact S w hw D n x b

private theorem actual_time_partition_fine_monotone {x y δ ε : ℝ} (P : TimePartition x y)
    (h : P.fine δ) (W : δ≤ε) : P.fine ε := by
  induction P with
  | same => trivial
  | step _ _ ih => exact ⟨h.1.trans_le W,ih h.2⟩

theorem actual_positive_height_paths_with_vanishing_mesh {b : Bool} {x y : ℝ} (W : x<y) :
    ∃ P : ℕ→ActualPositiveHeightPath b x y,
      ∀ δ>0, ∃ N, ∀ n≥N, (P n).toTimePartition.fine δ := by
  have F (n : ℕ) : ∃ P : ActualPositiveHeightPath b x y, P.toTimePartition.fine (1/((n:ℝ)+1)) :=
    actual_positive_height_path_exists_fine W (by positivity)
  choose P HP using F
  refine ⟨P,?_⟩
  intro δ hδ
  obtain ⟨N,N0⟩ := exists_nat_gt ((1:ℝ)/δ)
  refine ⟨N,fun n hn => actual_time_partition_fine_monotone (P n).toTimePartition (HP n) ?_⟩
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).2
  have J := (div_lt_iff₀ hδ).1 N0
  have K : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  nlinarith

theorem actual_all_height_reduced_refinement_strong (ħ c : ℝ) (hc : 0<c) (a : RegisteredOpenHinge→ℝ)
    {b : Bool} {x y : ℝ} (X : 1≤x) (W : x≤y) (Y : y≤3) (f : Wave)
    (P : ℕ→ActualPositiveHeightPath b x y)
    (mesh : ∀ δ>0, ∃ N, ∀ n≥N, (P n).toTimePartition.fine δ) :
    Tendsto (fun n => (P n).reducedTransfer ħ c a f) atTop
      (𝓝 (reducedUnitary ħ (refinedInterval (actualRefinementClockCoeff c hc) heightMetricA
        (sourceReferenceEquatorRat:ℝ) (sourceReferencePolesRat:ℝ) x y) f)) := by
  simp only [actual_path_reduced_is_measured_total,actual_path_interval_total_reads_source c hc a _ X Y]
  exact refine_reducedUnitary ħ height_metric_a_pos (sourceReferenceStep c hc).equator_pos
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) X) W f (fun n => (P n).toTimePartition) mesh

#print axioms actual_positive_height_paths_with_vanishing_mesh
#print axioms actual_path_interval_total_reads_source
#print axioms actual_all_height_reduced_refinement_strong
end
end SAQG.Causal.FacetTransport
