import Gravity.MaterialCKQuietArcDrive
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Exact time-translation and arc-width invisibility of the actual
shared-area mark. This is the physical mark (including its angular
compact norm), not an imposed time-independent readout. It transports
the first-order zero mark on the quiet section to the tY candidate. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open scoped Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 450000
attribute [local irreducible] movingActualMark movingU movingInv
  literalMovingHeight movingRadius movingAzimuth actualJetMark

def quietTimeWidthShift (t r : ℝ) : MovingInput := ((t,0,0,0),Pi.single (2:Fin 13) r)

private theorem quiet_shift_x (q : MovingInput) (t r : ℝ) :
    cx (q+quietTimeWidthShift t r)=cx q := by simp [cx,quietTimeWidthShift]

private theorem quiet_shift_y (q : MovingInput) (t r : ℝ) :
    cy (q+quietTimeWidthShift t r)=cy q := by simp [cy,quietTimeWidthShift]

private theorem quiet_shift_z (q : MovingInput) (t r : ℝ) :
    cz (q+quietTimeWidthShift t r)=cz q := by simp [cz,quietTimeWidthShift]

private theorem quiet_shift_offset (q : MovingInput) (t r : ℝ) (i : Fin 13) (hi : i≠2) :
    (q+quietTimeWidthShift t r).2 i=q.2 i := by
  change q.2 i + (Pi.single (2:Fin 13) r : Fin 13→ℝ) i = q.2 i
  rw [Pi.single_eq_of_ne hi,add_zero]

theorem actual_quiet_time_width_shift_preserves_mark_inputs
    (c : ChartParameters) (t r : ℝ) (q : MovingInput) (ha : c.a≠0) (hab : c.a^2+c.b^2=1) :
    movingRadius c (q+quietTimeWidthShift t r)=movingRadius c q ∧
    movingAzimuth (q+quietTimeWidthShift t r)=movingAzimuth q ∧
    literalMovingHeight c (q+quietTimeWidthShift t r)=literalMovingHeight c q ∧
    movingU c (q+quietTimeWidthShift t r)=movingU c q ∧
    movingInv c (q+quietTimeWidthShift t r)=movingInv c q := by
  let p := q+quietTimeWidthShift t r
  have hx : cx p = cx q := quiet_shift_x q t r
  have hy : cy p = cy q := quiet_shift_y q t r
  have hz : cz p = cz q := quiet_shift_z q t r
  have o (i : Fin 13) (hi : i≠2) : p.2 i=q.2 i := quiet_shift_offset q t r i hi
  have E : offOffset p=offOffset q := by
    unfold offOffset
    rw [o 5 (by decide),o 6 (by decide),o 7 (by decide),o 8 (by decide)]
  have Fa : axialSource c p=axialSource c q := by unfold axialSource; rw [hx,hz]
  have Fc : centralSource c p=centralSource c q := by unfold centralSource; rw [hx]
  have O0 := o 0 (by decide)
  have O1 := o 1 (by decide)
  have O9 := o 9 (by decide)
  have OA := o 10 (by decide)
  have OB := o 11 (by decide)
  have OC := o 12 (by decide)
  refine ⟨?_,?_,?_,?_,?_⟩
  · change movingRadius c p=movingRadius c q
    unfold movingRadius
    rw [hx,o 3 (by decide)]
  · change movingAzimuth p=movingAzimuth q
    unfold movingAzimuth
    rw [hy,o 4 (by decide)]
  · change literalMovingHeight c p=literalMovingHeight c q
    rw [actual_source_height_reduced c p ha hab,actual_source_height_reduced c q ha hab]
    unfold heightOffset
    rw [hx,O0,O1,O9,OA,OB,OC]
  · unfold movingU movingActualField
    change movingRegisteredCompact c.κ c.k (cy p) (offOffset p) (centralSource c p+p.2 9)
        (axialSource c p+p.2 10) (c.θ+p.2 11) (p.2 12) =
      movingRegisteredCompact c.κ c.k (cy q) (offOffset q) (centralSource c q+q.2 9)
        (axialSource c q+q.2 10) (c.θ+q.2 11) (q.2 12)
    rw [hy,E,Fc,Fa,O9,OA,OB,OC]
  · change movingInv c p=movingInv c q
    unfold movingInv
    rw [hy,E,Fc,Fa,O9,OA,OB,OC]

#print axioms actual_quiet_time_width_shift_preserves_mark_inputs

theorem actual_quiet_time_width_mark_invariant
    (c : ChartParameters) (t r : ℝ) (q v : MovingInput) (ha : c.a≠0) (hab : c.a^2+c.b^2=1) :
    movingActualMark c (q+quietTimeWidthShift t r,v)=movingActualMark c (q,v) := by
  obtain ⟨hR,hA,hH,hU,hI⟩ := actual_quiet_time_width_shift_preserves_mark_inputs c t r q ha hab
  have du : fderiv ℝ (movingU c) (q+quietTimeWidthShift t r) = fderiv ℝ (movingU c) q := by
    rw [←fderiv_comp_add_right]
    congr 1
    funext x
    exact (actual_quiet_time_width_shift_preserves_mark_inputs c t r x ha hab).2.2.2.1
  have da : fderiv ℝ movingAzimuth (q+quietTimeWidthShift t r) = fderiv ℝ movingAzimuth q := by
    rw [←fderiv_comp_add_right]
    congr 1
    funext x
    exact (actual_quiet_time_width_shift_preserves_mark_inputs c t r x ha hab).2.1
  unfold movingActualMark actualJetMark lieRate directionalRate
  dsimp only
  rw [hR,hH,du,da,hI]

#print axioms actual_quiet_time_width_mark_invariant

theorem original_quiet_tY_actual_mark_first_variation_zero
    (c : ChartParameters) (q v A B : MovingInput) (t : ℝ) (ha : c.a≠0) (hab : c.a^2+c.b^2=1)
    (hM : AnalyticAt ℝ (movingActualMark c) (q,v))
    (h₀ : (fderiv ℝ (movingActualMark c) (q,v)) (A,B)=0) :
    HasDerivAt (fun ε : ℝ=>movingActualMark c
      (q+ε • (t • A)+quietTimeWidthShift t 0,v+ε • (t • B))) 0 0 := by
  let W : MovingInput × MovingInput := (t • A,t • B)
  have D : HasDerivAt (fun ε : ℝ => (q,v)+ε • W) W 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const W).const_add (q,v)
  have R := hM.differentiableAt.hasFDerivAt
  have Z : fderiv ℝ (movingActualMark c) (q,v) W=0 := by
    change fderiv ℝ (movingActualMark c) (q,v) (t • (A,B))=0
    rw [map_smul,h₀,smul_zero]
  have B₁ := R.comp_hasDerivAt_of_eq 0 D (by rw [zero_smul,add_zero])
  change HasDerivAt (fun ε : ℝ=>movingActualMark c ((q,v)+ε • W))
    (fderiv ℝ (movingActualMark c) (q,v) W) 0 at B₁
  rw [Z] at B₁
  apply B₁.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun ε =>
    actual_quiet_time_width_mark_invariant c t 0 (q+ε • (t • A)) (v+ε • (t • B)) ha hab

#print axioms original_quiet_tY_actual_mark_first_variation_zero
end
end SAQG.Sections.Gravity.MaterialGramConnection
