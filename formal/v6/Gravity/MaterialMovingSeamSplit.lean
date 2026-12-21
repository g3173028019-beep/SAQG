import Gravity.MaterialCompactSeam

/-! Exact deck transformation of the moving registered compact field.
This geometric seam fact is separate from uniqueness of a local PDE solution
and from compactness of any common tube. -/
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator ComplexConjugate
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 850000

def registeredDeckOffsets (v : FieldOffsets) : FieldOffsets :=
  ![v 0,v 1,v 2,v 3,v 4,-v 5,-v 6,-v 7,-v 8,v 9,v 10,v 11,v 12]

def registeredDeck (q : MovingInput) : MovingInput :=
  ((ct q,cx q,cz q,cy q+2*Real.pi),registeredDeckOffsets q.2)

private theorem offFromOffsets_as_off (v : FieldOffsets) :
    offFromOffsets v=off ((v 5:ℂ)+(v 6:ℂ)*Complex.I) ((v 7:ℂ)+(v 8:ℂ)*Complex.I) := by
  rw [offFromOffsets]

theorem literal_registered_field_right_return (p : ChartParameters) (q : MovingInput) :
    movingLaboratory p (registeredDeck q)=movingLaboratory p q ∧
      movingU p (registeredDeck q)=movingU p q*Ws := by
  have hsin (r s : ℝ) : Real.sin ((r+2*Real.pi)+s)=Real.sin (r+s) := by
    rw [show r+2*Real.pi+s=r+s+2*Real.pi by ring,Real.sin_add_two_pi]
  have hcos (r s : ℝ) : Real.cos ((r+2*Real.pi)+s)=Real.cos (r+s) := by
    rw [show r+2*Real.pi+s=r+s+2*Real.pi by ring,Real.cos_add_two_pi]
  constructor
  · funext i
    fin_cases i <;>
      simp [movingLaboratory,movingActualField,registeredDeck,registeredDeckOffsets,
        ct,cx,cz,cy,tSource,arcSource,hsin,hcos]
  · have hnOff : offOffset (registeredDeck q)= -offOffset q := by
      rw [literal_off_offset,literal_off_offset]
      change offFromOffsets (registeredDeckOffsets q.2)= -offFromOffsets q.2
      rw [offFromOffsets_as_off,offFromOffsets_as_off]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [off,registeredDeckOffsets,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg] <;> ring
    have H := actual_registered_moving_right_return p.κ p.k (cy q)
      (centralSource p q+q.2 9) (axialSource p q+q.2 10) (p.θ+q.2 11) (q.2 12)
      ((q.2 5:ℂ)+(q.2 6:ℂ)*Complex.I) ((q.2 7:ℂ)+(q.2 8:ℂ)*Complex.I)
    have hC : offOffset q=off ((q.2 5:ℂ)+(q.2 6:ℂ)*Complex.I)
        ((q.2 7:ℂ)+(q.2 8:ℂ)*Complex.I) :=
      (literal_off_offset q).trans (offFromOffsets_as_off q.2)
    rw [← hC] at H
    unfold movingU movingActualField
    dsimp only
    rw [hnOff]
    simpa [registeredDeck,registeredDeckOffsets,ct,cx,cy,cz,centralSource,axialSource] using H

#print axioms literal_registered_field_right_return

end
end SAQG.Sections.Gravity.MaterialGramConnection

