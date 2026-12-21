import Gravity.Section27Einstein

/-! Original §27, main.tex 7537–7544. The stress is the manuscript's
actual rank-one pulse with the first index raised by the inverse
of the actual metric. For an r-independent measured readout its
mixed covariant divergence is zero with the verified connection. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SAQG.Full.Gravity.ProductScreen

def pulseMixedStress (D : Fields) (P : Point → ℝ) (p : Point) (i j : Indices) : ℝ :=
  s4 (fun k => inverse D p i k * pulseStress D P p k j)

def pulseCovariantDivergence (D : Fields) (P : Point → ℝ) (p : Point) (j : Indices) : ℝ :=
  s4 (fun i =>
    coordDeriv (fun q => pulseMixedStress D P q i j) p i +
    s4 (fun l => christoffel D p i i l * pulseMixedStress D P p l j -
      christoffel D p l i j * pulseMixedStress D P p i l))

theorem actual_raised_parallel_null (D : Fields) (p : Point) (i : Indices) :
    s4 (fun j => inverse D p i j * metric D p j 1) = if i=1 then 1 else 0 := by
  fin_cases i <;> norm_num [s4,inverse,metric,Fin.ext_iff]

theorem actual_mixed_rank_one_pulse (D : Fields) (P : Point → ℝ) (p : Point) (i j : Indices) :
    pulseMixedStress D P p i j =
      if i=1 ∧ j=0 then -(invSquare (D.A p.u) * P p) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [s4,pulseMixedStress,inverse,pulseStress,Fin.ext_iff]

theorem original_actual_pulse_covariantly_conserved
    (D : Fields) (P : ℝ → (ℝ × ℝ) → ℝ) (p : Point) (j : Indices) :
    pulseCovariantDivergence D (fun q => P q.u q.xy) p j = 0 := by
  have hr :
      coordDeriv (fun q => -(invSquare (D.A q.u)*P q.u q.xy)) p 1=0 := by
    simp [coordDeriv,shift,Point.xy,Fin.ext_iff]
  fin_cases j <;>
    simp [pulseCovariantDivergence,s4,actual_mixed_rank_one_pulse,Fin.ext_iff,
      parallel_null_coordinate,zero_upper_u_connection,coordDeriv_const,hr]

#print axioms actual_raised_parallel_null
#print axioms actual_mixed_rank_one_pulse
#print axioms original_actual_pulse_covariantly_conserved

end SAQG.Full.Gravity.ProductScreen
