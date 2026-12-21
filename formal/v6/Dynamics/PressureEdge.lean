import Dynamics.PressureLineMoments

/-! Literal four-mode pressure distribution just above its first threshold
in the held infinite-line comparison. Do not drop the other three modes by
assuming a one-species model: their exact clamped kernels vanish in this window. -/
noncomputable section
open Filter Set Topology
namespace SAQG.Full.Dynamics.PressureLineMoments

def clampedScalarCut (y s : ℝ) := if 4*y < s then scalarCut y s else 0
def clampedMajoranaCut (y s : ℝ) := if 4*y < s then majoranaCut y s else 0

def shiftedPressureCut (y a b s : ℝ) :=
  clampedScalarCut (y+a) s + clampedScalarCut (y+b) s +
  clampedMajoranaCut y s + clampedMajoranaCut (y+a+b) s

theorem shifted_pressure_first_band (y a b s : ℝ)
    (ha : 0<a) (hb : 0<b) (hlo : 4*y<s)
    (hhi : s≤4*(y+min a b)) :
    shiftedPressureCut y a b s = majoranaCut y s := by
  have hA : ¬4*(y+a)<s := not_lt_of_ge <| hhi.trans (by linarith [min_le_left a b])
  have hB : ¬4*(y+b)<s := not_lt_of_ge <| hhi.trans (by linarith [min_le_right a b])
  have hC : ¬4*(y+a+b)<s := not_lt_of_ge <| hhi.trans (by linarith [min_le_left a b])
  simp [shiftedPressureCut,clampedScalarCut,clampedMajoranaCut,hA,hB,hC,hlo]

theorem shifted_pressure_actual_root_opening (y a b : ℝ)
    (hy : 0<y) (ha : 0<a) (hb : 0<b) :
    Tendsto (fun z => shiftedPressureCut y a b (4*y+z)/Real.sqrt z) (𝓝[>] 0)
      (𝓝 (y/(2*Real.sqrt (4*y)))) := by
  have hp : 0<min a b := lt_min ha hb
  have hc : ContinuousAt (fun z : ℝ => y/(2*Real.sqrt (4*y+z))) 0 := by
    have h₁ : ContinuousAt (fun z : ℝ => 2*Real.sqrt (4*y+z)) 0 := by fun_prop
    refine continuousAt_const.div h₁ ?_
    change 2*Real.sqrt (4*y+(0:ℝ)) ≠ 0
    rw [add_zero]
    positivity
  have H : Tendsto (fun z : ℝ => y/(2*Real.sqrt (4*y+z))) (𝓝[>] 0)
      (𝓝 (y/(2*Real.sqrt (4*y+(0:ℝ))))) := hc.continuousWithinAt
  rw [add_zero] at H
  apply H.congr'
  have hsmall : ∀ᶠ z : ℝ in 𝓝[>] 0, z < 4*min a b :=
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) (Iio_mem_nhds (by positivity))
  filter_upwards [hsmall,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz hz'
  have hzpos : 0<z := hz'
  have hs : 0<4*y+z := by positivity
  rw [shifted_pressure_first_band y a b _ ha hb (by linarith) (by linarith)]
  unfold majoranaCut speed
  have he : 1-4*y/(4*y+z)=z/(4*y+z) := by
    field_simp [hs.ne'] <;> ring
  rw [he,Real.sqrt_div hzpos.le]
  field_simp [(Real.sqrt_pos.2 hzpos).ne',(Real.sqrt_pos.2 hs).ne']

#print axioms shifted_pressure_first_band
#print axioms shifted_pressure_actual_root_opening
end SAQG.Full.Dynamics.PressureLineMoments
