import Causal.Section12MinimaxPacket
/-! Pass the endpoint uncertainty and minimax lower bound to the graph-norm
completion of both observables. No bounded extension of Q itself to every
L² vector is asserted. -/
namespace SAQG.Causal.Section12
open MeasureTheory Complex Set
noncomputable section
set_option maxHeartbeats 430000
abbrev WaveTriple:=Wave×Wave×Wave
def commonGraph (h t : ℝ) : Set WaveTriple :=
  closure (range fun f : Test=>(incl f,incl (SX f),incl (SY h t f)))
private theorem scaled_SX (z : ℂ) (f : Test) : SX (z•f)=z•SX f := by
  unfold SX;rw [map_smul,smul_comm]
private theorem scaled_SP (h : ℝ) (z : ℂ) (f : Test) : SP h (z•f)=z•SP h f := by
  unfold SP
  rw [show SchwartzMap.smulLeftCLM ℂ (fun k : ℝ=>k) (z•f)=z•SchwartzMap.smulLeftCLM ℂ (fun k : ℝ=>k) f from by
    ext k;simp [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop : Function.HasTemperateGrowth (fun k : ℝ=>k))] <;> ring]
  rw [smul_comm]
private theorem scaled_SY (h t : ℝ) (z : ℂ) (f : Test) : SY h t (z•f)=z•SY h t f := by
  unfold SY;rw [scaled_SX,scaled_SP,smul_add,smul_comm t z]
private theorem free_center_scale (z b : ℂ) (v u : Wave) :
    z•v-b•(z•u)=z•(v-b•u) := by rw [smul_sub,smul_comm b z]
private theorem raw_homogeneous (h t a b : ℝ) (H : 0<h) (T : 0<t) (f : Test) :
    h*t/2*‖incl f‖^2≤ ‖incl (SX f)-(a:ℂ)•incl f‖*‖incl (SY h t f)-(b:ℂ)•incl f‖ := by
  by_cases F : ‖incl f‖=0
  · rw [F];simp;positivity
  let z:ℂ:=((‖incl f‖:ℝ):ℂ)⁻¹
  have Z : ‖z‖=‖incl f‖⁻¹ := by simp [z]
  have N : ‖incl (z•f)‖=1 := by rw [map_smul,norm_smul,Z,inv_mul_cancel₀ F]
  have J:=packet_endpoint_uncertainty h t a b H T (z•f) N
  rw [scaled_SX,scaled_SY,map_smul,map_smul,map_smul,free_center_scale,free_center_scale,norm_smul,norm_smul,Z] at J
  have K:=mul_le_mul_of_nonneg_right J (sq_nonneg ‖incl f‖)
  calc
    _≤_:=K
    _=_:=by field_simp [F]

theorem closed_joint_uncertainty (h t a b : ℝ) (H : 0<h) (T : 0<t) (w : WaveTriple) (W : w∈commonGraph h t) :
    h*t/2*‖w.1‖^2≤‖w.2.1-(a:ℂ)•w.1‖*‖w.2.2-(b:ℂ)•w.1‖ := by
  let A : Set WaveTriple:={v | h*t/2*‖v.1‖^2≤‖v.2.1-(a:ℂ)•v.1‖*‖v.2.2-(b:ℂ)•v.1‖}
  have S : IsClosed A:=isClosed_le (by fun_prop) (by fun_prop)
  apply closure_minimal _ S W
  rintro _ ⟨f,rfl⟩;exact raw_homogeneous h t a b H T f

theorem closed_normalized_minimax (h t a b : ℝ) (H : 0<h) (T : 0<t) (f x y : Wave) (F : ‖f‖=1)
    (G : (f,x,y)∈commonGraph h t) : √(h*t/2)≤max ‖x-(a:ℂ)•f‖ ‖y-(b:ℂ)•f‖ := by
  have B:=closed_joint_uncertainty h t a b H T (f,x,y) G;dsimp only at B;rw [F,one_pow,mul_one] at B
  let xw:=‖x-(a:ℂ)•f‖;let yw:=‖y-(b:ℂ)•f‖
  have L : 0≤xw:=norm_nonneg _;have R : 0≤yw:=norm_nonneg _
  have U:=mul_le_mul (le_max_left xw yw) (le_max_right xw yw) R (le_trans L (le_max_left _ _))
  exact (Real.sqrt_le_left (le_trans L (le_max_left _ _))).mpr (by nlinarith [B,U])
#print axioms closed_joint_uncertainty
#print axioms closed_normalized_minimax
end
end SAQG.Causal.Section12
