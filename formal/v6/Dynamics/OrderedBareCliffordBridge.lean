import Dynamics.OrderedBarePortResolvent
import Dynamics.OrderedCliffordPort

/-! The exact two-dimensional Clifford block is the compressed inverse
of the same finite original resolvent, using the rectangular Dyson law. -/
namespace SAQG.Full.Dynamics
open Matrix
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1150000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def twoPortCliffordLoad (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0,(r:ℂ);(r:ℂ),0]

theorem two_port_free_is_inverse (u v k : ℝ) (hu : 0<u) :
    twoPortInversePlusLoad u v k 0 * twoPortFree u v k = 1 := by
  have h : twoPortLoaded u v k 0 = twoPortFree u v k := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoPortLoaded,twoPortFree]
  exact h ▸ two_port_loaded_is_inverse u v k 0 hu

theorem two_port_inverse_adds_clifford_load (u v k r : ℝ) :
    twoPortInversePlusLoad u v k 0 + twoPortCliffordLoad r =
      twoPortInversePlusLoad u v k r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoPortInversePlusLoad, twoPortCliffordLoad, Matrix.add_apply]

theorem actual_rectangular_clifford_compression (F X Y : Matrix ι ι ℂ)
    (e : Matrix ι (Fin 2) ℂ) (p : Matrix (Fin 2) ι ℂ)
    (u v k r : ℝ) (hu : 0<u)
    (hX : X*F=1) (hY : (F+e*twoPortCliffordLoad r*p)*Y=1)
    (hfree : p*X*e=twoPortFree u v k) :
    p*Y*e = twoPortLoaded u v k r := by
  let K := twoPortInversePlusLoad u v k r
  let H := twoPortLoaded u v k r
  have hK : K*H=1 := two_port_loaded_is_inverse u v k r hu
  have hP : K*(p*Y*e)=1 := by
    have hQ : twoPortInversePlusLoad u v k 0*(p*X*e)=1 := by
      rw [hfree]
      exact two_port_free_is_inverse u v k hu
    have hh := rectangular_loaded_port_inverse_identity F X Y e (twoPortCliffordLoad r)
      (twoPortInversePlusLoad u v k 0) p hX hY hQ
    rw [two_port_inverse_adds_clifford_load] at hh
    exact hh
  have hK' : H*K=1 := mul_eq_one_comm.mp hK
  calc
    p*Y*e = H*(K*(p*Y*e)) := by rw [← Matrix.mul_assoc,hK',Matrix.one_mul]
    _ = H := by rw [hP,Matrix.mul_one]

#print axioms actual_rectangular_clifford_compression
end
end SAQG.Full.Dynamics
