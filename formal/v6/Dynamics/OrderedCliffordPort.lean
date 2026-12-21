import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! §17 Clifford compression in the two-dimensional standard block.
Sign convention: resolve the real first-order mass at -iκ, so the
loaded squared resolvent is its positive imaginary part divided by κ.
The unloaded inverse must retain v in the iκv numerator. -/
namespace SAQG.Full.Dynamics
open Matrix
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1000000

def twoPortT (u v k : ℝ) : ℝ := u^2+k^2*v^2

def twoPortFree (u v k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((u:ℂ)+Complex.I*Complex.ofReal (k*v)),0;0,(-(u:ℂ)+Complex.I*Complex.ofReal (k*v))]

def twoPortInversePlusLoad (u v k r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((u:ℂ)-Complex.I*Complex.ofReal (k*v))/Complex.ofReal (twoPortT u v k),(r:ℂ);
    (r:ℂ),(-(u:ℂ)-Complex.I*Complex.ofReal (k*v))/Complex.ofReal (twoPortT u v k)]

def twoPortLoaded (u v k r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((u:ℂ)+Complex.I*Complex.ofReal (k*v))/Complex.ofReal (1+r^2*twoPortT u v k),
     Complex.ofReal (r*twoPortT u v k)/Complex.ofReal (1+r^2*twoPortT u v k);
     Complex.ofReal (r*twoPortT u v k)/Complex.ofReal (1+r^2*twoPortT u v k),
    (-(u:ℂ)+Complex.I*Complex.ofReal (k*v))/Complex.ofReal (1+r^2*twoPortT u v k)]

private theorem clifford_scalar_diag (u j T D r : ℂ) (hT : T≠0) (hD : D≠0)
    (hP : (u-j)*(u+j)=T) (hD' : D = 1+r^2*T) :
    (u-j)/T*((u+j)/D)+r*(r*T/D)=1 := by
  calc
    _ = ((u-j)*(u+j)/T+r^2*T)/D := by ring
    _ = D/D := by rw [hP,div_self hT,hD']
    _ = 1 := div_self hD

private theorem clifford_scalar_off (u j T D r : ℂ) (hT : T≠0) :
    (u-j)/T*(r*T/D)+r*((-u+j)/D)=0 := by
  calc
    _ = r*((u-j)*(T/T)+(-u+j))/D := by ring
    _ = 0 := by rw [div_self hT]; ring

theorem two_port_loaded_is_inverse (u v k r : ℝ) (hu : 0<u) :
    twoPortInversePlusLoad u v k r * twoPortLoaded u v k r = 1 := by
  let T : ℂ := Complex.ofReal (twoPortT u v k)
  let D : ℂ := Complex.ofReal (1+r^2*twoPortT u v k)
  let j : ℂ := Complex.I*Complex.ofReal (k*v)
  have hT : 0<twoPortT u v k := by unfold twoPortT; positivity
  have hD : 0<1+r^2*twoPortT u v k := by positivity
  have hcT : T ≠ 0 := by unfold T; exact_mod_cast hT.ne'
  have hcD : D ≠ 0 := by unfold D; exact_mod_cast hD.ne'
  have hcD' : D=1+(r:ℂ)^2*T := by simp [D,T]
  have hP : ((u:ℂ)-j)*((u:ℂ)+j)=T := by
    apply Complex.ext <;>
      norm_num [j,T,twoPortT,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
        Complex.sub_re,Complex.sub_im, ← Complex.ofReal_pow] <;> ring
  have hP' : (-(u:ℂ)-j)*(-(u:ℂ)+j)=T := by convert hP using 1 <;> ring
  have a := clifford_scalar_diag (u:ℂ) j T D (r:ℂ) hcT hcD hP hcD'
  have d := clifford_scalar_diag (-(u:ℂ)) j T D (r:ℂ) hcT hcD hP' hcD'
  have b := clifford_scalar_off (u:ℂ) j T D (r:ℂ) hcT
  have c := clifford_scalar_off (-(u:ℂ)) j T D (r:ℂ) hcT
  ext i k'
  fin_cases i <;> fin_cases k'
  · simpa [twoPortInversePlusLoad,twoPortLoaded,Matrix.mul_apply,Fin.sum_univ_two,T,D,j] using a
  · simpa [twoPortInversePlusLoad,twoPortLoaded,Matrix.mul_apply,Fin.sum_univ_two,T,D,j] using b
  · simpa [twoPortInversePlusLoad,twoPortLoaded,Matrix.mul_apply,Fin.sum_univ_two,T,D,j,
      add_comm] using c
  · simpa [twoPortInversePlusLoad,twoPortLoaded,Matrix.mul_apply,Fin.sum_univ_two,T,D,j,
      add_comm] using d

theorem two_port_squared_resolvent_im (u v k r : ℝ) (hk : 0<k) :
    ((twoPortLoaded u v k r 0 0).im/k) = v/(1+r^2*twoPortT u v k) := by
  change (((u:ℂ)+Complex.I*Complex.ofReal (k*v))/Complex.ofReal
    (1+r^2*twoPortT u v k)).im/k = _
  rw [Complex.div_ofReal_im]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,zero_mul,one_mul,zero_add]
  field_simp [hk.ne'] <;> ring

/-- On the actually admissible rigid m=1 port at λ=1, omitting v=1/2
from the free inverse fails even in the positive Clifford eigenspace. -/
theorem literal_free_inverse_without_v_fails :
    ((1:ℂ)/2+Complex.I/2) * (1-2*Complex.I) ≠ 1 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [Complex.add_re,Complex.div_ofNat_re,Complex.div_ofNat_im,
    Complex.mul_re,Complex.sub_re,Complex.mul_im,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im] at hr

#print axioms two_port_loaded_is_inverse
#print axioms two_port_squared_resolvent_im
#print axioms literal_free_inverse_without_v_fails
end
end SAQG.Full.Dynamics
