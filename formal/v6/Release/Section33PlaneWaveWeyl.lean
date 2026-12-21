import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Literal transverse circularly polarized on-shell gravitational wave
curvatures in the center-of-mass frame. The one-exterior-square
factorization is the actual two-derivative linearized Riemann tensor;
the corresponding null transverse tensor has zero Ricci contraction. -/
namespace SAQG.Release.Section33
open Complex Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 2400000

abbrev WaveIndex := Fin 4
abbrev ExteriorIndex := WaveIndex × WaveIndex
abbrev WaveVector := WaveIndex→ℂ

def waveSign (i : WaveIndex) : ℂ := if i=0 then -1 else 1

def incidentCovector (ω : ℝ) (forward : Bool) : WaveVector :=
  ![(ω:ℂ),0,0,if forward then (ω:ℂ) else -(ω:ℂ)]

def circularVector (positive : Bool) : WaveVector :=
  ![0,1,if positive then Complex.I else -Complex.I,0]

def waveExterior (p e : WaveVector) (ij : ExteriorIndex) : ℂ :=
  p ij.1*e ij.2-p ij.2*e ij.1

def exteriorSign (ij : ExteriorIndex) : ℂ := waveSign ij.1*waveSign ij.2

def exteriorWavePair (p e q f : WaveVector) : ℂ :=
  ∑ ij,exteriorSign ij*waveExterior p e ij*waveExterior q f ij

def actualPlaneWeyl (F : ℝ) (p e : WaveVector) (ij kl : ExteriorIndex) : ℂ :=
  (Real.sqrt (1/(8*F)):ℂ)*waveExterior p e ij*waveExterior p e kl

def actualPlaneWeylPair (F : ℝ) (p e q f : WaveVector) : ℂ :=
  ∑ ij,∑ kl,exteriorSign ij*exteriorSign kl*
    actualPlaneWeyl F p e ij kl*actualPlaneWeyl F q f ij kl

theorem original_plane_curvature_is_linearized_riemann
    (F : ℝ) (p e : WaveVector) (i j k l : WaveIndex) :
    actualPlaneWeyl F p e (i,j) (k,l)=
      (Real.sqrt (1/(8*F)):ℂ)*
        (p i*p k*e j*e l+p j*p l*e i*e k-p i*p l*e j*e k-p j*p k*e i*e l) := by
  unfold actualPlaneWeyl waveExterior
  ring

theorem original_plane_curvature_Ricci_zero
    (F ω : ℝ) (forward helicity : Bool) (j l : WaveIndex) :
    (∑ i,waveSign i*actualPlaneWeyl F (incidentCovector ω forward)
      (circularVector helicity) (i,j) (i,l))=0 := by
  cases forward <;> cases helicity <;> fin_cases j <;> fin_cases l <;>
    norm_num [Fin.sum_univ_four,waveSign,actualPlaneWeyl,waveExterior,incidentCovector,circularVector] <;>
    ring_nf <;> norm_num [show Complex.I^2=(-1:ℂ) by rw [pow_two,Complex.I_mul_I]] <;> ring

private theorem actual_plane_weyl_pair_factor (F : ℝ) (hF : 0<F) (p e q f : WaveVector) :
    actualPlaneWeylPair F p e q f=(1/((8:ℂ)*(F:ℂ)))*(exteriorWavePair p e q f)^2 := by
  let c : ℂ := (Real.sqrt (1/(8*F)):ℂ)
  let W := fun i=>exteriorSign i*waveExterior p e i*waveExterior q f i
  have T : c^2=(1/((8:ℂ)*(F:ℂ))) := by
    rw [show c^2=((Real.sqrt (1/(8*F))^2:ℝ):ℂ) by simp [c],Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have E : actualPlaneWeylPair F p e q f=c^2*(∑ i,W i)*(∑ i,W i) := by
    unfold actualPlaneWeylPair
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij _
    rw [show (c^2*∑ i,W i)*W ij=(c^2*W ij)*(∑ i,W i) by ring,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro kl _
    unfold actualPlaneWeyl W c
    ring
  rw [E,T]
  change _=1/(8*(F:ℂ))*(∑ i,W i)^2
  ring

private theorem exact_same_helicity_exterior (ω : ℝ) (h : Bool) :
    exteriorWavePair (incidentCovector ω true) (circularVector h)
      (incidentCovector ω false) (circularVector (!h))= -8*(ω:ℂ)^2 := by
  cases h <;>
    unfold exteriorWavePair <;>
    rw [Fintype.sum_prod_type] <;>
    norm_num [Fin.sum_univ_four,exteriorSign,waveSign,waveExterior,incidentCovector,circularVector] <;>
    ring_nf <;> norm_num [show Complex.I^2=(-1:ℂ) by rw [pow_two,Complex.I_mul_I]] <;> ring

private theorem exact_opposite_helicity_exterior (ω : ℝ) (h : Bool) :
    exteriorWavePair (incidentCovector ω true) (circularVector h)
      (incidentCovector ω false) (circularVector h)=0 := by
  cases h <;>
    unfold exteriorWavePair <;>
    rw [Fintype.sum_prod_type] <;>
    norm_num [Fin.sum_univ_four,exteriorSign,waveSign,waveExterior,incidentCovector,circularVector] <;>
    ring_nf <;> norm_num [show Complex.I^2=(-1:ℂ) by rw [pow_two,Complex.I_mul_I]] <;> ring

theorem original_same_helicity_Weyl_absolute (F ω : ℝ) (hF : 0<F) (h : Bool) :
    ‖actualPlaneWeylPair F (incidentCovector ω true) (circularVector h)
      (incidentCovector ω false) (circularVector (!h))‖=(4*ω^2)^2/(2*F) := by
  rw [actual_plane_weyl_pair_factor F hF,exact_same_helicity_exterior]
  have E : (1/((8:ℂ)*(F:ℂ)))*(-8*(ω:ℂ)^2)^2=
      (((4*ω^2)^2/(2*F):ℝ):ℂ) := by
    push_cast
    field_simp [show (F:ℂ)≠0 by exact_mod_cast hF.ne']
    <;> ring
  rw [E,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem original_opposite_helicity_Weyl_zero (F ω : ℝ) (hF : 0<F) (h : Bool) :
    actualPlaneWeylPair F (incidentCovector ω true) (circularVector h)
      (incidentCovector ω false) (circularVector h)=0 := by
  rw [actual_plane_weyl_pair_factor F hF,exact_opposite_helicity_exterior]
  simp

#print axioms original_plane_curvature_is_linearized_riemann
#print axioms original_plane_curvature_Ricci_zero
#print axioms original_same_helicity_Weyl_absolute
#print axioms original_opposite_helicity_Weyl_zero
end
end SAQG.Release.Section33
