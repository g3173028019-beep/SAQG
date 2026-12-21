import Causal.Unitary
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
/-! §§12.5,7,8: literal canonical operators on complex momentum wavefunctions
in cycles/unit (Q=i∂k/(2π), P=2πℏ k); the same Fourier multiplier as in the
archived unitary propagation. Smooth compactly supported representatives
are in the L² domain; no extension of an unbounded commutator to all L². -/
namespace SAQG.Causal.Section12
open MeasureTheory Complex Filter
open scoped Topology
noncomputable section
def xOp (ψ : ℝ→ℂ) (k : ℝ) : ℂ := I/(2*(Real.pi:ℂ))*deriv ψ k
def pOp (ℏ : ℝ) (ψ : ℝ→ℂ) (k : ℝ) : ℂ := (2*Real.pi*ℏ*k:ℝ)*ψ k
def evolveRep (ℏ t : ℝ) (ψ : ℝ→ℂ) (k : ℝ) := phase ℏ t k*ψ k
def xAfter (ℏ t : ℝ) (ψ : ℝ→ℂ) : ℝ→ℂ := evolveRep ℏ (-t) (xOp (evolveRep ℏ t ψ))

private theorem slope (ℏ t k : ℝ) (hh : ℏ≠0) :
    HasDerivAt (fun k => phase ℏ t k) (phase ℏ t k*(((-t*(2*Real.pi)^2*ℏ*k:ℝ):ℂ)*I)) k := by
  let a := 2*Real.pi*ℏ
  have h : HasDerivAt (fun k : ℝ => -t*(a*k)^2/(2*ℏ)) (-t*(2*Real.pi)^2*ℏ*k) k := by
    have A : HasDerivAt (fun q : ℝ => a*q) a k := by simpa using (hasDerivAt_id k).const_mul a
    have B := ((A.pow 2).const_mul (-t)).div_const (2*ℏ)
    change HasDerivAt (fun q : ℝ => -t*(a*q)^2/(2*ℏ)) _ k at B
    convert B using 1
    unfold a
    norm_num
    field_simp
  exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt k h).mul_const Complex.I).cexp

theorem actual_multiplier_heisenberg (ℏ t : ℝ) (hh : ℏ≠0) (ψ : ℝ→ℂ)
    (hf : Differentiable ℝ ψ) : xAfter ℏ t ψ = fun k => xOp ψ k+t*pOp ℏ ψ k := by
  funext k
  have s:=((slope ℏ t k hh).mul (hf k).hasDerivAt).deriv
  have inv : phase ℏ (-t) k*phase ℏ t k=1 := by rw [← phase_add,neg_add_cancel,phase_zero]
  let L : ℂ := I/(2*(Real.pi:ℂ))
  let A : ℂ := (((-t*(2*Real.pi)^2*ℏ*k:ℝ):ℂ)*I)
  have coeff : L*A=(t:ℂ)*(2*Real.pi*ℏ*k:ℝ) := by
    unfold L A;push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  change phase ℏ (-t) k*(L*deriv ((fun q => phase ℏ t q)*ψ) k)=_
  rw [s]
  change phase ℏ (-t) k*(L*(phase ℏ t k*A*ψ k+phase ℏ t k*deriv ψ k))=_
  calc
    _=(phase ℏ (-t) k*phase ℏ t k) * (L*deriv ψ k+(L*A)*ψ k) := by ring
    _=_ := by rw [inv,one_mul,coeff]; unfold xOp pOp L;ring

/-- [Q_y,Q_x]=-iℏt on the common smooth momentum core, directly from the
same multiplier and the derivative of the k multiplier. -/
theorem endpoint_commutator (ℏ t : ℝ) (hh : ℏ≠0) (ψ : ℝ→ℂ) (HD : Differentiable ℝ ψ) (HD₂ : Differentiable ℝ (deriv ψ)) (k : ℝ) :
    xAfter ℏ t (xOp ψ) k - xOp (xAfter ℏ t ψ) k = -I*ℏ*t*ψ k := by
  have dq : Differentiable ℝ (xOp ψ) := by
    unfold xOp
    exact HD₂.const_mul _
  have h : HasDerivAt (fun q : ℝ => ((2*Real.pi*ℏ*q:ℝ):ℂ)) (2*(Real.pi:ℂ)*ℏ) k := by
    have A : HasDerivAt (fun q : ℝ => 2*Real.pi*ℏ*q) (2*Real.pi*ℏ) k := by simpa using (hasDerivAt_id k).const_mul (2*Real.pi*ℏ)
    have B := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt k A
    change HasDerivAt (fun q : ℝ => ((2*Real.pi*ℏ*q:ℝ):ℂ)) ((2*Real.pi*ℏ:ℝ):ℂ) k at B
    simpa using B
  have dp := (h.mul (HD k).hasDerivAt).const_mul (t:ℂ)
  rw [actual_multiplier_heisenberg ℏ t hh _ dq,actual_multiplier_heisenberg ℏ t hh _ HD]
  change xOp (xOp ψ) k+(t:ℂ)*pOp ℏ (xOp ψ) k-
    I/(2*(Real.pi:ℂ))*deriv (fun q => xOp ψ q+(t:ℂ)*pOp ℏ ψ q) k=_
  rw [show deriv (fun q => xOp ψ q+(t:ℂ)*pOp ℏ ψ q) k=_ from (((dq k).hasDerivAt).add dp).deriv]
  unfold pOp xOp
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  <;> ring

/-- The representative used above really represents the old unitary on the
actual quotient Hilbert space, and smooth compactly supported ψ,Qψ,Pψ all
lie in that space. -/
theorem heisenberg_core_read (ℏ t : ℝ) (ψ : ℝ→ℂ) (hf : Continuous ψ) (hd : Continuous (deriv ψ)) (K : HasCompactSupport ψ) :
    ∃ W : Wave, ⇑W =ᵐ[volume] ψ ∧ ⇑(fourierStep ℏ t W) =ᵐ[volume] evolveRep ℏ t ψ ∧
      MemLp (xOp ψ) 2 ∧ MemLp (pOp ℏ ψ) 2 := by
  have m : MemLp ψ 2 := hf.memLp_of_hasCompactSupport K
  refine ⟨m.toLp _,m.coeFn_toLp,?_,?_,?_⟩
  · filter_upwards [fourierStep_ae ℏ t (m.toLp _),m.coeFn_toLp] with k g e
    simp only [g,e,evolveRep]
  · apply Continuous.memLp_of_hasCompactSupport
    · exact continuous_const.mul hd
    · exact HasCompactSupport.mul_left K.deriv
  · apply Continuous.memLp_of_hasCompactSupport
    · unfold pOp; fun_prop (disch := exact hf)
    · exact HasCompactSupport.mul_left K

#print axioms actual_multiplier_heisenberg
#print axioms endpoint_commutator
#print axioms heisenberg_core_read
end
end SAQG.Causal.Section12
