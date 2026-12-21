import Foundation.Microgeometry
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-! main.tex 430–439. The genuine Polyakov auxiliary Lorentz metric is
varied in every independent symmetric direction on its regular open
branch. Solving the resulting algebraic field equation and substituting
the positive conformal branch recovers the same loaded area density.
No Weyl quantum constraint or anomaly statement is inferred. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Filter
open scoped Topology
namespace SAQG.Foundation

noncomputable def auxiliaryCofactor (g H : Sym2 ℝ) : ℝ :=
  g.ss*H.tt-2*g.ts*H.ts+g.tt*H.ss

noncomputable def auxPerturb (g H : Sym2 ℝ) (z : ℝ) : Sym2 ℝ :=
  ⟨g.tt+z*H.tt,g.ts+z*H.ts,g.ss+z*H.ss⟩

noncomputable def auxScale (k : ℝ) (g : Sym2 ℝ) : Sym2 ℝ :=
  ⟨k*g.tt,k*g.ts,k*g.ss⟩

noncomputable def auxTrace (g Γ : Sym2 ℝ) : ℝ := auxiliaryCofactor g Γ/g.det

noncomputable def polyakovAuxDensity (T : ℝ) (g Γ : Sym2 ℝ) : ℝ :=
  (-T/2)*(Real.sqrt (-g.det)*auxTrace g Γ)

noncomputable def polyakovAuxReduced (T : ℝ) (g Γ : Sym2 ℝ) : ℝ :=
  (T/2)*(auxiliaryCofactor g Γ/Real.sqrt (-g.det))

theorem polyakovAuxDensity_regular (T : ℝ) (g Γ : Sym2 ℝ) (hg : g.det < 0) :
    polyakovAuxDensity T g Γ = polyakovAuxReduced T g Γ := by
  set ρ := Real.sqrt (-g.det) with hρ
  have hpos : 0 < ρ := Real.sqrt_pos.2 (neg_pos.mpr hg)
  have hsq : ρ^2 = -g.det := Real.sq_sqrt (neg_nonneg.mpr hg.le)
  change (-T/2)*(ρ*(auxiliaryCofactor g Γ/g.det)) = (T/2)*(auxiliaryCofactor g Γ/ρ)
  have hg' : g.det = -ρ^2 := by linarith
  rw [hg']
  field_simp [hpos.ne'] <;> ring

theorem auxPerturb_zero (g H : Sym2 ℝ) : auxPerturb g H 0 = g := by
  cases g
  simp [auxPerturb]

theorem auxPerturb_det_neg (g H : Sym2 ℝ) (z : ℝ) :
    -(auxPerturb g H z).det = -g.det-z*auxiliaryCofactor g H-z^2*H.det := by
  unfold auxPerturb Sym2.det auxiliaryCofactor
  ring

theorem auxPerturb_cofactor (g Γ H : Sym2 ℝ) (z : ℝ) :
    auxiliaryCofactor (auxPerturb g H z) Γ = auxiliaryCofactor g Γ+z*auxiliaryCofactor Γ H := by
  unfold auxPerturb auxiliaryCofactor
  ring

theorem polyakovAuxDensity_variation (T : ℝ) (g Γ H : Sym2 ℝ) (hg : g.det < 0) :
    HasDerivAt (fun z => polyakovAuxDensity T (auxPerturb g H z) Γ)
      ((T/2/Real.sqrt (-g.det))*(auxiliaryCofactor Γ H +
        (auxiliaryCofactor g Γ/(2*(-g.det)))*auxiliaryCofactor g H)) 0 := by
  let D (z : ℝ) : ℝ := -(auxPerturb g H z).det
  let N (z : ℝ) : ℝ := auxiliaryCofactor (auxPerturb g H z) Γ
  let ρ := Real.sqrt (-g.det)
  have hd₀ : D 0 = -g.det := by simp [D,auxPerturb_zero]
  have hn₀ : N 0 = auxiliaryCofactor g Γ := by simp [N,auxPerturb_zero]
  have hρ : 0 < ρ := Real.sqrt_pos.2 (neg_pos.mpr hg)
  have hρsq : ρ^2 = -g.det := Real.sq_sqrt (neg_nonneg.mpr hg.le)
  have hd01 : HasDerivAt (fun z : ℝ => z*auxiliaryCofactor g H) (auxiliaryCofactor g H) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (auxiliaryCofactor g H)
  have hd02 : HasDerivAt (fun z : ℝ => z^2) 0 0 := by
    simpa [pow_two,Pi.mul_apply] using HasDerivAt.fun_mul (hasDerivAt_id (0:ℝ)) (hasDerivAt_id (0:ℝ))
  have hd : HasDerivAt D (-auxiliaryCofactor g H) 0 := by
    simp only [D,auxPerturb_det_neg]
    have hlin : HasDerivAt (fun z => -g.det-z*auxiliaryCofactor g H) (-auxiliaryCofactor g H) 0 := by
      simpa only [Pi.neg_apply,sub_eq_add_neg] using
        (hasDerivAt_const_add_iff (-g.det)).2 (HasDerivAt.neg hd01)
    have hh := HasDerivAt.fun_sub hlin (hd02.mul_const H.det)
    simpa only [zero_mul,sub_zero] using hh
  have hn : HasDerivAt N (auxiliaryCofactor Γ H) 0 := by
    simp only [N,auxPerturb_cofactor]
    apply (hasDerivAt_const_add_iff (auxiliaryCofactor g Γ)).2
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (auxiliaryCofactor Γ H)
  have hDpos : 0 < D 0 := by rw [hd₀]; linarith
  have hsd : HasDerivAt (fun z => Real.sqrt (D z)) ((1/(2*ρ))*(-auxiliaryCofactor g H)) 0 := by
    simpa only [Function.comp_def,hd₀,ρ] using (Real.hasDerivAt_sqrt hDpos.ne').comp 0 hd
  have hR := HasDerivAt.const_mul (T/2) (HasDerivAt.fun_div hn hsd
    (show Real.sqrt (D 0) ≠ 0 from (Real.sqrt_pos.2 hDpos).ne'))
  rw [hd₀,hn₀] at hR
  change HasDerivAt (fun z => polyakovAuxReduced T (auxPerturb g H z) Γ)
    ((T/2)*((auxiliaryCofactor Γ H*ρ-auxiliaryCofactor g Γ*
      ((1/(2*ρ))*(-auxiliaryCofactor g H)))/ρ^2)) 0 at hR
  have hc : (T/2/ρ)*(auxiliaryCofactor Γ H+
      (auxiliaryCofactor g Γ/(2*(-g.det)))*auxiliaryCofactor g H) =
      (T/2)*((auxiliaryCofactor Γ H*ρ-auxiliaryCofactor g Γ*
        ((1/(2*ρ))*(-auxiliaryCofactor g H)))/ρ^2) := by
    rw [← hρsq]
    field_simp [hρ.ne'] <;> ring
  have he : (fun z => polyakovAuxReduced T (auxPerturb g H z) Γ) =ᶠ[nhds (0:ℝ)]
      fun z => polyakovAuxDensity T (auxPerturb g H z) Γ := by
    have hnear : ∀ᶠ z in nhds (0:ℝ), 0 < D z :=
      (isOpen_lt continuous_const (show Continuous D by
        simp only [D,auxPerturb_det_neg]
        fun_prop)).mem_nhds hDpos
    filter_upwards [hnear] with z hz
    exact (polyakovAuxDensity_regular T _ Γ (neg_pos.mp hz)).symm
  change HasDerivAt _ ((T/2/ρ)*_) _
  rw [hc]
  exact hR.congr_of_eventuallyEq he.symm

theorem polyakovAuxDensity_stationary_iff (T : ℝ) (g Γ : Sym2 ℝ)
    (hT : T ≠ 0) (hg : g.det < 0) :
    (∀ H : Sym2 ℝ, HasDerivAt (fun z => polyakovAuxDensity T (auxPerturb g H z) Γ) 0 0) ↔
      Γ = auxScale (auxTrace g Γ/2) g := by
  let c : ℝ := auxTrace g Γ/2
  have hρ : Real.sqrt (-g.det) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.mpr hg)).ne'
  have hc : auxiliaryCofactor g Γ/(2*(-g.det)) = -c := by
    unfold c auxTrace
    field_simp [hg.ne] <;> ring
  have hVar (H : Sym2 ℝ) := polyakovAuxDensity_variation T g Γ H hg
  constructor
  · intro hs
    have he (H : Sym2 ℝ) : auxiliaryCofactor Γ H + (-c)*auxiliaryCofactor g H = 0 := by
      have hh := (hVar H).unique (hs H)
      rw [hc] at hh
      exact (mul_eq_zero.mp hh).resolve_left (div_ne_zero (div_ne_zero hT (by norm_num)) hρ)
    have h0 : Γ.tt = c*g.tt := by
      have h := he ⟨0,0,1⟩
      norm_num [auxiliaryCofactor] at h
      linarith
    have h1 : Γ.ts = c*g.ts := by
      have h := he ⟨0,1,0⟩
      norm_num [auxiliaryCofactor] at h
      linarith
    have h2 : Γ.ss = c*g.ss := by
      have h := he ⟨1,0,0⟩
      norm_num [auxiliaryCofactor] at h
      linarith
    change Γ = auxScale c g
    cases Γ
    simp [auxScale] at h0 h1 h2 ⊢
    exact ⟨h0,h1,h2⟩
  · intro hs H
    have hh := hVar H
    have hzero : auxiliaryCofactor Γ H + (-c)*auxiliaryCofactor g H = 0 := by
      have hs' : Γ = auxScale c g := hs
      calc
        _ = auxiliaryCofactor (auxScale c g) H + (-c)*auxiliaryCofactor g H :=
          congrArg (fun m => auxiliaryCofactor m H + (-c)*auxiliaryCofactor g H) hs'
        _ = 0 := by unfold auxiliaryCofactor auxScale; ring
    simpa only [hc,hzero,mul_zero] using hh

theorem polyakovAuxDensity_positive_conformal (T c : ℝ) (g Γ : Sym2 ℝ)
    (hg : g.det < 0) (hc : 0 < c) (hΓ : Γ = auxScale c g) :
    polyakovAuxDensity T g Γ = -T*Real.sqrt (-Γ.det) := by
  have hDet : Γ.det = c^2*g.det := by
    rw [hΓ]
    unfold auxScale Sym2.det
    ring
  have hNum : auxiliaryCofactor g (auxScale c g) = 2*c*g.det := by
    unfold auxiliaryCofactor auxScale Sym2.det
    ring
  have hTr : auxTrace g Γ = 2*c := by
    rw [hΓ,auxTrace,hNum]
    field_simp [hg.ne]
  have hS : Real.sqrt (-Γ.det) = c*Real.sqrt (-g.det) := by
    rw [hDet,show -(c^2*g.det) = c^2*(-g.det) by ring,Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc.le]
  simp only [polyakovAuxDensity,hTr,hS]
  ring

#print axioms polyakovAuxDensity_variation
#print axioms polyakovAuxDensity_stationary_iff
#print axioms polyakovAuxDensity_positive_conformal

end SAQG.Foundation
