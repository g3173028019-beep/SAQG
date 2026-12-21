import Foundation.AmbientProperJunctionStress
import Foundation.LoadedCompactNullBoundary

/-! Original §3 reverse longitudinal-stress construction, lines 631–649.
The actual volume-density and inverse/conformal reconstruction use the
same contravariant sheet stress as the earlier metric variation. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1700000
namespace SAQG.Foundation.WessZumino

noncomputable section

def macroDensitizedStress (T : ℝ) (q t : Sym2 ℝ) : Sym2 ℝ :=
  auxScale (-Real.sqrt (-q.det)/T) t

def macroAuxiliary (T : ℝ) (q t : Sym2 ℝ) : Sym2 ℝ :=
  auxiliaryInverse (macroDensitizedStress T q t)

theorem reverseStress_scale_det (r : ℝ) (g : Sym2 ℝ) :
    (auxScale r g).det=r^2*g.det := by
  unfold auxScale Sym2.det
  ring

theorem reverseStress_inverse_det (g : Sym2 ℝ) (_h : g.det≠0) :
    (auxiliaryInverse g).det=(g.det)⁻¹ := by
  unfold auxiliaryInverse Sym2.det
  change g.ss/(g.tt*g.ss-g.ts*g.ts)*(g.tt/(g.tt*g.ss-g.ts*g.ts))-
    (-g.ts/(g.tt*g.ss-g.ts*g.ts))*(-g.ts/(g.tt*g.ss-g.ts*g.ts)) =
      (g.tt*g.ss-g.ts*g.ts)⁻¹
  field_simp [show g.tt*g.ss-g.ts*g.ts≠0 from _h]

theorem original_macro_densitized_det (T : ℝ) (q t : Sym2 ℝ) (hT : T≠0)
    (hq : q.det<0) (h : t.det*q.det=T^2) :
    (macroDensitizedStress T q t).det = -1 := by
  rw [macroDensitizedStress,reverseStress_scale_det,div_pow,neg_sq,
    Real.sq_sqrt (neg_nonneg.mpr hq.le)]
  field_simp [hT]
  linear_combination -h

theorem original_macro_auxiliary_densitized_inverse (T : ℝ) (q t : Sym2 ℝ) (hT : T≠0)
    (hq : q.det<0) (h : t.det*q.det=T^2) :
    (macroAuxiliary T q t).det=-1 ∧
    auxScale (Real.sqrt (-(macroAuxiliary T q t).det)) (auxiliaryInverse (macroAuxiliary T q t))=
      macroDensitizedStress T q t := by
  let d := macroDensitizedStress T q t
  have hd : d.det=-1 := original_macro_densitized_det T q t hT hq h
  have hd₀ : d.det≠0 := by rw [hd]; norm_num
  have H : (auxiliaryInverse d).det=-1 := by rw [reverseStress_inverse_det _ hd₀,hd]; norm_num
  change (auxiliaryInverse d).det=-1 ∧ _
  refine ⟨H,?_⟩
  change auxScale (Real.sqrt (-(auxiliaryInverse d).det)) (auxiliaryInverse (auxiliaryInverse d))=d
  have O : auxiliaryInverse (auxiliaryInverse d)=d := by
    change (⟨(auxiliaryInverse d).ss/(auxiliaryInverse d).det,
      -(auxiliaryInverse d).ts/(auxiliaryInverse d).det,
      (auxiliaryInverse d).tt/(auxiliaryInverse d).det⟩ : Sym2 ℝ)=d
    rw [H]
    rcases d with ⟨a,b,c⟩
    simp [auxiliaryInverse,hd,div_neg]
  rw [H,O]
  cases d
  simp [auxScale]

theorem macroDensitized_recover_stress (T : ℝ) (q t s : Sym2 ℝ) (hT : T≠0)
    (hq : q.det<0) (h : macroDensitizedStress T q t=macroDensitizedStress T q s) :
    t=s := by
  have C : -Real.sqrt (-q.det)/T≠0 :=
    div_ne_zero (neg_ne_zero.mpr (Real.sqrt_pos.2 (neg_pos.mpr hq)).ne') hT
  rcases t with ⟨a,b,c⟩
  rcases s with ⟨d,e,f⟩
  have p := mul_left_cancel₀ C (congrArg Sym2.tt h)
  have q := mul_left_cancel₀ C (congrArg Sym2.ts h)
  have r := mul_left_cancel₀ C (congrArg Sym2.ss h)
  change a=d at p
  change b=e at q
  change c=f at r
  rw [p,q,r]

theorem original_macroAuxiliary_gives_source_stress (T : ℝ) (q t : Sym2 ℝ) (hT : T≠0)
    (hq : q.det<0) (h : t.det*q.det=T^2) :
    ribbonSheetContravariantStress T q (macroAuxiliary T q t)=t := by
  obtain ⟨Hd,Hi⟩ := original_macro_auxiliary_densitized_inverse T q t hT hq h
  apply macroDensitized_recover_stress T q _ _ hT hq
  rw [←Hi]
  let C := macroAuxiliary T q t
  let r := Real.sqrt (-q.det)
  have r0 : r≠0 := (Real.sqrt_pos.2 (neg_pos.mpr hq)).ne'
  let k := Real.sqrt (-C.det)
  have E (a : ℝ) : (-r/T)*((-T)*k/r*a)=k*a := by
    field_simp [r0,hT]
  change (⟨(-r/T)*((-T)*k/r*(auxiliaryInverse C).tt),
      (-r/T)*((-T)*k/r*(auxiliaryInverse C).ts),
      (-r/T)*((-T)*k/r*(auxiliaryInverse C).ss)⟩ : Sym2 ℝ) =
    ⟨k*(auxiliaryInverse C).tt,k*(auxiliaryInverse C).ts,k*(auxiliaryInverse C).ss⟩
  rw [E,E,E]

def macroRestQ : Sym2 ℝ := ⟨-1,0,1⟩
def macroRestStress (T ρ : ℝ) : Sym2 ℝ := ⟨ρ,0,-T^2/ρ⟩

theorem macroRestAuxiliary_exact (T ρ : ℝ) (hT : 0<T) (hρ : T<ρ) :
    macroAuxiliary T macroRestQ (macroRestStress T ρ) = ⟨-T/ρ,0,ρ/T⟩ := by
  have ρ0 := (hT.trans hρ).ne'
  have d : (macroRestStress T ρ).det*macroRestQ.det=T^2 := by
    simp [macroRestStress,macroRestQ,Sym2.det]
    field_simp [ρ0]
  have hdet := original_macro_densitized_det T macroRestQ (macroRestStress T ρ)
    hT.ne' (by norm_num [macroRestQ,Sym2.det]) d
  let A := macroDensitizedStress T macroRestQ (macroRestStress T ρ)
  have aT : A.tt= -ρ/T := by
    norm_num [A,macroDensitizedStress,macroRestQ,macroRestStress,auxScale,Sym2.det]
    ring
  have aS : A.ts=0 := by
    norm_num [A,macroDensitizedStress,macroRestQ,macroRestStress,auxScale,Sym2.det]
  have aU : A.ss=T/ρ := by
    norm_num [A,macroDensitizedStress,macroRestQ,macroRestStress,auxScale,Sym2.det]
    field_simp [ρ0,hT.ne']
  change (⟨A.ss/A.det,-A.ts/A.det,A.tt/A.det⟩ : Sym2 ℝ)=⟨-T/ρ,0,ρ/T⟩
  rw [show A.det=-1 from hdet,aU,aS,aT]
  simp [div_neg,neg_div]

theorem original_both_auxiliary_null_directions_timelike (T ρ : ℝ) (hT : 0<T) (hρ : T<ρ)
    (s : ℝ) (hs : s^2=1) :
    let z : PlaneVector ℝ := ⟨1,s*T/ρ⟩
    (macroAuxiliary T macroRestQ (macroRestStress T ρ)).eval z=0 ∧ macroRestQ.eval z<0 := by
  let ρ0 := hT.trans hρ
  rw [macroRestAuxiliary_exact T ρ hT hρ]
  dsimp only
  constructor
  · unfold Sym2.eval
    dsimp only
    field_simp [ρ0.ne',hT.ne']
    rw [hs]
    ring
  · have hp : 0<T/ρ := div_pos hT ρ0
    have H : T/ρ<1 := (div_lt_one ρ0).2 hρ
    have hS : (s*T/ρ)^2=(T/ρ)^2 := by
      rw [mul_div_assoc,mul_pow,hs,one_mul]
    have E : macroRestQ.eval ⟨1,s*T/ρ⟩ = -1+(T/ρ)^2 := by
      simp [macroRestQ,Sym2.eval,←pow_two,hS]
    rw [E]
    nlinarith

#print axioms original_macro_densitized_det
#print axioms original_macro_auxiliary_densitized_inverse
#print axioms original_macroAuxiliary_gives_source_stress
#print axioms original_both_auxiliary_null_directions_timelike
end
end SAQG.Foundation.WessZumino
