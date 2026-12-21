import Causal.Section12TiltedAngular
import Causal.Section12LateralRate
/-! Explicit Schur elimination from three signed angular sums. This portion
does not require a fitted frequency, nor equal polar or equatorial measurements. -/
namespace SAQG.Causal.Section12
noncomputable section
set_option maxHeartbeats 1000000

def poleU (h k s E U V c vol D : ℝ) :=
  -c*sumLengthAngles h E U V northCol (tipCol h k s)/(8*vol*D^2)
def poleV (h k t E U V c vol D : ℝ) :=
  c*sumLengthAngles h E U V southCol (tipCol h k t)/(8*vol*D^2)
def poleUU (h k t s E U V c vol D : ℝ) :=
  -c*sumLengthAngles h E U V (tipCol h k t) (tipCol h k s)/(8*vol*D^3)
def mixedLateral (h k t s E U V c vol D : ℝ) :=
  -poleU h k s E U V c vol D * poleV h k t E U V c vol D /
    poleUU h k t s E U V c vol D

theorem signed_lateral_pole {h k t s E U V c vol D : ℝ} (hh : |h|<1)
    (ht : 0<t) (hs : 0<s) (he : 0<E) (hu : 0<U) (hv : 0<V)
    (hc : 0<c) (hz : 0<vol) (hw : 0<D) : poleUU h k t s E U V c vol D <0 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hh
  have hd : 0<1-h := by linarith
  have hf : 0<1+h := by linarith
  unfold poleUU
  rw [(tilted_three_contractions h k t s E U V hd.ne' hf.ne').2.2]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (by positivity)) (by positivity)

/-- Wedge:tilted from the three angular contractions. In particular the
square-root norm times the transverse volume is the only surviving cell
volume input. -/
theorem angular_schur_interval {h k E U V c vol sA x y : ℝ} (hh : |h|<1)
    (he : 0<E) (hu : 0<U) (hv : 0<V) (hc : 0<c) (hz : 0<vol) (ha : 0<sA)
    (hx : 0<x) (hy : x<y)
    (en : E+h*U/(1-h) ≠ 0) (es : E-h*V/(1+h) ≠ 0) :
    -1/(x*y*mixedLateral h k (sA*x) (sA*y) E U V c vol (sA*(y-x))) =
      (16*sA*vol/(9*c))*(y-x)/(x*y)*wedgeRate E U V h := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hh
  have hd : 0<1-h := by linarith
  have hf : 0<1+h := by linarith
  have ny := (lt_trans hx hy).ne'
  have t : 0<sA*x := mul_pos ha hx
  have s : 0<sA*y := mul_pos ha (lt_trans hx hy)
  have w : 0<sA*(y-x) := mul_pos ha (sub_pos.mpr hy)
  have p := tilted_three_contractions h k (sA*x) (sA*y) E U V hd.ne' hf.ne'
  let H := 2*E/((1-h)*(1+h))^2+(U/(1-h)^3+V/(1+h)^3)/2
  have Hpos : 0 < H := by unfold H; positivity
  have Npos : (2*E+((1+h)^2*U/(1-h)+(1-h)^2*V/(1+h))/2) =
      H*((1-h)*(1+h))^2 := by unfold H; field_simp [hd.ne',hf.ne']
  unfold mixedLateral poleU poleV poleUU wedgeRate
  rw [p.1,p.2.1,p.2.2,Npos]
  rw [← show H=2*E/((1-h)*(1+h))^2+(U/(1-h)^3+V/(1+h)^3)/2 from rfl]
  generalize E+h*U/(1-h) = P at en ⊢
  generalize E-h*V/(1+h) = Q at es ⊢
  field_simp [hd.ne',hf.ne',Hpos.ne',en,es,ny,hx.ne',ha.ne',w.ne',hc.ne',hz.ne',
    (sub_pos.mpr hy).ne']
  <;> ring

#print axioms signed_lateral_pole
#print axioms angular_schur_interval
end
end SAQG.Causal.Section12
