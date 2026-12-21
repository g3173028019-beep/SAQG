import Gravity.NormalPlaneWarpedJet
import Mathlib.Tactic.Linarith

/-! The unvaried transverse equations for the §29 held-load collision:
the trace is taken in the actual four-dimensional inverse metric.
No spherical or constant Gaussian curvature assumption is needed. -/
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace SAQG.Full.Gravity.Section29

structure HeldLoad where
  rho : ℝ
  juu : ℝ
  juv : ℝ
  jvv : ℝ

def HeldLoad.stress (S : HeldLoad) (D : WarpJet) (i j : I4) : ℝ :=
  if i=0 ∧ j=0 then S.juu/D.r else if nondiag i j then (S.rho*D.E+S.juv)/D.r
  else if i=1 ∧ j=1 then S.jvv/D.r else 0

def HeldLoad.metricTrace (S : HeldLoad) (D : WarpJet) : ℝ :=
  s4 (fun i => s4 (fun j => gi D i j * S.stress D i j))

def HeldLoad.traceReversed (S : HeldLoad) (D : WarpJet) (i j : I4) : ℝ :=
  S.stress D i j - S.metricTrace D * g D i j / 2

theorem held_load_full_trace (D : WarpJet) (S : HeldLoad) (hE : D.E ≠ 0) :
    S.metricTrace D = -2*(S.rho+S.juv/D.E)/D.r := by
  simp [HeldLoad.metricTrace,HeldLoad.stress,s4,gi,nondiag,deltaS,screen]
  field_simp [hE]
  <;> ring

theorem held_load_trace_reversed_uv (D : WarpJet) (S : HeldLoad) (hE : D.E ≠ 0) :
    S.traceReversed D 0 1 = 0 := by
  rw [HeldLoad.traceReversed, held_load_full_trace D S hE]
  simp [HeldLoad.stress,g,nondiag]
  field_simp [hE]
  <;> ring

theorem held_load_trace_reversed_screen (D : WarpJet) (S : HeldLoad) (hE : D.E ≠ 0)
    (hr : D.r ≠ 0) (i j : I4) (hi : screen i) (hj : screen j) :
    S.traceReversed D i j = (S.rho+S.juv/D.E)*deltaS i j := by
  rw [HeldLoad.traceReversed, held_load_full_trace D S hE]
  fin_cases i <;> fin_cases j <;> simp [screen] at hi hj <;>
    simp [HeldLoad.stress,g,nondiag,deltaS,screen] <;> field_simp [hr,hE]

theorem held_load_trace_reversed_null (D : WarpJet) (S : HeldLoad) :
    S.traceReversed D 0 0 = S.juu/D.r ∧ S.traceReversed D 1 1=S.jvv/D.r := by
  simp [HeldLoad.traceReversed,HeldLoad.stress,g,nondiag,deltaS,screen]

theorem held_load_trace_reversed_axial_transverse (D : WarpJet) (S : HeldLoad)
    (a i : I4) (ha : ¬ screen a) (hi : screen i) : S.traceReversed D a i = 0 := by
  fin_cases a <;> fin_cases i <;> simp [screen] at ha hi <;>
    simp [HeldLoad.traceReversed,HeldLoad.stress,g,nondiag,deltaS,screen]

/-- Exact trace-reversed equations of a held-load event. The independent
pointwise quiet density is essential: an averaged relation is not used. -/
theorem pointwise_held_load_lift (D : WarpJet) (S : HeldLoad) (F : ℝ)
    (hE : D.E ≠ 0) (hr : D.r ≠ 0) (hF : F ≠ 0) (quiet : S.rho=2*F*screenK D) :
    ((ricci D 2 2 = S.traceReversed D 2 2/(2*F)) ∧
      (ricci D 0 1 = S.traceReversed D 0 1/(2*F))) ↔
    (D.ruv=S.juv/(2*F) ∧ D.suv= -D.ruv/(2*D.r)+D.ru*D.rv/(4*D.r^2)) := by
  rw [warp_ricci_xx D hE hr,warp_ricci_uv D hE hr,
    held_load_trace_reversed_screen D S hE hr 2 2 (by simp [screen]) (by simp [screen]),
    held_load_trace_reversed_uv D S hE,quiet]
  norm_num [deltaS,screen]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · field_simp [hE,hF] at a ⊢
      nlinarith
    · field_simp [hr] at b ⊢
      nlinarith
  · rintro ⟨a,b⟩
    constructor
    · rw [a]
      field_simp [hE,hF]
    · rw [b]
      field_simp [hr]
      <;> ring

/-- h_kk=0 cleans out quiet tension, U and the trace piece; this is
the literal null h equation with X'=F, X''=0, and Z=F/(2r). -/
theorem held_load_null_equations (D : WarpJet) (S : HeldLoad) (F : ℝ)
    (hE : D.E ≠ 0) (hr : D.r ≠ 0) (hF : F ≠ 0) :
    ((ricci D 0 0 = S.traceReversed D 0 0/(2*F)) ↔
      (-F*(D.ruu-2*D.su*D.ru)+F/(2*D.r)*D.ru^2=S.juu/2)) ∧
    ((ricci D 1 1 = S.traceReversed D 1 1/(2*F)) ↔
      (-F*(D.rvv-2*D.sv*D.rv)+F/(2*D.r)*D.rv^2=S.jvv/2)) := by
  rw [warp_ricci_uu D hE hr,warp_ricci_vv D hE hr,
    (held_load_trace_reversed_null D S).1,(held_load_trace_reversed_null D S).2]
  constructor <;> constructor <;> intro h
  · have hh := congrArg (fun x : ℝ => x*(F*D.r)) h
    field_simp [hr,hF] at hh ⊢
    nlinarith
  · have hh := congrArg (fun x : ℝ => x/(F*D.r)) h
    field_simp [hr,hF] at hh ⊢
    nlinarith
  · have hh := congrArg (fun x : ℝ => x*(F*D.r)) h
    field_simp [hr,hF] at hh ⊢
    nlinarith
  · have hh := congrArg (fun x : ℝ => x/(F*D.r)) h
    field_simp [hr,hF] at hh ⊢
    nlinarith


theorem held_load_trace_reversed_symmetric (D : WarpJet) (S : HeldLoad) (i j : I4) :
    S.traceReversed D i j=S.traceReversed D j i := by
  fin_cases i <;> fin_cases j <;>
    norm_num [HeldLoad.traceReversed,HeldLoad.stress,g,nondiag,deltaS,screen]

/-- There are no additional transverse constraints on the regular
pointwise solution in this same held-source experiment. -/
theorem held_load_all_four_dimensional_components (D : WarpJet) (S : HeldLoad) (F : ℝ)
    (hE : D.E ≠ 0) (hr : D.r ≠ 0) (hF : F ≠ 0) (quiet : S.rho=2*F*screenK D)
    (mixed : D.ruv=S.juv/(2*F) ∧ D.suv= -D.ruv/(2*D.r)+D.ru*D.rv/(4*D.r^2))
    (nu : -F*(D.ruu-2*D.su*D.ru)+F/(2*D.r)*D.ru^2=S.juu/2)
    (nv : -F*(D.rvv-2*D.sv*D.rv)+F/(2*D.r)*D.rv^2=S.jvv/2) :
    ∀ i j : I4, ricci D i j = S.traceReversed D i j/(2*F) := by
  have m := (pointwise_held_load_lift D S F hE hr hF quiet).2 mixed
  have n := held_load_null_equations D S F hE hr hF
  have hz (i j : I4) (hi : ¬ screen i) (hj : screen j) := held_load_trace_reversed_axial_transverse D S i j hi hj
  have hT (i j : I4) (hi : screen i) (hj : screen j) :=
    held_load_trace_reversed_screen D S hE hr i j hi hj
  have hyy : ricci D 3 3 = S.traceReversed D 3 3/(2*F) := by
    have mxx := m.1
    rw [warp_ricci_xx D hE hr, hT 2 2 (by simp [screen]) (by simp [screen])] at mxx
    rw [warp_ricci_yy D hE hr, hT 3 3 (by simp [screen]) (by simp [screen])]
    simpa [deltaS,screen] using mxx
  have hzero (i j : I4) (hi : ¬ screen i) (hj : screen j) : S.traceReversed D i j/(2*F)=0 := by
    rw [hz i j hi hj,zero_div]
  have hzero' (i j : I4) (hi : screen i) (hj : ¬ screen j) : S.traceReversed D i j/(2*F)=0 := by
    rw [held_load_trace_reversed_symmetric D S i j]
    exact hzero j i hj hi
  intro i j
  fin_cases i <;> fin_cases j
  · exact n.1.mpr nu
  · exact m.2
  · change ricci D 0 2 = S.traceReversed D 0 2/(2*F)
    rw [warp_ricci_ux D hE hr,hzero 0 2 (by simp [screen]) (by simp [screen])]
  · change ricci D 0 3 = S.traceReversed D 0 3/(2*F)
    rw [warp_ricci_uy D hE hr,hzero 0 3 (by simp [screen]) (by simp [screen])]
  · change ricci D 1 0 = S.traceReversed D 1 0/(2*F)
    rw [held_load_trace_reversed_symmetric D S 1 0, warp_ricci_vu D hE hr, ← warp_ricci_uv D hE hr]
    exact m.2
  · exact n.2.mpr nv
  · change ricci D 1 2 = S.traceReversed D 1 2/(2*F)
    rw [warp_ricci_vx D hE hr,hzero 1 2 (by simp [screen]) (by simp [screen])]
  · change ricci D 1 3 = S.traceReversed D 1 3/(2*F)
    rw [warp_ricci_vy D hE hr,hzero 1 3 (by simp [screen]) (by simp [screen])]
  · change ricci D 2 0 = S.traceReversed D 2 0/(2*F)
    rw [warp_ricci_xu D hE hr,hzero' 2 0 (by simp [screen]) (by simp [screen])]
  · change ricci D 2 1 = S.traceReversed D 2 1/(2*F)
    rw [warp_ricci_xv D hE hr,hzero' 2 1 (by simp [screen]) (by simp [screen])]
  · exact m.1
  · change ricci D 2 3 = S.traceReversed D 2 3/(2*F)
    rw [warp_ricci_xy D hE hr,hT 2 3 (by simp [screen]) (by simp [screen])]
    simp [deltaS]
  · change ricci D 3 0 = S.traceReversed D 3 0/(2*F)
    rw [warp_ricci_yu D hE hr,hzero' 3 0 (by simp [screen]) (by simp [screen])]
  · change ricci D 3 1 = S.traceReversed D 3 1/(2*F)
    rw [warp_ricci_yv D hE hr,hzero' 3 1 (by simp [screen]) (by simp [screen])]
  · change ricci D 3 2 = S.traceReversed D 3 2/(2*F)
    rw [warp_ricci_yx D hE hr,hT 3 2 (by simp [screen]) (by simp [screen])]
    simp [deltaS]
  · exact hyy

#print axioms held_load_trace_reversed_symmetric
#print axioms held_load_all_four_dimensional_components

#print axioms held_load_full_trace
#print axioms held_load_trace_reversed_uv
#print axioms held_load_trace_reversed_screen
#print axioms held_load_trace_reversed_null
#print axioms held_load_trace_reversed_axial_transverse
#print axioms pointwise_held_load_lift
#print axioms held_load_null_equations
end SAQG.Full.Gravity.Section29
