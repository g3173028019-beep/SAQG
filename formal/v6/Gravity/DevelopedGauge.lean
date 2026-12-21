import Gravity.LinearJump

/-! Intrinsic common-plane gluing at an arbitrary unit spacelike ray.
The boost is solved from equality of the physical tangent, not copied from
a rest-frame formula. Actual changes of flat and infinitesimal frames are
implemented as maps on first jets; conjugated transition parameters and
closed-loop gauge invariance follow. -/
namespace SAQG.Sections.Gravity
open SAQG.Gravity
noncomputable section

def normalSwap (u : NVec ℝ) : NVec ℝ := ⟨u.axis,u.time⟩

def matchesRay (before after : MetricJet ℝ) (v : NVec ℝ) (b : ℝ) : Prop :=
  boostJet b (metricFrame (1/2) before v) = metricFrame (1/2) after v

theorem boost_parameters_cancel (b c : ℝ) (v : NJet ℝ) :
    boostJet (-c) (boostJet b (boostJet c v))=boostJet b v := by
  rw [boost_jet_composes,boost_jet_composes]
  congr 1
  ring

private theorem match_components (p q : MetricJet ℝ) (v : NVec ℝ) (b : ℝ) :
    matchesRay p q v b ↔
      ((-(q.p00*v.time+q.p01*v.axis)+(p.p00*v.time+p.p01*v.axis))/2=b*v.axis ∧
       ((q.p01*v.time+q.p11*v.axis)-(p.p01*v.time+p.p11*v.axis))/2=b*v.time) := by
  unfold matchesRay
  constructor
  · intro h
    have ht := congrArg (fun w : NJet ℝ => w.dv.time) h
    have hx := congrArg (fun w : NJet ℝ => w.dv.axis) h
    simp only [boostJet,metricFrame,mulNV,raiseMetric,addNV] at ht hx
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨ht,hx⟩
    unfold boostJet metricFrame
    congr 1
    simp only [addNV,mulNV,raiseMetric]
    congr 1 <;> linarith

private theorem solveSpacelikeComponents (t x dt dx b : ℝ)
    (unit : x*x-t*t=1) (tangent : dt*t-dx*x=0) :
    (dt=b*x ∧ dx=b*t) ↔ b=dt*x-dx*t := by
  constructor
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]
    linear_combination -b*unit
  · intro hb
    constructor
    · linear_combination -dt*unit-t*tangent-x*hb
    · linear_combination -dx*unit-x*tangent-t*hb

theorem matchesRay_iff (p q : MetricJet ℝ) (v : NVec ℝ) (b : ℝ)
    (unit : eta v v=1) (tangent : perturb p v v=perturb q v v) :
    matchesRay p q v b ↔
      b= -(1/2)*(perturb q (normalSwap v) v-perturb p (normalSwap v) v) := by
  rw [match_components]
  have hu : v.axis*v.axis-v.time*v.time=1 := by unfold eta at unit; linarith
  rw [solveSpacelikeComponents _ _ _ _ _ hu]
  · have e :
       ((-(q.p00*v.time+q.p01*v.axis)+(p.p00*v.time+p.p01*v.axis))/2)*v.axis -
       (((q.p01*v.time+q.p11*v.axis)-(p.p01*v.time+p.p11*v.axis))/2)*v.time =
       -(1/2)*(perturb q (normalSwap v) v-perturb p (normalSwap v) v) := by
      simp [perturb,normalSwap]
      ring
    rw [e]
  · unfold perturb at tangent
    linear_combination tangent / 2

theorem matchesRay_existsUnique (p q : MetricJet ℝ) (v : NVec ℝ)
    (unit : eta v v=1) (tangent : perturb p v v=perturb q v v) :
    ∃! b, matchesRay p q v b := by
  exact ⟨_, (matchesRay_iff p q v _ unit tangent).mpr rfl,
    fun b h => (matchesRay_iff p q v b unit tangent).mp h⟩

/-- The ordinary finite, oriented Lorentz chart change, applied to both
levels of the jet. It need not be infinitesimal. -/
def flatChart (c s : ℝ) (v : NVec ℝ) : NVec ℝ :=
  ⟨c*v.time+s*v.axis,s*v.time+c*v.axis⟩

def flatChartJet (c s : ℝ) (v : NJet ℝ) : NJet ℝ :=
  ⟨flatChart c s v.v,flatChart c s v.dv⟩

theorem flatChart_isometry (c s : ℝ) (h : c*c-s*s=1) (u v : NVec ℝ) :
    eta (flatChart c s u) (flatChart c s v)=eta u v := by
  unfold flatChart eta
  linear_combination (-u.time*v.time+u.axis*v.axis)*h

theorem flatChart_inverse (c s : ℝ) (h : c*c-s*s=1) (v : NVec ℝ) :
    flatChart c (-s) (flatChart c s v)=v := by
  rcases v with ⟨t,x⟩
  unfold flatChart
  congr 1
  · linear_combination t*h
  · linear_combination x*h

theorem flatChart_commutes_boost (c s b : ℝ) (v : NJet ℝ) :
    flatChartJet c s (boostJet b v)=boostJet b (flatChartJet c s v) := by
  simp only [flatChartJet,flatChart,boostJet,addNV]
  congr 2 <;> ring

theorem boostJet_zero (v : NJet ℝ) : boostJet 0 v=v := by
  rcases v with ⟨a,⟨dt,dx⟩⟩
  simp [boostJet,addNV]

/-- This equation is obtained by composing actual forward/inverse changes
of the two frames, not by postulating a cochain identity on numbers. -/
theorem gauged_transition (v w : NJet ℝ) (b g₀ g₁ : ℝ)
    (hm : boostJet b v=w) :
    boostJet (b+g₁-g₀) (boostJet g₀ v)=boostJet g₁ w := by
  rw [←hm,boost_jet_composes,boost_jet_composes]
  congr 1
  ring

theorem boost_parameter_unique (v : NJet ℝ) (h : v.v.axis≠0) (b c : ℝ)
    (hw : boostJet b v=boostJet c v) : b=c := by
  have hproj := congrArg (fun j : NJet ℝ => j.dv.time) hw
  simp only [boostJet,addNV] at hproj
  have heq : b*v.v.axis=c*v.v.axis := by linarith
  exact mul_right_cancel₀ h heq

theorem gauged_transition_unique (v w : NJet ℝ) (b g₀ g₁ c : ℝ)
    (unit : eta v.v v.v=1) (hm : boostJet b v=w)
    (newMatch : boostJet c (boostJet g₀ v)=boostJet g₁ w) :
    c=b+g₁-g₀ := by
  apply boost_parameter_unique (boostJet g₀ v)
  · intro h
    change v.v.axis=0 at h
    unfold eta at unit
    rw [h] at unit
    nlinarith [sq_nonneg v.v.time]
  · exact newMatch.trans (gauged_transition v w b g₀ g₁ hm).symm

/-- Chronological composition along a list of cells, changing each local
jet chart by its own infinitesimal boost and keeping all endpoints. -/
def transportFrom {C : Type} (b : C → C → ℝ) (q : C) :
    List C → NJet ℝ → NJet ℝ
  | [], v => v
  | r::rs, v => transportFrom b r rs (boostJet (b q r) v)

def endCell {C : Type} (q : C) : List C → C
  | [] => q
  | r::rs => endCell r rs

theorem transport_gauge_endpoints {C : Type} (b : C → C → ℝ) (g : C → ℝ)
    (q : C) (rs : List C) (v : NJet ℝ) :
    transportFrom (fun q r => b q r+g r-g q) q rs (boostJet (g q) v)=
       boostJet (g (endCell q rs)) (transportFrom b q rs v) := by
  induction rs generalizing q v with
  | nil => rfl
  | cons r rs ih =>
    simp only [transportFrom,endCell]
    rw [gauged_transition v (boostJet (b q r) v) (b q r) (g q) (g r) rfl, ih]

theorem transportFrom_is_boost {C : Type} (b : C → C → ℝ)
    (q : C) (rs : List C) :
    ∃ c, ∀ v, transportFrom b q rs v=boostJet c v := by
  induction rs generalizing q with
  | nil => exact ⟨0, fun v => (boostJet_zero v).symm⟩
  | cons r rs ih =>
    obtain ⟨c,hc⟩ := ih r
    exact ⟨c+b q r,fun v => by
      rw [transportFrom,hc,boost_jet_composes]⟩

theorem transport_gauge_closed {C : Type} (b : C → C → ℝ) (g : C → ℝ)
    (q : C) (rs : List C) (cyclic : endCell q rs=q) (v : NJet ℝ) :
    transportFrom (fun q r => b q r+g r-g q) q rs v=transportFrom b q rs v := by
  have h := transport_gauge_endpoints b g q rs (boostJet (-g q) v)
  rw [cyclic,boost_jet_composes,add_neg_cancel,boostJet_zero] at h
  obtain ⟨c,hc⟩ := transportFrom_is_boost b q rs
  rw [h,hc,hc,boost_jet_composes,boost_jet_composes]
  congr 1
  ring

end
end SAQG.Sections.Gravity
