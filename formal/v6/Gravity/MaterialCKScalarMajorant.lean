import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! A convergent explicit scalar majorizing germ for the standard
quasilinear reduction of the genuinely coupled Cauchy-Kowalevski
existence argument (SAQG original §9, 2695–2726).
Here p=(t,z), z being the sum of the spatial coordinates.
This file proves the classical analytic majorant itself, not a
coupled-system existence theorem. No normal PDE is assumed solved. -/
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialCK
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
noncomputable section

def discriminant (R C k : ℝ) (p : ℝ×ℝ) : ℝ :=
  (R-p.2)^2-4*k*C*R*p.1

def scalarMajorant (R C k : ℝ) (p : ℝ×ℝ) : ℝ :=
  ((R-p.2)-Real.sqrt (discriminant R C k p))/(2*k)

def majorantDomain (R C k : ℝ) : Set (ℝ×ℝ) :=
  {p | p.2<R ∧ 0<discriminant R C k p}

theorem scalar_majorant_domain_open (R C k : ℝ) : IsOpen (majorantDomain R C k) := by
  have CC : Continuous (discriminant R C k) := by unfold discriminant; fun_prop
  change IsOpen ({p : ℝ×ℝ | p.2<R} ∩ {p | 0<discriminant R C k p})
  exact (isOpen_lt continuous_snd continuous_const).inter (isOpen_lt continuous_const CC)

theorem scalar_majorant_domain_origin (R C k : ℝ) (hr : 0<R) :
    (0,0) ∈ majorantDomain R C k := by
  exact ⟨hr,by simpa [discriminant] using sq_pos_of_pos hr⟩

theorem scalar_majorant_initial_zero (R C k z : ℝ) (hz : z<R) :
    scalarMajorant R C k (0,z)=0 := by
  simp [scalarMajorant,discriminant,Real.sqrt_sq (sub_nonneg.mpr hz.le)]

theorem scalar_majorant_analytic (R C k : ℝ) :
    AnalyticOnNhd ℝ (scalarMajorant R C k) (majorantDomain R C k) := by
  intro p hp
  have δ : AnalyticAt ℝ (discriminant R C k) p := by
    unfold discriminant
    exact ((analyticAt_const.sub analyticAt_snd).pow 2).sub (analyticAt_const.mul analyticAt_fst)
  have logδ := (analyticAt_log (x:=discriminant R C k p) hp.2).comp δ
  have E : AnalyticAt ℝ (fun q => Real.exp (Real.log (discriminant R C k q)/2)) p :=
    analyticAt_rexp.comp (logδ.div_const (c:=2))
  have S : AnalyticAt ℝ (fun q => Real.sqrt (discriminant R C k q)) p := by
    apply E.congr
    filter_upwards [Filter.Tendsto.eventually_const_lt (show 0<discriminant R C k p from hp.2) δ.continuousAt.tendsto] with q hq
    rw [← Real.log_sqrt hq.le,Real.exp_log (Real.sqrt_pos.2 hq)]
  exact ((analyticAt_const.sub analyticAt_snd).sub S).div_const (c:=2*k)

theorem scalar_majorant_normal_D (R C k t z : ℝ) (hk : 0<k)
    (hd : 0<discriminant R C k (t,z)) :
    HasDerivAt (fun s => scalarMajorant R C k (s,z))
      (C*R/Real.sqrt (discriminant R C k (t,z))) t := by
  have F : HasDerivAt (fun s => discriminant R C k (s,z)) (-(4*k*C*R)) t := by
    exact (hasDerivAt_const t ((R-z)^2)).sub (((hasDerivAt_id t).const_mul (4*k*C*R)))
      |>.congr_deriv (by ring)
  have Q := (Real.hasDerivAt_sqrt hd.ne').comp t F
  have A := ((hasDerivAt_const t (R-z)).sub Q).div_const (2*k)
  refine A.congr_deriv ?_
  field_simp [hk.ne',(Real.sqrt_pos.2 hd).ne']
  ring

theorem scalar_majorant_tangent_D (R C k t z : ℝ) (hk : 0<k)
    (hd : 0<discriminant R C k (t,z)) :
    HasDerivAt (fun y => scalarMajorant R C k (t,y))
      (((R-z)/Real.sqrt (discriminant R C k (t,z))-1)/(2*k)) z := by
  have G : HasDerivAt (fun y => R-y) (-1:ℝ) z :=
    ((hasDerivAt_const z R).sub (hasDerivAt_id z)).congr_deriv (by simp)
  have F : HasDerivAt (fun y => discriminant R C k (t,y)) (-2*(R-z)) z := by
    exact ((G.pow 2).sub (hasDerivAt_const z (4*k*C*R*t))).congr_deriv (by ring)
  have Q := (Real.hasDerivAt_sqrt hd.ne').comp z F
  have A := (G.sub Q).div_const (2*k)
  refine A.congr_deriv ?_
  field_simp [hk.ne',(Real.sqrt_pos.2 hd).ne']
  ring

theorem scalar_majorant_actual_denominator (R C k t z : ℝ) (hk : 0<k)
    (h : (t,z)∈majorantDomain R C k) :
    0<R-z-k*scalarMajorant R C k (t,z) := by
  have E : R-z-k*scalarMajorant R C k (t,z) =
      (R-z+Real.sqrt (discriminant R C k (t,z)))/2 := by
    unfold scalarMajorant
    field_simp [hk.ne']
    ring
  rw [E]
  exact div_pos (add_pos (sub_pos.mpr h.1) (Real.sqrt_pos.2 h.2)) (by norm_num)

theorem actual_scalar_majorant_equation (R C k : ℝ) (hk : 0<k) (t z : ℝ)
    (h : (t,z)∈majorantDomain R C k) :
    deriv (fun s => scalarMajorant R C k (s,z)) t =
      (C*R)/(R-z-k*scalarMajorant R C k (t,z)) *
        (1+k*deriv (fun y => scalarMajorant R C k (t,y)) z) := by
  rw [(scalar_majorant_normal_D R C k t z hk h.2).deriv,
    (scalar_majorant_tangent_D R C k t z hk h.2).deriv]
  have D := scalar_majorant_actual_denominator R C k t z hk h
  let v := Real.sqrt (discriminant R C k (t,z))
  have V : v≠0 := (Real.sqrt_pos.2 h.2).ne'
  have E : R-z-k*scalarMajorant R C k (t,z)=(R-z+v)/2 := by
    unfold scalarMajorant v
    field_simp [hk.ne']
    ring
  rw [E] at D ⊢
  change C*R/v = C*R/((R-z+v)/2) * (1+k*(((R-z)/v-1)/(2*k)))
  have A : R-z+v≠0 := by linarith
  field_simp [hk.ne',V,A]
  ring

end
end SAQG.Sections.Gravity.MaterialCK

#print axioms SAQG.Sections.Gravity.MaterialCK.scalar_majorant_domain_open
#print axioms SAQG.Sections.Gravity.MaterialCK.scalar_majorant_domain_origin
#print axioms SAQG.Sections.Gravity.MaterialCK.scalar_majorant_initial_zero
#print axioms SAQG.Sections.Gravity.MaterialCK.scalar_majorant_analytic
#print axioms SAQG.Sections.Gravity.MaterialCK.scalar_majorant_normal_D
#print axioms SAQG.Sections.Gravity.MaterialCK.scalar_majorant_tangent_D
#print axioms SAQG.Sections.Gravity.MaterialCK.actual_scalar_majorant_equation
