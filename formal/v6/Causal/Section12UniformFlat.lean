import Causal.Section12UniformInterior
import Causal.Section12NativeFiniteTilt
import Mathlib.Analysis.Analytic.Uniqueness
/-! A single two-parameter open flatness neighborhood, uniform in all
positive widths. Uses analyticity of the source signed defects *on the
strict branch* and their actual geometric vanishing on short radial paths.
This avoids interchanging the zero-width and near-axis limits. -/
namespace SAQG.Causal.FacetTransport
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 650000

def tiltRad (x y h b t : ℝ) := lateralRegistration x y (t*(h+b*x)) (t*(h+b*y))
theorem lateral_radial_ident (x y h b t : ℝ) :
    lateralLineRegistration x y (t*h) (t*b)=tiltRad x y h b t := by
  unfold lateralLineRegistration tiltRad;congr 1 <;> ring

private theorem radial_analytic (x y h b : ℝ) : ContDiff ℝ ω (tiltRad x y h b) := by
  have P (i : TentVertex) : ContDiff ℝ ω (fun t : ℝ=>lateralPoint x y (t*(h+b*x)) (t*(h+b*y)) i) := by
    cases i <;> dsimp [lateralPoint] <;> fun_prop
  have S (i j : TentVertex) : ContDiff ℝ ω (fun t=>
      lateralSquared x y (t*(h+b*x)) (t*(h+b*y)) i j-(referenceSquared ℚ i j:ℝ)) := by
    let p := fun t : ℝ=>lateralPoint x y (t*(h+b*x)) (t*(h+b*y))
    let v := fun t=>p t i-p t j
    have C : ContDiff ℝ ω v := (P i).sub (P j)
    change ContDiff ℝ ω (fun t=>referenceMetric (v t) (v t)-_) 
    unfold referenceMetric obliqueEuclidean referenceTiltForm;fun_prop
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact S .old .new
  · exact S .old (.shell .E₁)
  · exact S .old (.shell .E₂)
  · exact S .old (.shell .E₃)
  · exact S .old (.shell .U)
  · exact S .old (.shell .V)
  · exact S .new (.shell .E₁)
  · exact S .new (.shell .E₂)
  · exact S .new (.shell .E₃)
  · exact S .new (.shell .U)
  · exact S .new (.shell .V)

theorem defect_independent_of_width {x y X Y h b : ℝ} (W : x<y) (V : X<Y) (A : lineA b≠0)
    (i : ClosedHingeIndex) :
    closedDefect (lateralLineRegistration x y h b) i=closedDefect (lateralLineRegistration X Y h b) i := by
  have P (j k) : registeredPoleGram (lateralLineRegistration x y h b) j k=
      registeredPoleGram (lateralLineRegistration X Y h b) j k := by
    rw [native_tilted_first_gram W A,native_tilted_first_gram V A]
  have S (i j k): registeredStarGram (lateralLineRegistration x y h b) i j k=
      registeredStarGram (lateralLineRegistration X Y h b) i j k := by unfold registeredStarGram starGramOf;simp only [P]
  cases i with
  | inl p => simp only [closedDefect,polarDefect,polarTurn,polarRayU,polarRayV,polarCross,S]
  | inr k => simp only [closedDefect,eqDefect,eqTurn,eqRaySq,eqPoleSq,eqCross,S]

theorem native_flat_uniform_width :
    ∀ᶠ hb : ℝ×ℝ in 𝓝 (0,0), ∀ X Y : ℝ, X<Y→∀ i,closedDefect (lateralLineRegistration X Y hb.1 hb.2) i=0 := by
  let Good := fun hb : ℝ×ℝ => ∀ X Y : ℝ,X<Y→ClosedBranchAt (lateralLineRegistration X Y hb.1 hb.2)
  obtain ⟨ε,E,H⟩ := Metric.mem_nhds_iff.mp (show {u | Good u} ∈ 𝓝 (0,0) from native_closed_branch_uniform_width)
  filter_upwards [Metric.ball_mem_nhds ((0,0):ℝ×ℝ) E,lineA_near_origin_pos] with hb J A X Y w i
  let f := fun t : ℝ=>closedDefect (tiltRad 1 2 hb.1 hb.2 t) i
  have C (t : ℝ) (T : t∈Icc 0 1) : Good (t•hb) := by
    apply H
    change dist (t•hb) (0:ℝ×ℝ)<ε
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg T.1]
    have Z : ‖hb‖<ε := by change dist hb (0:ℝ×ℝ)<ε at J; rwa [dist_zero_right] at J
    exact (mul_le_of_le_one_left (norm_nonneg hb) T.2).trans_lt Z
  have aF : AnalyticOnNhd ℝ f (Icc 0 1) := by
    intro t ht
    have B := C t ht 1 2 (by norm_num)
    change ClosedBranchAt (lateralLineRegistration 1 2 (t*hb.1) (t*hb.2)) at B
    rw [lateral_radial_ident] at B
    exact ((actual_closed_defect_smooth ω _ B i).comp t (radial_analytic 1 2 hb.1 hb.2).contDiffAt).analyticAt
  have e : f=ᶠ[𝓝 (0:ℝ)] fun _=>0 :=
    (finite_flat_defects_near (by norm_num : (1:ℝ)≤1) (by norm_num : (1:ℝ)<2) (by norm_num)
      (hb.1+hb.2*1) (hb.1+hb.2*2)).mono fun t a=>a i
  have K := aF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Icc (by simp : (0:ℝ)∈Icc 0 1) e (by simp : (1:ℝ)∈Icc 0 1)
  rw [defect_independent_of_width w (by norm_num : (1:ℝ)<2) A.ne' i]
  change closedDefect (tiltRad 1 2 hb.1 hb.2 1) i=0 at K
  rw [←lateral_radial_ident,one_mul,one_mul] at K;exact K

#print axioms lateral_radial_ident
#print axioms defect_independent_of_width
#print axioms native_flat_uniform_width
end
end SAQG.Causal.FacetTransport
