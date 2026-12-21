import Causal.NorthActionBranch

/-! §12.2–12.3 (wedge:row, wedge:gram, wedge:angle).
The local differentiated formulas use the same independent-length domain
and the same north hinge as the measured native ring. The second variation
of the north contribution to *assembled pole work* is not the Hessian of
the isolated product A*ε: its angular-work term cancels only after
Schläfli for all hinges, and the other four interior stars remain. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section

theorem north_length_entry_smooth (n : WithTop ℕ∞) (i j : TentVertex) :
    ContDiff ℝ n (fun d : NorthLengthVariation => referenceVaried d i j) := by
  unfold referenceVaried
  apply contDiff_const.add
  cases i <;> cases j <;> first | exact contDiff_const | exact contDiff_apply ℝ (fun _ : Fin 11 => ℝ) _

theorem north_hinge_gram_smooth (n : WithTop ℕ∞) (r s : TentVertex) :
    ContDiff ℝ n (fun d => northHingeGram d r s) := by
  unfold northHingeGram apexGram
  exact (((north_length_entry_smooth n .old r).add (north_length_entry_smooth n .old s)).sub
    (north_length_entry_smooth n r s)).div_const 2

theorem north_hinge_det_pos (d : NorthLengthVariation) (h : NativeBranchAt d) :
    0<northHingeDet d := by
  rw [actual_hinge_determinant d h 0]
  obtain ⟨ha,hc,_⟩ := (ringGram d 0).spatial.pivot_roots_positive ((h 0).1 false).facet
  exact mul_pos (pow_pos ha _) (pow_pos hc _)

theorem north_projection_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    (h : NativeBranchAt d) (r s : TentVertex) :
    ContDiffAt ℝ n (fun p => northProjection p r s) d := by
  let D (p : NorthLengthVariation) (a b : TentVertex) := northHingeGram p a b
  have Dn (a b : TentVertex) : ContDiff ℝ n (fun p => D p a b) := north_hinge_gram_smooth n a b
  have den : ContDiffAt ℝ n northHingeDet d :=
    (((Dn .new .new).mul (Dn (.shell .U) (.shell .U))).sub
      ((Dn .new (.shell .U)).pow 2)).contDiffAt
  have v₀ := ((Dn (.shell .U) (.shell .U)).mul (Dn r .new)).mul (Dn .new s)
  have v₁ := (Dn .new (.shell .U)).mul
    (((Dn r .new).mul (Dn (.shell .U) s)).add ((Dn r (.shell .U)).mul (Dn .new s)))
  have v₂ := ((Dn .new .new).mul (Dn r (.shell .U))).mul (Dn (.shell .U) s)
  exact (Dn r s).contDiffAt.sub (((v₀.sub v₁).add v₂).contDiffAt.div den (north_hinge_det_pos d h).ne')

theorem north_turn_jointly_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    (h : NativeBranchAt d) (k : Fin 3) :
    ContDiffAt ℝ n (fun p => northLengthTurn p k) d := by
  have DU : ContDiffAt ℝ n (fun p => northU p k) d := north_projection_smooth n d h _ _
  have DV : ContDiffAt ℝ n (fun p => northV p k) d := north_projection_smooth n d h _ _
  have DG : ContDiffAt ℝ n (fun p => northCross p k) d := north_projection_smooth n d h _ _
  obtain ⟨hu,hv,gap⟩ := north_gram_strict d h k
  have hg : 0<northCross d k^2-northU d k*northV d k := by
    rw [gap]
    exact pow_pos (native_order_is_positive d h k) 2
  -- Sign is fixed locally in all eleven independent coordinates.
  have hgn : northCross d k≠0 := gram_cross_nonzero_of_strict_gap hu hv hg
  have ev : ∀ᶠ p in 𝓝 d, normalGramSign (northCross p k)=normalGramSign (northCross d k) := by
    rcases lt_or_gt_of_ne hgn with hn | hp
    · filter_upwards [DG.continuousAt.eventually (eventually_lt_nhds hn)] with p hp
      simp [normalGramSign,hn,hp]
    · filter_upwards [DG.continuousAt.eventually (eventually_gt_nhds hp)] with p hp'
      simp [normalGramSign,not_lt_of_gt hp,not_lt_of_gt hp']
  have nr : ContDiffAt ℝ n
      (fun p => -normalGramSign (northCross d k)*√(northCross p k^2-northU p k*northV p k)) d :=
    contDiffAt_const.mul (((DG.pow 2).sub (DU.mul DV)).sqrt hg.ne')
  have dr := (DU.sqrt hu.ne').mul (DV.sqrt hv.ne')
  have q := nr.div dr (mul_ne_zero (Real.sqrt_pos.2 hu).ne' (Real.sqrt_pos.2 hv).ne')
  have a : ContDiff ℝ n Real.arsinh := Real.contDiff_arsinh
  have sq := a.contDiffAt.comp d q
  refine sq.congr_of_eventuallyEq ?_
  filter_upwards [ev] with p hp
  simp only [northLengthTurn,canonicalGramTurn,GramSignedTurn,hp,Function.comp_apply,Pi.div_apply]

theorem north_defect_jointly_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    (h : NativeBranchAt d) : ContDiffAt ℝ n northLengthDefect d :=
  ((north_turn_jointly_smooth n d h 0).add (north_turn_jointly_smooth n d h 1)).add
    (north_turn_jointly_smooth n d h 2)

theorem north_area_discriminant (d : NorthLengthVariation) :
    triangleDiscriminant (referenceVaried d .old .new) (referenceVaried d .old (.shell .U))
      (referenceVaried d .new (.shell .U)) = 4*northHingeDet d := by
  unfold northHingeDet hingeGramDet northHingeGram apexGram triangleDiscriminant
  rw [referenceLength_diag d .new,referenceLength_diag d (.shell .U)]
  ring

def northArea (d : NorthLengthVariation) : ℝ :=
  hingeArea (referenceVaried d .old .new) (referenceVaried d .old (.shell .U))
    (referenceVaried d .new (.shell .U))

theorem north_area_jointly_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    (h : NativeBranchAt d) : ContDiffAt ℝ n northArea d := by
  have hn (r s : TentVertex) := north_hinge_gram_smooth n r s
  have den : ContDiffAt ℝ n northHingeDet d :=
    (((hn .new .new).mul (hn (.shell .U) (.shell .U))).sub ((hn .new (.shell .U)).pow 2)).contDiffAt
  have eq : northArea = fun p => √(4*northHingeDet p)/4 := by
    funext q
    simp only [northArea,hingeArea,north_area_discriminant]
  rw [eq]
  have den4 : ContDiffAt ℝ n (fun p => 4*northHingeDet p) d := contDiffAt_const.mul den
  exact (den4.sqrt (mul_ne_zero (by norm_num) (north_hinge_det_pos d h).ne')).div_const 4

def northAction (charge : ℝ) (d : NorthLengthVariation) : ℝ :=
  charge*northArea d*northLengthDefect d

/-- The actual north hinge term +c A_U ε_U in the finite length action
is jointly C² on a single open set in all eleven independent lengths. -/
theorem north_action_actual_open_C2 (charge : ℝ) :
    ∃ U : Set NorthLengthVariation, IsOpen U ∧ (0 : NorthLengthVariation)∈U ∧
      ∀ d∈U, ContDiffAt ℝ 2 (northAction charge) d ∧
        ∃ (R : NorthRing (referenceVaried d)) (M : MeasuredNorthRing R),
          northAction charge d=charge*northArea d*M.defect := by
  obtain ⟨U,ho,h₀,hU⟩ := reference_ring_measured_branch_common_open
  refine ⟨U,ho,h₀,fun d hd => ⟨?_, actualNativeRing d (hU d hd),actualMeasuredNativeRing d (hU d hd),?_⟩⟩
  · exact (contDiffAt_const.mul (north_area_jointly_smooth 2 d (hU d hd))).mul
      (north_defect_jointly_smooth 2 d (hU d hd))
  · simp only [northAction,north_length_defect_is_native d (hU d hd)]

def northLine (d v : NorthLengthVariation) (t : ℝ) : NorthLengthVariation := d+t • v

theorem north_line_smooth (n : WithTop ℕ∞) (d v : NorthLengthVariation) :
    ContDiff ℝ n (northLine d v) := contDiff_const.add (contDiff_id.smul contDiff_const)

def northTurnVariation (d : NorthLengthVariation) (k : Fin 3) (du dv dg : ℝ) : ℝ :=
  let u := northU d k
  let v := northV d k
  let g := northCross d k
  let s := normalGramSign g
  (√(1+(gramTurnRatio s u v g)^2))⁻¹ * gramTurnRatioVariation s u v g du dv dg

theorem measured_turn_along_registered_path (f : ℝ→NorthLengthVariation) (t : ℝ) (k : Fin 3)
    (ev : ∀ᶠ s in 𝓝 t, NativeBranchAt (f s)) {du dv dg : ℝ}
    (DU : HasDerivAt (fun s => northU (f s) k) du t)
    (DV : HasDerivAt (fun s => northV (f s) k) dv t)
    (DG : HasDerivAt (fun s => northCross (f s) k) dg t) :
    HasDerivAt (fun s => -inBeta (f s) k) (northTurnVariation (f t) k du dv dg) t := by
  have h := ev.self_of_nhds
  obtain ⟨hu,hv,hg⟩ := north_gram_strict (f t) h k
  have gap : 0<northCross (f t) k^2-northU (f t) k*northV (f t) k := by
    rw [hg]
    exact pow_pos (native_order_is_positive (f t) h k) _
  have D : HasDerivAt (fun s => northLengthTurn (f s) k)
      (northTurnVariation (f t) k du dv dg) t :=
    canonical_gram_turn_derivative hu hv gap DU DV DG
  refine D.congr_of_eventuallyEq ?_
  filter_upwards [ev] with s hs
  exact (north_length_turn_is_native (f s) hs k).symm

theorem north_line_zero (d v : NorthLengthVariation) : northLine d v 0=d := by simp [northLine]

theorem north_projection_line_derivative (d v : NorthLengthVariation) (h : NativeBranchAt d)
    (r s : TentVertex) :
    HasDerivAt (fun t => northProjection (northLine d v t) r s)
        (deriv (fun t => northProjection (northLine d v t) r s) 0) 0 := by
  have hj : ContDiffAt ℝ 1 (fun p => northProjection p r s) (northLine d v 0) := by
    rw [north_line_zero]
    exact north_projection_smooth 1 d h r s
  exact ((hj.comp 0 (north_line_smooth 1 d v).contDiffAt).differentiableAt
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).hasDerivAt

theorem north_line_eventually_native (S : Set NorthLengthVariation) (openS : IsOpen S)
    (onS : ∀ d∈S, NativeBranchAt d) (d v : NorthLengthVariation) (hd : d∈S) :
    ∀ᶠ t in 𝓝 (0:ℝ), NativeBranchAt (northLine d v t) := by
  have h : northLine d v 0∈S := by simpa only [north_line_zero] using hd
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), northLine d v t∈S :=
    (north_line_smooth 1 d v).continuous.continuousAt.eventually (openS.mem_nhds h)
  exact ev.mono fun t ht => onS _ ht

/-- Directional reading of the native turn using the velocities of the
actual projected Gram entries along an independent-length line. -/
theorem measured_north_turn_direction (S : Set NorthLengthVariation) (openS : IsOpen S)
    (onS : ∀ d∈S, NativeBranchAt d) (d v : NorthLengthVariation) (hd : d∈S) (k : Fin 3) :
    HasDerivAt (fun t => -inBeta (northLine d v t) k)
      (northTurnVariation d k
        (deriv (fun t => northU (northLine d v t) k) 0)
        (deriv (fun t => northV (northLine d v t) k) 0)
        (deriv (fun t => northCross (northLine d v t) k) 0)) 0 := by
  have H := north_projection_line_derivative d v (onS d hd)
  have U := H (northInLabel k) (northInLabel k)
  have V := H (northOutLabel k) (northOutLabel k)
  have C := H (northInLabel k) (northOutLabel k)
  have ev := north_line_eventually_native S openS onS d v hd
  have h := measured_turn_along_registered_path (northLine d v) 0 k ev U V C
  simpa only [north_line_zero,northU,northV,northCross] using h

#print axioms north_action_actual_open_C2
#print axioms measured_north_turn_direction

end
end SAQG.Causal.FacetTransport
