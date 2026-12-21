import Causal.Section12ProjectedCells
import Causal.Section12LateralRate
import Causal.ActualLateralCellVolume
/-! Direct link to all eleven actual squared lengths of the oblique reference
bipyramid. Projection and finite-height volume use the same off-axis line;
the interval can shrink without affecting the projected angular Gram. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
open SAQG.Causal.Section12
noncomputable section
set_option maxHeartbeats 680000
local notation "Bᵣ" => middleMetricLinear
def lineVel (b : ℝ) : FlatWardVector := (1,0,0,b)
def northAxis : FlatWardVector := (0,0,0,1)
def lineA (b : ℝ) := Bᵣ (lineVel b) (lineVel b)
def lineShifted (h : ℝ) (i : Link) := actualShellVector i-h•northAxis
def lineFirstDrop (b : ℝ) := rayDrop (Bᵣ (lineVel b)) (lineVel b)
def lineFirstRay (h b : ℝ) (i : Link) := lineFirstDrop b (lineShifted h i)

private theorem chord_polarization (q i j : FlatWardVector) :
    (Bᵣ (q-i) (q-i)+Bᵣ (q-j) (q-j)-Bᵣ (i-j) (i-j))/2=Bᵣ (i-q) (j-q) := by
  simp only [map_sub,LinearMap.sub_apply]
  rw [middle_metric_symm q i,middle_metric_symm q j,middle_metric_symm j i];ring

private theorem chord_lateral_apex (x y h b : ℝ) (i j : TentVertex) :
    let p := lateralPoint x y (h+b*x) (h+b*y)
    poleApexOf (referenceVaried (lateralLineRegistration x y h b)) i j =
      Bᵣ (p i-p .old) (p j-p .old) := by
  dsimp only
  unfold poleApexOf lateralLineRegistration
  simp only [actual_lateral_length_read]
  exact chord_polarization _ _ _

private theorem shell_from_old (x y h b : ℝ) (i : Link) :
    let p := lateralPoint x y (h+b*x) (h+b*y)
    p (.shell i)-p .old = lineShifted h i-x•lineVel b := by
  dsimp only [lateralPoint,lineShifted,northAxis,lineVel]
  ext <;> simp <;> ring

private theorem pole_from_old (x y h b : ℝ) :
    let p := lateralPoint x y (h+b*x) (h+b*y)
    p .new-p .old=(y-x)•lineVel b := by
  dsimp only [lateralPoint,lineVel]
  ext <;> simp <;> ring

theorem native_tilted_pole_square (x y h b : ℝ) :
    referenceVaried (lateralLineRegistration x y h b) .old .new=(y-x)^2*lineA b := by
  unfold lateralLineRegistration
  rw [actual_lateral_length_read]
  change Bᵣ (lateralPoint x y (h+b*x) (h+b*y) .old-lateralPoint x y (h+b*x) (h+b*y) .new)
    (lateralPoint x y (h+b*x) (h+b*y) .old-lateralPoint x y (h+b*x) (h+b*y) .new)=_
  rw [←neg_sub (lateralPoint x y (h+b*x) (h+b*y) .new) (lateralPoint x y (h+b*x) (h+b*y) .old)]
  simp only [map_neg,LinearMap.neg_apply,neg_neg,pole_from_old,map_smul,LinearMap.smul_apply,smul_eq_mul]
  unfold lineA;ring

theorem native_tilted_first_gram {x y h b : ℝ} (W : x<y) (a : lineA b≠0) (i j : Link) :
    registeredPoleGram (lateralLineRegistration x y h b) i j =
      Bᵣ (lineFirstRay h b i) (lineFirstRay h b j) := by
  unfold registeredPoleGram poleGramOf
  rw [chord_lateral_apex,chord_lateral_apex,chord_lateral_apex,native_tilted_pole_square]
  simp only [shell_from_old,pole_from_old]
  have H : (y-x)^2*lineA b=Bᵣ ((y-x)•lineVel b) ((y-x)•lineVel b) := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,lineA];ring
  rw [H]
  exact finite_pole_gram _ _ _ _ _ _ (sub_pos.mpr W).ne' a (middle_metric_symm _ _)

def secondDrop (h b : ℝ) (i : Link) := rayDrop (Bᵣ (lineFirstRay h b i)) (lineFirstRay h b i)
def bothDrop (h b : ℝ) (i : Link) := (secondDrop h b i).comp (lineFirstDrop b)
theorem native_tilted_second_gram {x y h b : ℝ} (W : x<y) (a : lineA b≠0)
    (i j k : Link) (r : registeredPoleGram (lateralLineRegistration x y h b) i i≠0) :
    registeredStarGram (lateralLineRegistration x y h b) i j k =
      Bᵣ (bothDrop h b i (lineShifted h j)) (bothDrop h b i (lineShifted h k)) := by
  unfold registeredStarGram starGramOf
  simp only [native_tilted_first_gram W a] at r ⊢
  exact (gram_drop _ _ _ _ r (middle_metric_symm _ _)).symm

theorem native_shifted_ray_sums (h b : ℝ) (i : Link) :
    let F := bothDrop h b i
    F (lineShifted h .E₁)+F (lineShifted h .E₂)+F (lineShifted h .E₃)=(-3*h)•F northAxis ∧
    F (lineShifted h .U)=(1-h)•F northAxis ∧ F (lineShifted h .V)=-(1+h)•F northAxis := by
  have A : actualShellVector .E₁+actualShellVector .E₂+actualShellVector .E₃=0 := by
    ext <;> norm_num [actualShellVector,obliqueReferencePoint]
  exact twice_projected_relations _ _ _ _ northAxis A h

theorem native_tilted_projected_volume {x y h b : ℝ} (W : x<y) (a : 0<lineA b) (H : |h|<1)
    (s : Bool×Fin 3) :
    Real.sqrt (-(registeredCellEdgeGram (lateralLineRegistration x y h b) s).det)/
        Real.sqrt (referenceVaried (lateralLineRegistration x y h b) .old .new) =
    (1-lateralCellSign s*h)*Real.sqrt (-(registeredCellEdgeGram 0 s).det)/Real.sqrt (lineA b) := by
  rw [actual_lateral_cell_volume_scales b W H s,native_tilted_pole_square,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sub_nonneg.mpr W.le)]
  field_simp [(sub_pos.mpr W).ne',(Real.sqrt_pos.mpr a).ne']

/-- At every uncollapsed actual segment the whole native interior and
exterior branch survives on an open set of genuinely tilted lines. -/
theorem native_tilted_branches_open {x y : ℝ} (X : 1≤x) (W : x<y) (Y : y≤3) :
    ∀ᶠ hb : ℝ×ℝ in 𝓝 (0,0),
      ClosedBranchAt (lateralLineRegistration x y hb.1 hb.2) ∧
      ExteriorBranchAt (lateralLineRegistration x y hb.1 hb.2) := by
  let F : ℝ×ℝ→ℝ×ℝ := fun hb => (hb.1+hb.2*x,hb.1+hb.2*y)
  have cF : Continuous F := by unfold F;fun_prop
  have c := (actual_lateral_registration_continuous x y).comp cF
  have z : F (0,0)=(0,0) := by simp [F]
  have t : Tendsto (fun hb : ℝ×ℝ => lateralLineRegistration x y hb.1 hb.2)
      (𝓝 (0,0)) (𝓝 (heightRegistration x y)) := by
    have H := c.continuousAt (x:=(0,0))
    change Tendsto _ _ (𝓝 (lateralRegistration x y (F (0,0)).1 (F (0,0)).2)) at H
    rw [z] at H
    exact H
  exact t.eventually ((actual_closed_strict_branch_eventually _ (actual_all_height_closed_branch W)).and
    (actual_exterior_strict_branch_eventually _ (actual_all_height_exterior_branch X W Y)))

#print axioms native_tilted_pole_square
#print axioms native_tilted_first_gram
#print axioms native_tilted_second_gram
#print axioms native_shifted_ray_sums
#print axioms native_tilted_projected_volume
#print axioms native_tilted_branches_open
end
end SAQG.Causal.FacetTransport
