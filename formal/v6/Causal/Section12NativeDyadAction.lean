import Causal.Section12NativePolarSum
/-! Actual angular derivatives at a registered tilted table for a genuine
factored pole-Gram jet. The independent length impulses are identified below. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12
noncomputable section
set_option maxHeartbeats 720000
def PoleJet (d v : NorthLengthVariation) (l : ℝ) (r s : LinkData ℝ) :=
  ∀ j k, registeredPoleSlope d v j k=l*symdyad r s j k

theorem native_star_dyad {x y h b : ℝ} (W : x<y) (A : lineA b≠0)
    (v : NorthLengthVariation) (l : ℝ) (r s : LinkData ℝ) (J : PoleJet (lateralLineRegistration x y h b) v l r s)
    (i j k : Link) (Q : registeredPoleGram (lateralLineRegistration x y h b) i i≠0) :
    let G := registeredPoleGram (lateralLineRegistration x y h b)
    registeredStarSlope (lateralLineRegistration x y h b) v i j k=l*symdyad (hatColumn G i r) (hatColumn G i s) j k := by
  let G := registeredPoleGram (lateralLineRegistration x y h b)
  have S : G i k=G k i := by dsimp [G];rw [native_tilted_first_gram W A,native_tilted_first_gram W A,middle_metric_symm]
  dsimp only
  rw [←projected_variation_rank_one G r s i j k Q S]
  unfold registeredStarSlope wedgeProjectionVariation
  unfold PoleJet at J
  simp only [J,G]
  ring

theorem native_angular_dyad {x y h b : ℝ} (W : x<y) (A : lineA b≠0)
    (v : NorthLengthVariation) (l : ℝ) (r s : LinkData ℝ) (J : PoleJet (lateralLineRegistration x y h b) v l r s)
    (i j k : Link) (Q : registeredPoleGram (lateralLineRegistration x y h b) i i≠0) :
    let d := lateralLineRegistration x y h b
    let T := registeredStarGram d i; let S := registeredStarSlope d v i
    bracket (T j j) (T k k) (T j k) (S j j) (S k k) (S j k) = l*latDyadBracket d r s i j k := by
  dsimp only
  rw [native_star_dyad W A v l r s J i j j Q,native_star_dyad W A v l r s J i k k Q,
    native_star_dyad W A v l r s J i j k Q]
  unfold latDyadBracket symdyad wedgeBracket bracket
  ring

theorem pole_wedge_from_native_dyad {x y h b : ℝ} (W : x<y) (A : lineA b≠0) (H : |h|<1)
    (C : ClosedBranchAt (lateralLineRegistration x y h b))
    (B : ExteriorBranchAt (lateralLineRegistration x y h b))
    (v : NorthLengthVariation) (l : ℝ) (r s : LinkData ℝ) (J : PoleJet (lateralLineRegistration x y h b) v l r s)
    (p : Bool) (k : Fin 3) :
    let d := lateralLineRegistration x y h b; let n := lateralAreaNum d (.inl p)
    closedAreaPole d (.inl p)*polarAngleSlope d v p k =
      (-n/(8*(y-x)*(1-lateralCellSign (!p,k)*h)*√referenceCellVolumeSquare))*
      (l*latDyadBracket d r s (starPole p) (polarIn k) (polarOut k)) := by
  dsimp only
  unfold polarAngleSlope
  rw [←mul_assoc,actual_weighted_polar_wedge W H C B,←native_angular_dyad W A v l r s J _ _ _ (C.2 p).1.ne']
  rfl

theorem eq_wedge_from_native_dyad {x y h b : ℝ} (W : x<y) (A : lineA b≠0) (H : |h|<1)
    (C : ClosedBranchAt (lateralLineRegistration x y h b))
    (B : ExteriorBranchAt (lateralLineRegistration x y h b))
    (v : NorthLengthVariation) (l : ℝ) (r s : LinkData ℝ) (J : PoleJet (lateralLineRegistration x y h b) v l r s)
    (k : Fin 3) (a p : Bool) :
    let d := lateralLineRegistration x y h b; let n := lateralAreaNum d (.inr k)
    closedAreaPole d (.inr k)*eqAngleSlope d v k a p =
      (-n/(8*(y-x)*(1-lateralCellSign (equatorialStarCell k a p)*h)*√referenceCellVolumeSquare))*
      (l*latDyadBracket d r s (northEquator k) (otherEquator k a) (starPole p)) := by
  dsimp only
  unfold eqAngleSlope eqAngleBracket
  rw [←mul_assoc,actual_weighted_equatorial_wedge W H C B,←native_angular_dyad W A v l r s J _ _ _ (C.1.2 k).1.ne']
  rfl

#print axioms native_star_dyad
#print axioms native_angular_dyad
#print axioms pole_wedge_from_native_dyad
#print axioms eq_wedge_from_native_dyad
end
end SAQG.Causal.FacetTransport
