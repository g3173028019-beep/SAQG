import Causal.EquatorialVariation

/-! Algebraic identity between the two successive source Gram projections
and the single actual normal-plane projection already used in the native
north witness. It uses the same independently varied length table. -/
namespace SAQG.Causal.FacetTransport
noncomputable section

private theorem double_scalar_schur (p a z x y w v g : ℝ)
    (hp : p≠0) (hz : z-a*a/p≠0) :
    g - x*y/p - (w-x*a/p)*(v-a*y/p)/(z-a*a/p) =
      g-(z*x*y-a*(x*v+w*y)+p*w*v)/(p*z-a^2) := by
  have h : p*z-a^2=p*(z-a*a/p) := by field_simp [hp]
  have hz2 : p*z-a^2≠0 := by rw [h]; exact mul_ne_zero hp hz
  field_simp [hp,hz,hz2]
  ring

theorem pole_apex_registered_symmetric (d : NorthLengthVariation) (i j : TentVertex) :
    poleApexOf (referenceVaried d) i j=poleApexOf (referenceVaried d) j i := by
  unfold poleApexOf
  rw [referenceLength_symm d i j]
  ring

theorem pole_apex_registers_pole_square (d : NorthLengthVariation) :
    poleApexOf (referenceVaried d) .new .new=referenceVaried d .old .new := by
  unfold poleApexOf
  rw [referenceLength_diag]
  ring

theorem two_hinge_projections_agree (d : NorthLengthVariation) (h i j : Link)
    (p : referenceVaried d .old .new≠0) (r : registeredPoleGram d h h≠0) :
    registeredStarGram d h i j =
      coneProjection (northHingeGram d) .new (.shell h) (.shell i) (.shell j) := by
  let A := poleApexOf (referenceVaried d)
  let q := referenceVaried d .old .new
  have sd : A .new .new=q := pole_apex_registers_pole_square d
  have sy : A (.shell h) .new=A .new (.shell h) := pole_apex_registered_symmetric d _ _
  have hr : A (.shell h) (.shell h)-A .new (.shell h)*A .new (.shell h)/q≠0 := by
    change A (.shell h) (.shell h)-A (.shell h) .new*A .new (.shell h)/q ≠ 0 at r
    rw [sy] at r
    exact r
  have G := double_scalar_schur q (A .new (.shell h)) (A (.shell h) (.shell h))
    (A (.shell i) .new) (A .new (.shell j)) (A (.shell i) (.shell h)) (A (.shell h) (.shell j))
    (A (.shell i) (.shell j)) p hr
  change
    A (.shell i) (.shell j) - A (.shell i) .new*A .new (.shell j)/q-
      (A (.shell i) (.shell h)-A (.shell i) .new*A .new (.shell h)/q)*
      (A (.shell h) (.shell j)-A (.shell h) .new*A .new (.shell j)/q)/
      (A (.shell h) (.shell h)-A (.shell h) .new*A .new (.shell h)/q) =
    A (.shell i) (.shell j) -
      (A (.shell h) (.shell h)*A (.shell i) .new*A .new (.shell j)-
      A .new (.shell h)*(A (.shell i) .new*A (.shell h) (.shell j)+
        A (.shell i) (.shell h)*A .new (.shell j))+
      A .new .new*A (.shell i) (.shell h)*A (.shell h) (.shell j))/
        (A .new .new*A (.shell h) (.shell h)-(A .new (.shell h))^2)
  rw [sd,sy]
  exact G

#print axioms two_hinge_projections_agree
end
end SAQG.Causal.FacetTransport
