import Gravity.CollisionAction

/-! Original 7600–7650: curvature variation BEFORE null gauge. This evaluates
the true two-dimensional coordinate formula for √(-h)R along an independent
symmetric metric jet, then translates the variations to the physical inverse
metric directions. No conformal-only variation is used. -/
namespace SAQG.Sections.Gravity.Collision
noncomputable section

structure MetricVariationJet where
  m : ℝ
  mu : ℝ
  mv : ℝ
  muv : ℝ
  a : ℝ
  au : ℝ
  av : ℝ
  avv : ℝ
  b : ℝ
  bu : ℝ
  bv : ℝ
  buv : ℝ
  c : ℝ
  cu : ℝ
  cv : ℝ
  cuu : ℝ
  m_pos : 0<m

/-- Covariant components along the actual varied metric:
h_uu=t a, h_uv=-m+t b, h_vv=t c.
The jets indexed u,v are derivatives of these same entries. -/
def MetricVariationJet.det (P : MetricVariationJet) (t : ℝ) : ℝ :=
  (t*P.a)*(t*P.c)-(-P.m+t*P.b)^2

def MetricVariationJet.secondPart (P : MetricVariationJet) (t : ℝ) : ℝ :=
  -P.muv+t*P.buv-(t*P.avv+t*P.cuu)/2

/-- R_uvuv uses the two first-kind Christoffel vectors for each pair:
Γ_uv=(a_v,c_u)/2, Γ_uu=(a_u/2,b_u-a_v/2), Γ_vv=(b_v-c_u/2,c_v/2).
The three coefficients below are the entries of the adjugate metric. -/
def MetricVariationJet.curvNumerator (P : MetricVariationJet) (t : ℝ) : ℝ :=
  let E := t*P.av/2
  let H := t*P.cu/2
  let A := t*P.au/2
  let B := -P.mu+t*(P.bu-P.av/2)
  let C := -P.mv+t*(P.bv-P.cu/2)
  let D := t*P.cv/2
  (t*P.c)*(E*E-A*C)-(-P.m+t*P.b)*(2*E*H-A*D-B*C)+(t*P.a)*(H*H-B*D)

def MetricVariationJet.curvDensity (P : MetricVariationJet) (t : ℝ) : ℝ :=
  -2*(P.secondPart t+P.curvNumerator t/P.det t)/(Real.sqrt (-(P.det t)))

def MetricVariationJet.dnum (P : MetricVariationJet) : ℝ :=
  P.b*P.mu*P.mv+P.m*(P.bu-P.av/2)*P.mv+P.m*P.mu*(P.bv-P.cu/2)

private theorem affine_real_jet (a b : ℝ) :
    HasDerivAt (fun t:ℝ=>a+t*b) b 0 := by
  simpa using (((hasDerivAt_id (0:ℝ)).mul_const b).const_add a)

theorem actual_ungauged_metric_determinant (P : MetricVariationJet) :
    HasDerivAt P.det (2*P.m*P.b) 0 := by
  have A := affine_real_jet 0 P.a
  have B := affine_real_jet (-P.m) P.b
  have C := affine_real_jet 0 P.c
  have H := (A.mul C).sub (B.pow 2)
  simp only [zero_add] at H
  change HasDerivAt P.det _ 0 at H
  convert H using 1
  simp

theorem actual_ungauged_curvature_numerator (P : MetricVariationJet) :
    HasDerivAt P.curvNumerator P.dnum 0 := by
  have L (k : ℝ) : HasDerivAt (fun t : ℝ=>t*k/2) (k/2) 0 := by
    simpa using ((affine_real_jet 0 k).div_const 2)
  have A := L P.au
  have B := affine_real_jet (-P.mu) (P.bu-P.av/2)
  have C := affine_real_jet (-P.mv) (P.bv-P.cu/2)
  have D := L P.cv
  have E := L P.av
  have F := L P.cu
  have G1 := (affine_real_jet 0 P.c).mul ((E.mul E).sub (A.mul C))
  have G2 := (affine_real_jet (-P.m) P.b).mul ((((E.mul F).const_mul 2).sub (A.mul D)).sub (B.mul C))
  have G3 := (affine_real_jet 0 P.a).mul ((F.mul F).sub (B.mul D))
  have H := (G1.sub G2).add G3
  simp only [zero_add] at H
  convert H using 1
  · funext t
    simp only [MetricVariationJet.curvNumerator,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
    ring
  · simp only [Pi.mul_apply,Pi.sub_apply,zero_mul,zero_div,zero_add,add_zero,
      mul_zero,sub_zero,zero_sub,MetricVariationJet.dnum]
    ring

/-- Actual derivative of √(-h)R. The equation after variation contracts
against X(r), not a constant unless r is held pointwise fixed. -/
theorem actual_ungauged_curvature_density (P : MetricVariationJet) :
    HasDerivAt P.curvDensity
      (-2*((P.buv-(P.avv+P.cuu)/2)/P.m-
        P.dnum/P.m^3+3*P.b*P.mu*P.mv/P.m^3-P.b*P.muv/P.m^2)) 0 := by
  have M := P.m_pos
  have D0 : P.det 0= -P.m^2 := by simp [MetricVariationJet.det]
  have N0 : P.curvNumerator 0= -P.m*P.mu*P.mv := by
    unfold MetricVariationJet.curvNumerator
    simp only [zero_mul,zero_div,add_zero,mul_zero,sub_zero,zero_sub]
    ring
  have L0 : P.secondPart 0= -P.muv := by simp [MetricVariationJet.secondPart]
  have K : P.det 0≠0 := by rw [D0,neg_ne_zero]; exact pow_ne_zero _ M.ne'
  have V : HasDerivAt P.secondPart (P.buv-(P.avv+P.cuu)/2) 0 := by
    have T := (affine_real_jet (-P.muv) P.buv).sub
      (((affine_real_jet 0 P.avv).add (affine_real_jet 0 P.cuu)).div_const 2)
    simpa only [zero_add] using! T
  have S0 : Real.sqrt (-(P.det 0))=P.m := by rw [D0,neg_neg,Real.sqrt_sq M.le]
  have Spos : 0< -(P.det 0) := by rw [D0,neg_neg]; positivity
  have S := ((actual_ungauged_metric_determinant P).neg.sqrt Spos.ne')
  have H := ((V.add ((actual_ungauged_curvature_numerator P).div
     (actual_ungauged_metric_determinant P) K)).const_mul (-2)).div S (S0.trans_ne M.ne')
  change HasDerivAt P.curvDensity _ 0 at H
  convert H using 1
  simp only [Pi.neg_apply,Pi.div_apply,Pi.add_apply,D0,N0,L0,neg_neg,Real.sqrt_sq M.le]
  field_simp [M.ne']
  ring

/-- Conversion from the independent inverse variation to covariant
component jets: δh_uu=-m² δh^vv, δh_uv=-m² δh^uv, δh_vv=-m² δh^uu.
The associated precise divergence form is computed from the derivative
of the ungauged density, not chosen after the conformal specialization. -/
def inverseDirectionMetricVariation
    (m mu mv muu mvv muv A Au Auu B Bv Bvv C Cu Cv Cuv : ℝ) (M : 0<m) :
    MetricVariationJet where
  m := m
  mu := mu
  mv := mv
  muv := muv
  a := -m^2*B
  au := 0
  av := -(2*m*mv*B+m^2*Bv)
  avv := -(2*(mv^2+m*mvv)*B+4*m*mv*Bv+m^2*Bvv)
  b := -m^2*C
  bu := -(2*m*mu*C+m^2*Cu)
  bv := -(2*m*mv*C+m^2*Cv)
  buv := -(2*(mu*mv+m*muv)*C+2*m*mu*Cv+2*m*mv*Cu+m^2*Cuv)
  c := -m^2*A
  cu := -(2*m*mu*A+m^2*Au)
  cv := 0
  cuu := -(2*(mu^2+m*muu)*A+4*m*mu*Au+m^2*Auu)
  m_pos := M

/-- Inverse perturbation curvature density derivative. The two entries
not appearing (a_u and c_v in the covariant description) need not be
assumed zero for the general differential theorem: their coefficients
vanish, as the preceding general jet shows. -/
theorem actual_curvature_inverse_metric_direction
    (m mu mv muu mvv muv A Au Auu B Bv Bvv C Cu Cv Cuv : ℝ) (M : 0<m) :
    let P := inverseDirectionMetricVariation m mu mv muu mvv muv A Au Auu B Bv Bvv C Cu Cv Cuv M
    HasDerivAt P.curvDensity
      (2*(muv*C+mu*Cv+mv*Cu+m*Cuv)-
        (muu*A+2*mu*Au+m*Auu)-(muu*A+mu*Au)-
        (mvv*B+2*mv*Bv+m*Bvv)-(mvv*B+mv*Bv)) 0 := by
  intro P
  have H := actual_ungauged_curvature_density P
  convert H using 1
  unfold P inverseDirectionMetricVariation MetricVariationJet.dnum
  dsimp only
  field_simp [M.ne']
  ring

/-- Actual arbitrary contravariant variation is attained by the stated
covariant paths: differentiate all entries of the true matrix inverse. -/
theorem actual_independent_inverse_metric_paths (m A B C : ℝ) (M : 0<m) :
    let h00 := fun t : ℝ=> -m^2*B*t
    let h01 := fun t : ℝ=> -m-m^2*C*t
    let h11 := fun t : ℝ=> -m^2*A*t
    let d := fun t=>h00 t*h11 t-(h01 t)^2
    HasDerivAt (fun t=>h11 t/d t) A 0 ∧
    HasDerivAt (fun t=>h00 t/d t) B 0 ∧
    HasDerivAt (fun t=> -h01 t/d t) C 0 := by
  intro h00 h01 h11 d
  let Derv := 2*m*(-m^2*C)
  have D0 : d 0= -m^2 := by simp [d,h00,h01,h11]
  have DN : d 0≠0 := by rw [D0,neg_ne_zero]; exact pow_ne_zero _ M.ne'
  have F : HasDerivAt h00 (-m^2*B) 0 := by
    have H := affine_real_jet 0 (-m^2*B)
    simpa only [h00,mul_comm,zero_add] using H
  have G : HasDerivAt h01 (-m^2*C) 0 := by
    have H := affine_real_jet (-m) (-m^2*C)
    convert H using 1
    funext t
    unfold h01
    ring
  have H : HasDerivAt h11 (-m^2*A) 0 := by
    have E := affine_real_jet 0 (-m^2*A)
    simpa only [h11,mul_comm,zero_add] using E
  have J : HasDerivAt d Derv 0 := by
    have E := (F.mul H).sub (G.pow 2)
    change HasDerivAt d _ 0 at E
    simpa [Derv,h00,h01,h11] using E
  have P := H.div J DN
  have Q := F.div J DN
  have W := G.neg.div J DN
  refine ⟨?_,?_,?_⟩
  · convert P using 1
    simp only [D0,h11,Derv,mul_zero,zero_mul,sub_zero]
    field_simp [M.ne']
  · convert Q using 1
    simp only [D0,h00,Derv,mul_zero,zero_mul,sub_zero]
    field_simp [M.ne']
  · convert W using 1
    simp only [D0,Pi.neg_apply,h01,Derv,mul_zero,sub_zero,neg_neg]
    field_simp [M.ne']
    ring

/-- No null or conformal component can be removed from stationarity: for
truly independent inverse directions the three normalized Euler residuals
are required to vanish, as is the separate area residual. -/
theorem independent_normal_variation_detects_all_components
    (m Huu Hvv Huv Juu Jvv Juv E : ℝ) (M : 0<m)
    (stationary : ∀ a b c s : ℝ,
      m*((Huu-Juu/2)*a+(Hvv-Jvv/2)*b+2*(Huv-Juv/2)*c+E*s)=0) :
    Huu=Juu/2 ∧ Hvv=Jvv/2 ∧ Huv=Juv/2 ∧ E=0 := by
  have N (a b c s : ℝ) := (mul_eq_zero.mp (stationary a b c s)).resolve_left M.ne'
  have A := N 1 0 0 0
  have B := N 0 1 0 0
  have C := N 0 0 1 0
  have D := N 0 0 0 1
  exact ⟨by simpa using sub_eq_zero.mp (by simpa using A : Huu-Juu/2=0),
    by simpa using sub_eq_zero.mp (by simpa using B : Hvv-Jvv/2=0),by linarith,by simpa using D⟩

#print axioms actual_ungauged_metric_determinant
#print axioms actual_ungauged_curvature_numerator
#print axioms actual_ungauged_curvature_density
#print axioms actual_curvature_inverse_metric_direction
#print axioms actual_independent_inverse_metric_paths
#print axioms independent_normal_variation_detects_all_components
end
end SAQG.Sections.Gravity.Collision
