import Gravity.Section27Metric
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! RECOVERY DRAFT. Genuine warped Ricci tensor and its conditional
reconstructed computation. Missing original bytes were deliberately
not replaced with claims of new compiler success. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
namespace SAQG.Full.Gravity.ProductScreen

def accel (D : Fields) (p : Point) : ℝ := deriv (deriv D.A) p.u

private theorem idx2 : liftIndex (0:SIndices)=(2:Indices) := by decide
private theorem idx3 : liftIndex (1:SIndices)=(3:Indices) := by decide
private theorem finFour : ∀ i : Indices,i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
private theorem finTwo : ∀ i : SIndices,i=0 ∨ i=1 := by decide

theorem dH_r_invariant (D : Fields) (p : Point) (i : Indices) (t : ℝ) :
    dH D (shift p 1 t) i=dH D p i := by
  unfold dH coordDeriv
  congr 1
  funext s
  rcases finFour i with rfl|rfl|rfl|rfl <;>
    simp [height,shift,Point.xy,Fin.ext_iff]

theorem conn_r_invariant (D : Fields) (p : Point) (k i j : Indices) (t : ℝ) :
    conn D (shift p 1 t) k i j=conn D p k i j := by
  have hu : (shift p 1 t).u=p.u := by simp [shift,Fin.ext_iff]
  have hx : (shift p 1 t).xy=p.xy := by simp [shift,Point.xy,Fin.ext_iff]
  simp [conn,hu,hx,dA,alpha,gradH,dH_r_invariant,gammaBar,dh]

theorem conn_deriv_r (D : Fields) (p : Point) (k i j : Indices) :
    coordDeriv (fun q=>conn D q k i j) p 1=0 := by
  simp only [coordDeriv,conn_r_invariant,deriv_const]

theorem coordDeriv_alpha_u (D : Fields) (p : Point) :
    coordDeriv (alpha D) p 0=accel D p/D.A p.u-alpha D p^2 := by
  have hA := D.A_smooth.differentiable (by norm_num : (2:WithTop ℕ∞)≠0) p.u
  have hD : ContDiff ℝ 1 (deriv D.A) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) D.A from D.A_smooth)).2.2
  have hd := hD.differentiable (by norm_num : (1:WithTop ℕ∞)≠0) p.u
  have hn : D.A p.u≠0 := (D.A_pos p.u).ne'
  let slope := (deriv (deriv D.A) p.u*D.A p.u-deriv D.A p.u*deriv D.A p.u)/(D.A p.u)^2
  have hq : HasDerivAt (fun u => deriv D.A u / D.A u) slope p.u :=
    hd.hasDerivAt.div hA.hasDerivAt hn
  have hq₀ : HasDerivAt (fun u => deriv D.A u / D.A u) slope (p.u+0) := by
    simpa only [add_zero] using hq
  have hline := HasDerivAt.comp_const_add p.u 0 hq₀
  unfold coordDeriv
  change deriv (fun t => deriv D.A (p.u+t)/D.A (p.u+t)) 0=_
  rw [hline.deriv]
  unfold alpha dA accel slope
  field_simp [hn] <;> ring

theorem coordDeriv_u_only_spatial (f : ℝ→ℝ) (p : Point) (i : Indices)
    (hi : i≠0) :
    coordDeriv (fun q=>f q.u) p i=0 := by
  rcases finFour i with rfl|rfl|rfl|rfl
  · contradiction
  all_goals simp [coordDeriv,shift,Fin.ext_iff]

private theorem grad_term_spatial (D : Fields) (p : Point) (i : SIndices) :
    coordDeriv (fun q => -invSquare (D.A q.u)*gradH D q i/2) p (liftIndex i) =
      (-invSquare (D.A p.u)/2)*coordDeriv (fun q => gradH D q i) p (liftIndex i) := by
  have h0 : ∀ t, (shift p (liftIndex i) t).u=p.u := by
    intro t
    fin_cases i <;> simp [liftIndex,shift,Fin.ext_iff]
  unfold coordDeriv
  simp_rw [h0]
  have he (t : ℝ) :
     -invSquare (D.A p.u)*gradH D (shift p (liftIndex i) t) i/2 =
      (-invSquare (D.A p.u)/2)*gradH D (shift p (liftIndex i) t) i := by ring
  simp_rw [he,deriv_const_mul_field]

private theorem contracted_axial_r_derivative (D : Fields) (p : Point) (i : Indices) :
    coordDeriv (fun q => -dH D q i / 2) p 1=0 := by
  simp only [coordDeriv,dH_r_invariant,deriv_const]

private theorem contracted_screen_r_derivative (D : Fields) (p : Point) (i j : SIndices) :
    coordDeriv (fun q => D.A q.u * dA D q * D.h q.xy i j) p 1=0 := by
  simp [coordDeriv,dA,shift,Point.xy,Fin.ext_iff]

private theorem gamma_lower_symmetric (D : Fields) (p : Point) (k i j : SIndices) :
    gammaBar D p k i j=gammaBar D p k j i := by
  have hd (l : SIndices) : dh D p l i j=dh D p l j i := by
    unfold dh
    simp only [D.h_sym _ i j]
  simp only [gammaBar,s2,hd]
  ring

def screenLaplacian (D : Fields) (p : Point) : ℝ :=
  s2 (fun i => coordDeriv (fun q => gradH D q i) p (liftIndex i)) +
  s2 (fun i => s2 (fun j => gammaBar D p i i j*gradH D p j))

def ricci (D : Fields) (p : Point) (i j : Indices) : ℝ :=
  s4 (fun k => coordDeriv (fun q => christoffel D q k i j) p k -
    coordDeriv (fun q => christoffel D q k i k) p j) +
  s4 (fun k => s4 (fun l => christoffel D p k k l*christoffel D p l i j-
    christoffel D p k j l*christoffel D p l k i))

def ricciSparse (D : Fields) (p : Point) (i j : Indices) : ℝ :=
  s4 (fun k => coordDeriv (fun q => conn D q k i j) p k -
    coordDeriv (fun q => conn D q k i k) p j) +
  s4 (fun k => s4 (fun l => conn D p k k l*conn D p l i j-
    conn D p k j l*conn D p l k i))

theorem ricci_uses_sparse_connection (D : Fields) (p : Point) (i j : Indices) :
    ricci D p i j=ricciSparse D p i j := by
  simp only [ricci,ricciSparse,actual_warped_connection]

private theorem conn_lower_r_zero (D : Fields) (p : Point) (k j : Indices) :
    conn D p k 1 j=0 := by
  rcases finFour k with rfl|rfl|rfl|rfl <;> rcases finFour j with rfl|rfl|rfl|rfl <;>
    simp [conn,Fin.ext_iff]

private theorem conn_upper_r_zero (D : Fields) (p : Point) (k i : Indices) :
    conn D p k i 1=0 := by
  rcases finFour k with rfl|rfl|rfl|rfl <;> rcases finFour i with rfl|rfl|rfl|rfl <;>
    simp [conn,Fin.ext_iff]

theorem actual_ricci_lower_r (D : Fields) (p : Point) (j : Indices) :
    ricci D p 1 j = 0 := by
  rw [ricci_uses_sparse_connection]
  simp [ricciSparse,conn_lower_r_zero,conn_upper_r_zero,coordDeriv_const,s4]

theorem actual_ricci_upper_r (D : Fields) (p : Point) (i : Indices) :
    ricci D p i 1 = 0 := by
  rw [ricci_uses_sparse_connection]
  simp [ricciSparse,conn_lower_r_zero,conn_upper_r_zero,coordDeriv_const,conn_deriv_r,s4]

private theorem gamma_deriv_u_zero (D : Fields) (p : Point) (k i j : SIndices) :
    coordDeriv (fun q=>gammaBar D q k i j) p 0=0 := by
  simp [coordDeriv,gammaBar,dh,shift,Point.xy,Fin.ext_iff]

def screenRicci (D : Fields) (p : Point) (i j : SIndices) : ℝ :=
  s2 (fun k=>coordDeriv (fun q=>gammaBar D q k i j) p (liftIndex k)-
    coordDeriv (fun q=>gammaBar D q k i k) p (liftIndex j)) +
  s2 (fun k=>s2 (fun l=>gammaBar D p k k l*gammaBar D p l i j-
    gammaBar D p k j l*gammaBar D p l k i))

theorem actual_ricci_screen_block (D : Fields) (p : Point) (i j : SIndices) :
    ricci D p (liftIndex i) (liftIndex j)=screenRicci D p i j := by
  rw [ricci_uses_sparse_connection]
  rcases finTwo i with rfl|rfl <;> rcases finTwo j with rfl|rfl <;>
    simp [ricciSparse,screenRicci,s4,s2,idx2,idx3,conn_deriv_r,coordDeriv_const,
      conn,screenIndex,liftIndex,Fin.ext_iff] <;>
    simp only [contracted_screen_r_derivative] <;> ring

theorem actual_ricci_mixed (D : Fields) (p : Point) (i : SIndices) :
    ricci D p 0 (liftIndex i)=0 ∧ ricci D p (liftIndex i) 0=0 := by
  have h2 : coordDeriv (alpha D) p 2=0 :=
    coordDeriv_u_only_spatial (fun u=>deriv D.A u/D.A u) p 2 (by decide)
  have h3 : coordDeriv (alpha D) p 3=0 :=
    coordDeriv_u_only_spatial (fun u=>deriv D.A u/D.A u) p 3 (by decide)
  simp only [ricci_uses_sparse_connection]
  rcases finTwo i with rfl|rfl <;> constructor <;>
    simp [ricciSparse,s4,s2,idx2,idx3,conn_deriv_r,coordDeriv_const,
      conn,screenIndex,liftIndex,Fin.ext_iff,h2,h3,gamma_deriv_u_zero,
      contracted_axial_r_derivative,gamma_lower_symmetric D p 1 1 0,
      gamma_lower_symmetric D p 0 1 0] <;> ring

theorem actual_ricci_uu (D : Fields) (p : Point) :
    ricci D p 0 0= -2*accel D p/D.A p.u-invSquare (D.A p.u)*screenLaplacian D p/2 := by
  rw [ricci_uses_sparse_connection]
  have h2 := grad_term_spatial D p 0
  have h3 := grad_term_spatial D p 1
  simp only [idx2,idx3] at h2 h3
  have he (i : SIndices) :
      (fun q : Point => invSquare (D.A q.u) * gradH D q i * (-1 / 2)) =
        (fun q => -invSquare (D.A q.u) * gradH D q i / 2) := by
    funext q
    ring
  have h2n := h2
  have h3n := h3
  rw [← he 0] at h2n
  rw [← he 1] at h3n
  simp [ricciSparse,s4,s2,screenLaplacian,idx2,idx3,conn_deriv_r,
    coordDeriv_const,conn,screenIndex,liftIndex,Fin.ext_iff,coordDeriv_alpha_u,
    contracted_axial_r_derivative,h2,h3] <;>
    ring_nf <;> rw [h2n,h3n] <;> ring

#print axioms actual_ricci_lower_r
#print axioms actual_ricci_upper_r
#print axioms actual_ricci_screen_block
#print axioms actual_ricci_mixed
#print axioms actual_ricci_uu
end SAQG.Full.Gravity.ProductScreen
