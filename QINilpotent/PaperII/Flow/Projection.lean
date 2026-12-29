module

public import QINilpotent.PaperII.Integration.Product
public import QINilpotent.PaperII.Lifted.Open

/-! A graded homomorphism specified on the first stratum, and a
polynomial right inverse on horizontal coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII.Flow
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {π : N →* G} {A : E →ₗ[ℝ] V} {P : G → E} {v : V} {n : N}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {H : Stratified e D i c} {K : Stratified d D' j c'}

structure Graded (e : ExpChart G L) (i : V →ₗ[ℝ] L) (d : ExpChart N M) (j : E →ₗ[ℝ] M)
    (π : N →* G) (A : E →ₗ[ℝ] V) : Prop where
  cont : Continuous π
  lift : ∀ w, π (d.exp (j w)) = e.exp (i (A w))

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ E] [IsTopologicalGroup N] [IsTopologicalGroup G] in
theorem Graded.log (u : Graded e i d j π A) (w : E) :
    d.logHom e π u.cont (j w) = i (A w) := by
  apply e.exp.injective
  rw [d.exp_logHom,u.lift]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Graded.horizontal (u : Graded e i d j π A) (H : Stratified e D i c)
    (K : Stratified d D' j c') (n : N) : H.horizontal.p (π n) = A (K.horizontal.p n) := by
  let f (z : N) := H.horizontal.p (π z) - A (K.horizontal.p z)
  have inv (w : E) (z : N) : f (z * K.horizontal.lift w) = f z := by
    change f (z * d.exp (j w)) = _
    simp only [f,map_mul,u.lift,H.horizontal.add,K.horizontal.add,H.horizontal_exp,
      K.horizontal_exp,H.first_incl,K.first_incl,map_add,add_sub_add_right_eq_sub]
  have h := K.generates.constant inv n
  exact sub_eq_zero.mp (h.trans (by simp [f,H.horizontal.one,K.horizontal.one]))

structure Graph (H : Stratified e D i c) (d : ExpChart N M) (j : E →ₗ[ℝ] M)
    (π : N →* G) (A : E →ₗ[ℝ] V) (P : G → E) : Prop where
  graded : Graded e i d j π A
  poly : IsPoly e P
  right : ∀ x, A (P x) = H.horizontal.p x

omit [FiniteDimensional ℝ M] [IsTopologicalGroup N] in
theorem Graph.section_diff (b : Graph H d j π A P) (x : G) (v : V) :
    A (diff e i P x v) = v := by
  have t := A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (field_line H.smooth b.poly.smooth x (i v) 0)
  change HasDerivAt (fun s : ℝ => A (P (x * e.exp (s • i v)))) _ 0 at t
  simp only [b.right,H.horizontal.add,
    H.horizontal_exp,map_smul,H.first_incl,zero_smul,e.zero,mul_one] at t
  rw [diff_smooth H.smooth _ b.poly.smooth]
  exact t.unique (by simpa only [one_smul] using
    ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (H.horizontal.p x))

end QINilpotent.PaperII.Flow
