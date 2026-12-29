module

public import QINilpotent.PaperII.Flow.Action

/-! The derivative of a test function along a lifted curve is the
left-invariant gradient evaluated at the prescribed velocity.
Differentiating the group law commutes this operator with the flow. -/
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
    {Φ : ℝ × N → N}

noncomputable def generator (e : ExpChart G L) (i : V →ₗ[ℝ] L) (d : ExpChart N M)
    (j : E →ₗ[ℝ] M) (π : N →* G) (P : G → E) (v : V) (φ : N → ℝ) (n : N) :=
  gradient d φ n (j (diff e i P (π n) v))

variable {φ : N → ℝ} (K : Stratified d D' j c') (h : Moves e i d j π P v Φ)

omit [FiniteDimensional ℝ M] [FiniteDimensional ℝ L] [FiniteDimensional ℝ E]
    [IsTopologicalGroup G] in
include K h in
theorem Moves.deriv (p : Weak.smooth d φ) (n : N) (t : ℝ) :
    HasDerivAt (fun s => φ (Φ (s,n))) (generator e i d j π P v φ (Φ (t,n))) t :=
  K.velocity_eval p (h.vel t n)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
include K h in
theorem Moves.commute (p : Weak.smooth d φ) (t : ℝ) (n : N) :
    generator e i d j π P v (fun z => φ (Φ (t,z))) n = generator e i d j π P v φ (Φ (t,n)) := by
  have a := h.deriv (K := K) (h.smooth t p) n 0
  have b := h.deriv (K := K) p n t
  rw [h.zero] at a
  apply a.unique
  simp only [← h.add K]
  simpa only [Function.comp_def,zero_add,one_smul] using!
    (show HasDerivAt (fun s => φ (Φ (s,n))) (generator e i d j π P v φ (Φ (t,n))) (0+t)
      by simpa using b).scomp 0 ((hasDerivAt_id' (0 : ℝ)).add_const t)

omit [FiniteDimensional ℝ M] in
include K in
theorem Graph.continuous (b : Graph H d j π A P) (v : V) (p : Weak.smooth d φ) :
    Continuous (generator e i d j π P v φ) :=
  (p.gradient K.smooth).continuous.clm_apply
    (j.toContinuousLinearMap.continuous.comp (((b.poly.diff H).eval v).smooth.continuous.comp
      b.graded.cont))

omit [FiniteDimensional ℝ M] [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
include K in
theorem support (e : ExpChart G L) (i : V →ₗ[ℝ] L) (π : N →* G)
    (P : G → E) (v : V) (p : Weak.smooth d φ) :
    tsupport (generator e i d j π P v φ) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport φ)
  intro n hn
  by_contra q
  have t := congrArg (fun A : E →ₗ[ℝ] ℝ => A (diff e i P (π n) v)) (diff_out d j q)
  rw [diff_smooth K.smooth j p] at t
  exact hn t

end QINilpotent.PaperII.Flow
