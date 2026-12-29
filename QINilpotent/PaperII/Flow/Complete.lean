module

public import QINilpotent.PaperII.Flow.Projection

/-! Complete horizontal lifts of the lines in the base. First prescribe
the velocity along the intended projection. Uniqueness in the base
then identifies the actual projection. -/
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

structure Moves (e : ExpChart G L) (i : V →ₗ[ℝ] L) (d : ExpChart N M) (j : E →ₗ[ℝ] M)
    (π : N →* G) (P : G → E) (v : V) (Φ : ℝ × N → N) : Prop where
  poly : PolynomialMap (fun p : M × ℝ => d.exp.symm (Φ (p.2,d.exp p.1)))
  zero : ∀ n, Φ (0,n) = n
  proj : ∀ t n, π (Φ (t,n)) = π n * e.exp (t • i v)
  vel : ∀ t n, d.leftVelocity (fun s => Φ (s,n)) (j (diff e i P (π (Φ (t,n))) v)) t

theorem Graph.complete (b : Graph H d j π A P) (K : Stratified d D' j c') (v : V) :
    ∃ Φ, Moves e i d j π P v Φ := by
  let a (p : M × ℝ) := j (diff e i P (π (d.exp p.1) * e.exp (p.2 • i v)) v)
  have pa : PolynomialMap a := by
    have m := (PolynomialMap.linear (d.logHom e π b.graded.cont).toLinearMap).comp
      (PolynomialMap.linear (LinearMap.fst ℝ M ℝ))
    have l := (Integration.line H.central (i v)).comp
      (m.pair (PolynomialMap.linear (LinearMap.snd ℝ M ℝ)))
    have q := (PolynomialMap.comp (show PolynomialMap
      ((fun x => diff e i P x v) ∘ e.exp) from (b.poly.diff H).eval v) l).map j
    simpa only [a,Function.comp_def,ExpChart.product,e.exp.apply_symm_apply,
      ContinuousLinearMap.coe_coe,d.exp_logHom,LinearMap.fst_apply,LinearMap.snd_apply] using! q
  obtain ⟨f,hf,o,h⟩ := Integration.solve_exp K.central pa PolynomialMap.identity
  let Φ (p : ℝ × N) := d.exp (f (d.exp.symm p.2,p.1))
  have z (n : N) : Φ (0,n) = n := by simp [Φ,o]
  have vel (t : ℝ) (n : N) : d.leftVelocity (fun s => Φ (s,n))
      (j (diff e i P (π n * e.exp (t • i v)) v)) t := by
    simpa only [Φ,a,d.exp.apply_symm_apply] using! h (d.exp.symm n) t
  have proj (t : ℝ) (n : N) : π (Φ (t,n)) = π n * e.exp (t • i v) := by
    apply Integration.unique H.central (a := fun _ => i v)
      (f := fun s => π (Φ (s,n))) (g := fun s => π n * e.exp (s • i v))
      (by simp [z,e.zero]) _ (line_velocity e _ _) t
    intro s
    have r := Integration.map_velocity e b.graded.cont (vel s n)
    rw [b.graded.log,b.section_diff] at r
    exact r
  exact ⟨Φ,by simpa only [Φ,d.exp.symm_apply_apply,Prod.mk.eta] using! hf,z,proj,
    fun t n => by rw [proj]; exact vel t n⟩

end QINilpotent.PaperII.Flow
