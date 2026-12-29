module

public import QINilpotent.PaperII.Planes.Fixed
public import QINilpotent.PaperII.Assignment.Propagation

/-! Constant frames lift lines by right multiplication. The resulting
coset is contained in the image. Apply relative openness to this
coset to obtain the opposite inclusion at the same time. -/
@[expose] public section
namespace QINilpotent.PaperII.Planes
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {π σ : N →* G} {A B : E →ₗ[ℝ] V} {P Q : G → E} {f : G → N} {v : V} {n : N}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {H : Stratified e D i c} {K : Stratified d D' j c'}

variable (p : Good H K f A)

omit [FiniteDimensional ℝ E] in
theorem Good.straight (h : ∀ y, p.frame y = p.frame 1)
    (v : V) (t : ℝ) (n : N) (m : n ∈ range f) :
    n * d.exp (t • j (p.frame 1 v)) ∈ range f := by
  obtain ⟨Φ,r,u⟩ := p.global.flows v
  have b (s : ℝ) : d.leftVelocity (fun z => Φ (z,n)) (j (p.frame 1 v)) s := by
    rw [← h (p.proj (Φ (s,n)))]
    exact r.vel s n
  have eq := Integration.unique K.central (g := fun z => n * d.exp (z • j (p.frame 1 v)))
    (by simp [r.zero,d.zero]) b (line_velocity d _ _) t
  exact eq ▸ u t n m

theorem Good.coset (a : IsClosedEmbedding f) (h : ∀ y, p.frame y = p.frame 1) :
    range f = {n | (f 1)⁻¹ * n ∈ K.horizontal.H (LinearMap.range (p.frame 1))} := by
  let T := LinearMap.range (p.frame 1)
  let R := K.horizontal.H T
  let U := {n | (f 1)⁻¹ * n ∈ R}
  have o : f 1 ∈ U := by simp [U]
  have sub : U ⊆ range f := by
    intro n hn
    have m := Assignment.propagate (K.horizontal.lines T) a.isClosed_range
      (continuous_const (y := (1 : N))) (by
        intro w t x hx
        refine ⟨?_,by simp⟩
        obtain ⟨v,hv⟩ := w.property
        change x * d.exp (j (t • w.val)) ∈ _
        rw [← hv,map_smul]
        exact p.straight h v t x hx)
      (f 1) (mem_range_self 1) ((f 1)⁻¹ * n) hn
    simpa using m.1
  have c : IsClosed (R : Set N) :=
    (Subgroup.closure _).isClosed_topologicalClosure
  let S : Lifted.Steps e i p.proj U :=
    { go := fun v z => z.2 * d.exp (z.1 • j (p.frame 1 v))
      cont := fun _ => continuous_snd.mul (d.exp.continuous.comp (continuous_fst.smul continuous_const))
      zero := fun _ _ => by simp [d.zero]
      back := fun _ _ _ => by simp [mul_assoc,neg_smul,d.neg]
      stay := by
        intro v t n hn
        have g := K.horizontal.mem_H T (T.smul_mem t (LinearMap.mem_range_self (p.frame 1) v))
        change (f 1)⁻¹ * (n * d.exp (t • j (p.frame 1 v))) ∈ R
        rw [← mul_assoc,← map_smul]
        exact R.mul_mem hn g
      proj := fun v t n => by rw [map_mul,← map_smul,p.graph.graded.lift,map_smul,p.left,map_smul] }
  exact (Lifted.whole H S a.isEmbedding sub (c.preimage (continuous_const.mul continuous_id))
    ⟨f 1,o⟩).symm

end QINilpotent.PaperII.Planes
