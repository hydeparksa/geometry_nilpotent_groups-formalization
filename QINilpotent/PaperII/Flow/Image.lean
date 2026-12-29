module

public import QINilpotent.PaperII.Flow.Transport
public import QINilpotent.PaperII.Flow.Support

/-! Propagate the support of a stationary density using the lifted
word chart, the inverse function theorem and local degree. -/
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
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {f : G → N} {ρ : G → ℝ} {φ : N → ℝ} {s : Set G}
    [SecondCountableTopology G] [InnerRegular μ]

theorem stay (h : Moves e i d j π P v Φ) (K : Stratified d D' j c')
    (b : Graph H d j π A P) (a : IsClosedEmbedding f) (l : LocallyIntegrable ρ μ)
    (k : ∀ᵐ x ∂μ, ρ x ≠ 0) (w : Stationary e i d j π P μ f ρ)
    (t : ℝ) (n : N) (m : n ∈ f '' μ.support) : Φ (t,n) ∈ f '' μ.support := by
  obtain ⟨x,hx,rfl⟩ := m
  exact transfer d a ((h.closed K t).comp a) l k
    (fun _ p c => invariant h K b a l w p c t) hx

theorem full (K : Stratified d D' j c') (b : Graph H d j π A P)
    (a : IsClosedEmbedding f) (l : LocallyIntegrable ρ μ)
    (k : ∀ᵐ x ∂μ, ρ x ≠ 0) (w : Stationary e i d j π P μ f ρ) (o : μ ≠ 0) :
    f '' μ.support = range f ∧ Function.Surjective (π ∘ f) := by
  choose go h using b.complete K
  let S : Lifted.Steps e i π (f '' μ.support) :=
    ⟨go,fun v => (h v).cont,fun v => (h v).zero,fun v => (h v).back K,
      fun v => stay (h v) K b a l k w,fun v => (h v).proj⟩
  have n := (Measure.nonempty_support o).image f
  refine ⟨Lifted.whole H S a.isEmbedding (image_subset_range _ _)
    (a.isClosedMap _ Measure.isClosed_support) n,fun y => ?_⟩
  have m : y ∈ π '' (f '' μ.support) := by rw [Lifted.onto H S n]; exact mem_univ _
  obtain ⟨_,⟨x,_,rfl⟩,rfl⟩ := m
  exact ⟨x,rfl⟩

end QINilpotent.PaperII.Flow
