module

public import QINilpotent.PaperII.Automorphisms.Component

/-! The hypothesis red:538 and its consequence at the identity.
Use matrix coordinates for the orthogonal distance to the chosen
subspace. The positive constant is written on the right. -/
@[expose] public section
namespace QINilpotent.PaperII.Variation
open Module NNReal MeasureTheory Filter Topology Metric Set Cartan NormedSpace
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {A : L →L[ℝ] L}
    [FiniteDimensional ℝ V]
    {M : Subgroup (V ≃ₗ[ℝ] V)} {a : V ≃ₗ[ℝ] V} {m : ℝ}
    {ι : Type*} [Fintype ι] (v : Basis ι ℝ V)
    (N : Submodule ℝ (EuclideanSpace ℝ (ι × ι)))
    {P : (L →L[ℝ] L) → ℝ}

structure CoerciveTest (M : Subgroup (V ≃ₗ[ℝ] V)) (m : ℝ) (P : (L →L[ℝ] L) → ℝ) : Prop where
  test : HomologyTest e D P
  zero : P (ContinuousLinearMap.id ℝ L) = 0
  bound : ∃ C : ℝ, 0 < C ∧ ∀ a ∈ M, InBounds m a →
    ∀ A, Realises H a A → 0 < A.det →
      ‖Energy.normalPart v N (operator a - ContinuousLinearMap.id ℝ V)‖^2 ≤ C * P A

def HasTests (M : Subgroup (V ≃ₗ[ℝ] V)) :=
  ∀ᶠ m : ℝ in atTop, ∃ P, CoerciveTest H v N M m P

theorem CoerciveTest.nonneg (hp : CoerciveTest H v N M m P) (ha : a ∈ M) (hb : InBounds m a)
    (he : Realises H a A) (hd : 0 < A.det) : 0 ≤ P A := by
  obtain ⟨C,hc,h⟩ := hp.bound
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h a ha hb A he hd)) hc

theorem CoerciveTest.stationary (hp : CoerciveTest H v N M m P) (hm : ContainsComponent H M)
    (hb : 1 < m) : Stationary e i P := by
  intro A h
  have min : IsLocalMin (P ∘ flow A) 0 := by
    filter_upwards [h.near_identity H hb] with t ht
    change P (flow A 0) ≤ P (flow A t)
    rw [flow_zero,hp.zero]
    exact hp.nonneg H v N (h.in_component H t hm) ht.1 (h.realises H t) ht.2
  have d := (hp.test.smooth.differentiable (by simp) (flow A 0)).hasFDerivAt.comp_hasDerivAt 0
    (flow_deriv_zero A)
  simpa only [flow_zero] using min.hasDerivAt_eq_zero d

end QINilpotent.PaperII.Variation
