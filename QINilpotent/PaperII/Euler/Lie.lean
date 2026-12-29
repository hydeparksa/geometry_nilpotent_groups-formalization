module

public import QINilpotent.PaperII.Euler.Cancellation

/-! The Chevalley–Eilenberg differential for a group of graded
automorphisms satisfies the hypotheses of the Euler identity. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {n j : ℕ}
    {C : Type*} [Group C] [TopologicalSpace C] {A : LinearAction C L}
    [MeasurableSpace C] [BorelSpace C] [IsTopologicalGroup C] [CompactSpace C]
    (μ : Measure C) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

structure Graded (e : ExpChart G L) (D : Dilations G) (A : LinearAction C L) : Prop where
  lie : ∀ k x y, A.act k (e.ad x y) = e.ad (A.act k x) (A.act k y)
  scale : ∀ k ⦃r : ℝ⦄, 0 < r → ∀ v, D.linear e r (A.act k v) = A.act k (D.linear e r v)

namespace Graded

noncomputable def complex (h : Graded e D A) (H : Stratified e D i c) : Differential A where
  d := boundaryMap H
  first := by
    refine LinearMap.ext fun x => ContinuousLinearMap.ext fun α => ?_
    rw [boundary_apply,ce_scalar H,map_zero]
    rfl
  square n := by
    rintro _ ⟨x,rfl⟩
    exact (cycle_iff H).mp (boundary_cycle H x)
  natural n k x := by
    apply ContinuousLinearMap.ext
    intro α
    change x ((ce e α).compContinuousLinearMap (A.act k)) =
      x (ce e (α.compContinuousLinearMap (A.act k)))
    rw [ce_pull H (h.lie k)]

omit [FiniteDimensional ℝ V]

theorem euler (h : Graded e D A) (H : Stratified e D i c) :
    A.eulerIntegral μ = 1 + ∑ n ∈ Finset.range (finrank ℝ L),
      (-1:ℝ)^(n+1) * ((h.complex H).betti n : ℝ) :=
  (h.complex H).euler μ

theorem fixed_cycle (h : Graded e D A) (H : Stratified e D i c) (u : A.eulerIntegral μ ≠ 1) :
    ∃ (n : ℕ), n < finrank ℝ L ∧ ∃ x ∈ (A.chains (n+1)).fixed,
      Cycle e x ∧ x ∉ LinearMap.range (boundaryMap H (n+1)) := by
  obtain ⟨n,hn,x,hx,hz,hb⟩ := (h.complex H).test μ u
  exact ⟨n,hn,x,hx,(cycle_iff H).mpr hz,hb⟩

end Graded

end QINilpotent.PaperII.Euler
