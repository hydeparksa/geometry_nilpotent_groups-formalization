module

public import QINilpotent.PaperII.Euler.Complex

/-! Cancellation of the invariant boundaries. The partial sum has just
one uncancelled boundary term, which vanishes in top degree. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {n : ℕ}
    {C : Type*} [Group C] [TopologicalSpace C]
    [MeasurableSpace C] [BorelSpace C] [IsTopologicalGroup C] [CompactSpace C]
    (μ : Measure C) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

namespace Differential

variable {A : LinearAction C L} (δ : Differential A)

include μ in
theorem partial_sum (m : ℕ) :
    ∑ n ∈ Finset.range (m+1), (-1:ℝ)^n * (finrank ℝ (A.chains n).fixed : ℝ) =
    1 + (∑ n ∈ Finset.range m, (-1:ℝ)^(n+1) * (δ.betti n : ℝ)) +
      (-1:ℝ)^m * (δ.boundariesRank m : ℝ) := by
  induction m with
  | zero => simp [A.rank_zero,δ.bottom]
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ _ m,δ.dimension μ m]
    push_cast
    rw [pow_succ]
    ring

/-- The determinant integral is the alternating sum of the fixed
homology dimensions, with degree zero displayed separately. -/
theorem euler : A.eulerIntegral μ = 1 + ∑ n ∈ Finset.range (finrank ℝ L),
    (-1:ℝ)^(n+1) * (δ.betti n : ℝ) := by
  rw [A.integral μ,δ.partial_sum μ,δ.top,Nat.cast_zero,mul_zero,add_zero]

theorem test (h : A.eulerIntegral μ ≠ 1) :
    ∃ (n : ℕ), n < finrank ℝ L ∧ ∃ x ∈ (A.chains (n+1)).fixed,
      δ.d n x = 0 ∧ x ∉ LinearMap.range (δ.d (n+1)) := by
  by_contra! hbad
  apply h
  rw [δ.euler μ,add_eq_left]
  refine Finset.sum_eq_zero fun n hn => ?_
  have hz : δ.betti n = 0 := by
    by_contra hne
    obtain ⟨x,hx,hk,hb⟩ := δ.cycle μ hne
    exact hb (hbad n (Finset.mem_range.mp hn) x hx hk)
  simp [hz]

end Differential

end QINilpotent.PaperII.Euler
