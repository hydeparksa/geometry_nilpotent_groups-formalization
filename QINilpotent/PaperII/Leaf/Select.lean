module

public import QINilpotent.PaperII.Leaf.Overlap

/-! Select the first available value from a countable family
of Borel functions. Outside the union any member will do. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff



theorem select {ι : Type*} [Countable ι] [Nonempty ι] {X : Type*} [MeasurableSpace X]
    {s : ι → Set X} {u : ι → X → ℝ} (ms : ∀ i, MeasurableSet (s i))
    (mu : ∀ i, Measurable (u i)) : ∃ a : X → ℝ, Measurable a ∧
    ∀ x, ∃ i, a x = u i x ∧ ((∃ j, x ∈ s j) → x ∈ s i) := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat ι
  let p (n : ℕ) (x : X) := x ∈ s (e n) ∨ x ∉ ⋃ i, s i
  have mp (n : ℕ) : MeasurableSet {x | p n x} :=
    (ms (e n)).union (MeasurableSet.iUnion ms).compl
  have ex (x : X) : ∃ n, p n x := by
    by_cases h : x ∈ ⋃ i, s i
    · obtain ⟨i,t⟩ := mem_iUnion.mp h
      obtain ⟨n,rfl⟩ := he i
      exact ⟨n,Or.inl t⟩
    exact ⟨0,Or.inr h⟩
  refine ⟨_,Measurable.find (f := u ∘ e) (fun n => mu (e n)) mp ex,fun x =>
    ⟨e (Nat.find (ex x)),rfl,fun h => ?_⟩⟩
  exact (Nat.find_spec (ex x)).resolve_right (not_not.mpr (mem_iUnion.mpr h))

end QINilpotent.PaperII.Leaf
