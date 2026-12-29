module

public import QINilpotent.PaperI.ChoiceMark.Ordinary

/-! The ordinary entry uses exactly the second marking of the original cocycle, before the change of gauge. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace
open Mark

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {H N V Z : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {l : ExpChart N H} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)}
variable (D : Change e S l) (O : Ordinary l V Z) (hS : Stationary S)
variable {c : ℕ} (C : CentralFiltration l c) [FiniteDimensional ℝ L]
    (law : smoothLaw e) {P : ℕ → Space S} (hP : Common e P)

include C law hS in
theorem original (A : Exhaustion e S) :
    let _ := ExpChart.lieRing O.smooth
    let _ := ExpChart.lieAlgebra O.smooth
    MC e S D.ψ →
    ∃ d : Entry e S (L →ₗ[ℝ] Z), ∀ (R : ℕ → Space S), Common e R →
      ∀ z : ℕ → Values V (Hilbert μ), (∀ j, Plain e (R j) (D.original O) (z j)) →
      ∀ Λ : Dual ℝ (ℕ → ℝ), Extends Λ → ∀ a (f : Dual ℝ Z),
        f (d.value R Λ a) = Λ (fun j => f (D.qseq O z j a)) := by
  let _ := ExpChart.lieRing O.smooth
  let _ := ExpChart.lieAlgebra O.smooth
  intro _ _ h
  exact ordinary O.γ (α := D.original O) A (D.B O)
    (fun R hR => (D.original_primitive O hS C law hR h).exists)

end QINilpotent.PaperI.Choices
