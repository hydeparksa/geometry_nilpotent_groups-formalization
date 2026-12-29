module

public import QINilpotent.PaperI.ScaleCocycle.Local

/-! Local control in every finite moment for the original group and its charts. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

namespace Cocycle
variable (F : Cocycle μ G d)
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ M]
    [TopologicalSpace G] [IsTopologicalGroup G] {p : ℝ≥0∞}
variable {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

def LocallyBounded : Prop :=
  ∀ g : G, ∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ∞ → ∃ B, ∀ᶠ h in 𝓝 g, lpNorm (F.b h) q μ ≤ B

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ M] [IsTopologicalGroup H] [IsTopologicalGroup G] in
theorem local_image {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (a : F.LocallyBounded)
    (A : M →L[ℝ] Z) (g : G) (hp : 1 ≤ p) (ht : p ≠ ∞) :
    ∃ B, ∀ᶠ h in 𝓝 g, lpNorm (fun ω => A (F.b h ω)) p μ ≤ B := by
  obtain ⟨B,hB⟩ := a g p hp ht
  exact ⟨‖A‖ * B,hB.mono fun h hh => (lp_clm (F.moments h) A ht).trans
    (mul_le_mul_of_nonneg_left hh (norm_nonneg _))⟩

include Q in
theorem bounds {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] (e : ExpChart G L) (j : F.Joint) : F.LocallyBounded := by
  let _ := e.exp.symm.secondCountableTopology
  have : T2Space G := e.exp.symm.isEmbedding.t2Space
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  exact fun g _ hp ht => F.local_at Q j g hp ht

end Cocycle

end QINilpotent.PaperI.Scaling
