module

public import QINilpotent.PaperI.Classification.Graph

/-! Forget the markings by making a single choice of a linear limit for all the rows. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory Metric
open scoped Pointwise ContDiff
open Mark Cuts Geometry

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G H M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e : ExpChart G L} {d : ExpChart H M} {c m : ℕ}
    (C : CentralFiltration e c) (D : CentralFiltration d m)
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Action G (Hilbert μ)} {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
    (O : Ordinary d V W) {P : ℕ → Space S}

include D

theorem Cocycle.Rigidity.isomorphism (h : Cocycle.Rigidity C O P θ) :
    ∃ f : G ≃ₜ* H, SmoothIso e d f := by
  let _ := ExpChart.lieRing O.smooth
  let _ := ExpChart.lieAlgebra O.smooth
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  obtain ⟨z,hz,_⟩ := h.1
  obtain ⟨F,hF⟩ := PaperI.limit_exists
  obtain ⟨B,_,_⟩ := h.2 z hz ⊤ (F.comp (⊤ : Submodule ℝ (ℕ → ℝ)).subtype)
    le_top (fun t a => hF t a) (fun _ _ => Submodule.mem_top)
  obtain ⟨f,s,_⟩ := integrate C D B
  exact ⟨f,s⟩

end QINilpotent.PaperI.Scaling
