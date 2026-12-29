module

public import QINilpotent.PaperI.StationaryVelocity.Gauge

/-! The inner comparison for an attained ideal after an arbitrary admissible change. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
namespace Cocycle
variable {F : Cocycle μ G d}
variable (h : F.Marked e S θ)
include C

include h

theorem Marked.grinner {B : ℕ → Space S} (hB : Common e B) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M), Attains I θ →
    ∃ b : FirstMap e (avg θ) I,
      let hi : d.ideal I.toSubmodule := fun _ _ hy => I.lie_mem hy
      let mK : d.matches (D.subgroup hi.closedUnder) I.toSubmodule := D.exp_mem hi.closedUnder
      let mJ : e.matches (b.D C) (FirstMap.inner (avg θ) I) := b.exp_mem C
      ∀ (P : Split (restrict C mJ)) (Q : Split (restrict D mK)),
        Equivariant mJ mK C D P Q b.ideal hi F θ := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I hn
  exact ⟨h.firstMap D C I hn,h.velocity.grinner_equivariant C D h.acts h.strong h.bounded
    h.stationary hB h.dims I (h.mc D C) hn _⟩

theorem Marked.inner_dimension :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ I : LieIdeal ℝ M, Attains I θ →
      finrank ℝ (FirstMap.inner (avg θ) I) = finrank ℝ I := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I hn
  exact (h.firstMap D C I hn).dimensions h.dims

end Cocycle

end QINilpotent.PaperI.Scaling
