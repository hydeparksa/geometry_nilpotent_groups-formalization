module

public import QINilpotent.PaperI.MarkSmall.First
public import QINilpotent.PaperI.MarkSmall.Filtration

/-! The original first marking, its fluctuation and its unique primitive on the cuts. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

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
namespace Change
variable (D : Change e S l) (O : Ordinary l V Z) (hS : Stationary S)
variable {c : ℕ} (C : CentralFiltration l c) [FiniteDimensional ℝ L]
    (law : smoothLaw e) {P : ℕ → Space S} (hP : Common e P)

noncomputable def a₀ : L →ₗ[ℝ] V := O.p.comp ((mean μ).comp D.θ)

noncomputable def qseq (z : ℕ → Values V (Hilbert μ)) (j : ℕ) : L →ₗ[ℝ] Z :=
  marking (D.B O) O.γ (z j) (D.original O)

include hS law hP C in
omit [FiniteDimensional ℝ Z] in
theorem original_primitive :
    let _ := ExpChart.lieRing O.smooth
    let _ := ExpChart.lieAlgebra O.smooth
    MC e S D.ψ →
    ∃! z : ℕ → Values V (Hilbert μ), ∀ j, Plain e (P j) (D.original O) (z j) := by
  let _ := ExpChart.lieRing O.smooth
  let _ := ExpChart.lieAlgebra O.smooth
  let _ : LieModule.IsNilpotent H H := nilpotence C
  intro _ _ h
  let I : LieIdeal ℝ H := ⊤
  have hn : Attains I D.ψ := fun _ => Eventually.of_forall fun _ => LieSubmodule.mem_top _
  let Y := Piece.standard (second_le I)
  have he := D.plain_exists O hS (h.rho_zero hS law hn Y O.p O.kill)
    (hn.project Y O.p O.kill) (h.solves hS law hn Y hP)
  exact ⟨_,he,fun _ hz => funext fun j => (hz j).unique (he j) (hP.cut j)⟩

end Change

end QINilpotent.PaperI.Mark
