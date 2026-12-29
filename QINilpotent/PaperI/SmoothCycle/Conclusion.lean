module

public import QINilpotent.PaperI.SmoothCycle.Cycle

/-! Marked rigidity from centrality of the third intrinsic term and one-third growth of the separating rows. -/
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
    {d : ℕ} (C₀ : CentralFiltration e d) {P : ℕ → Space S} (hP : Common e P)
variable (strong : S.Strong) (dims : finrank ℝ L = finrank ℝ H)
    (onto : Function.Surjective (D.a₀ O))
    (hc : O.p (mean μ D.b) = 0)
    {z : ℕ → Values V (Hilbert μ)} (hz : ∀ j, Plain e (P j) (D.original O) (z j))
    (M : Submodule ℝ (ℕ → ℝ)) (F : M →ₗ[ℝ] ℝ)
    (contains : converging ≤ M)
    (correct : ∀ (u : M) (a : ℝ), Tendsto (u : ℕ → ℝ) atTop (𝓝 a) → F u = a)
    (dom : ∀ a (f : Z →ₗ[ℝ] ℝ), (fun j => f (D.qseq O z j a)) ∈ M)

include hS hP strong dims onto hc hz contains correct in
theorem marked_of_detection (R : FourthAction S) :
    let _ := ExpChart.lieRing O.smooth
    let _ := ExpChart.lieAlgebra O.smooth
    let _ : LieModule.IsNilpotent H H := nilpotence C
    let _ := ExpChart.lieRing C₀.smooth
    let _ := ExpChart.lieAlgebra C₀.smooth
    (∀ y : H, O.p y = 0 → y ∈ layer H 1) →
    MC e S D.ψ → ∀ I : LieIdeal ℝ H, Attains I D.ψ →
      Central I →
      Detection R e D.ψ (Piece.standard (second_le I)) →
      ∃ B : L ≃ₗ⁅ℝ⁆ H, (∀ a, O.p (B a) = D.a₀ O a) ∧
        ∀ a (f : Z →ₗ[ℝ] ℝ), f (O.q (B a)) = F ⟨_,dom a f⟩ := by
  let _ := ExpChart.lieRing O.smooth
  let _ := ExpChart.lieAlgebra O.smooth
  let _ : LieModule.IsNilpotent H H := nilpotence C
  let _ := ExpChart.lieRing C₀.smooth
  let _ := ExpChart.lieAlgebra C₀.smooth
  intro _ _ _ _ _ ker h I hn central test
  exact D.marked_of_cycles O hS C C₀ hP strong dims onto hc hz M F contains correct dom
    ker h I hn central (h.cycles_of_growth hS C₀ hn hP R strong central test)

end Change

end QINilpotent.PaperI.Mark
