module

public import QINilpotent.PaperI.StationaryVelocity.Rigidity

/-! Reduction of the marked conclusion to the centrality and separating rows of §17. -/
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
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (O : Ordinary d V W) {P : ℕ → Space S} (hP : Common e P)
    (hp : Function.Surjective O.p)
    (ker : ∀ y, O.p y = 0 → y ∈ series D 1)
variable {Z : Change e S d} (h : F.Marked e S Z.θ)
    (hb : HasMoments μ (rep Z.b)) (hm : ∀ a, HasMoments μ (rep (Z.d a)))
    (hc : O.p (mean μ Z.b) = 0)

include hP hp ker h hb hm hc

theorem Marked.of_detection :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ : LieModule.IsNilpotent M M := nilpotence D
    ∀ I : LieIdeal ℝ M, Attains I Z.ψ → Central I →
      Detection (h.acts.spatial.fourthAction h.strong) e Z.ψ (Piece.standard (second_le I)) →
      Rigidity C O P Z.θ := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ _ I hn central det
  obtain ⟨Q⟩ := split_exists D
  have mc := (h.change D Q hb hm).mc D C
  have onto := h.onto_first _ hp O.kill
  refine ⟨Z.original_primitive O h.stationary D C.smooth hP mc,?_⟩
  intro z hz T L₀ ht hl dom
  exact Z.marked_of_detection O h.stationary D C hP h.strong h.dims onto hc hz T L₀ ht hl dom
    (h.acts.spatial.fourthAction h.strong) ker mc I hn central det

theorem Marked.of_third_zero :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ I : LieIdeal ℝ M, Attains I Z.ψ → third I = ⊥ → Rigidity C O P Z.θ := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I hn ht
  obtain ⟨Q⟩ := split_exists D
  have mc := (h.change D Q hb hm).mc D C
  have onto := h.onto_first _ hp O.kill
  refine ⟨Z.original_primitive O h.stationary D C.smooth hP mc,?_⟩
  intro z hz T L₀ ht' hl dom
  exact Z.marked_small O h.stationary D C.smooth hP h.strong h.dims onto hc hz T L₀ ht' hl dom
    ker mc I hn ht

end Cocycle

end QINilpotent.PaperI.Scaling
