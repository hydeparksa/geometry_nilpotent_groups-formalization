module

public import QINilpotent.PaperI.ClassPairs.Conclusion

/-! Paper I §14, th:class. Reduction of all three assertions to the scalar pairing proposition on the actual stable space. -/
@[expose] public section
namespace QINilpotent.PaperI.Discrepancy
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure
open LieSubmodule

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable {F : Cocycle μ G d} (Q : Split D) (r : F.Acts S) {z : Values M (Hilbert μ)}
    (hz : PolyMoments μ (rep z)) (h : (r.change Q hz.all).Marked e S θ)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (mom : ∀ t, PolyMoments μ (rep (θ t)))
    (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω))
include h C mom reg b₀ b₁ cpt r₁ qi
variable (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)
include hc one

theorem class_of_pair :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ),
      let E := stable (residual S θ V C (h.firstMap D C I hn))
      Paired V E → ClassBound V E := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn E pair
  let b := h.firstMap D C I hn
  have fixed : E ≤ fixedLayer (avg θ) V := by
    refine (stable_le (residual S θ V C b) 1).trans ?_
    rw [chain_succ,chain_zero,residual_top]
    exact (h.le_conj D C Q mom I V hn).1.le
  let P := Piece.standard (fourth_le I)
  let W := Piece.standard (fifth_le I)
  have := ((fourth I).toSubmodule.comap (third I).toSubmodule.subtype).isClosed_of_finiteDimensional
  have := ((fifth I).toSubmodule.comap (fourth I).toSubmodule.subtype).isClosed_of_finiteDimensional
  have comm := Powers.stable_common (Z := Factor (third I) (fourth I))
    D Q r hz h C mom reg b₀ b₁ cpt r₁ qi hc one I V hn P
  have van := Powers.fourth_vanishing (Z := Factor (third I) (fourth I))
    (Z' := Factor (fourth I) (fifth I)) D Q r hz h C mom reg b₀ b₁ cpt r₁ qi hc one I V hn P W
  exact pair.bound V E b fixed P comm W van.2

end QINilpotent.PaperI.Discrepancy
