module

public import QINilpotent.PaperI.DetectMark.Fourth
public import QINilpotent.PaperI.IntrinsicTriple.SecondStage

/-! Paper I §9, the first part of le:twoslow. The second stage lies in the common kernel and two adjacent slow entries in the inner bracket give zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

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
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
include h C mom reg b₀ b₁ cpt r₁ qi
variable [FiniteDimensional ℝ Z]
    (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)
include hc one

theorem slow_stage :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (q : Piece (third I) (fourth I) Z),
      let L₀ := residual S θ V C (h.firstMap D C I hn)
      let T := tensor V q.p
      chain L₀ 2 ≤ T.common ∧ Vanishes T ⊤ (chain L₀ 1) (chain L₀ 1) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn q
  let R₂ := Piece.standard (third_le I)
  have br := h.co_beta D C mom Q I V R₂ hn
  exact slow_third V R₂ q br
    (th_detect_third D Q r hz h C mom reg b₀ b₁ cpt r₁ qi hc one I V hn q)

theorem stable_common :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (q : Piece (third I) (fourth I) Z),
      stable (residual S θ V C (h.firstMap D C I hn)) ≤ (tensor V q.p).common := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn q
  exact (stable_le _ 2).trans (slow_stage D Q r hz h C mom reg b₀ b₁ cpt r₁ qi hc one I V hn q).1

end QINilpotent.PaperI.Powers
