module

public import QINilpotent.PaperI.DetectMark.Vanishing

/-! Detection in degree three uses no preliminary power estimate on the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Cuts PaperII.Weak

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
attribute [local instance] gradedMetric graded_left
include h C mom reg b₀ b₁ cpt r₁ qi
variable [FiniteDimensional ℝ Z]
    (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)
include hc one

set_option maxHeartbeats 800000 in
theorem third_image :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (q : Piece (third I) (fourth I) Z),
      let E := stable (residual S θ V C (h.firstMap D C I hn))
      (induced (tensor V q.p) E ((Q.project 0).comp V.s)).T = 0 := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn q E
  let R₂ := Piece.standard (third_le I)
  apply passing_zero D Q r hz h C mom reg b₀ b₁ cpt r₁ qi I V hn _ _ (ordinary_cube D Q I V E q)
  intro P φ s n W h3 hm ρ hρ into mark π pr
  exact Free.passing_third D C Q P r hz h mom hc one reg s I V R₂ hn W h3 hm ρ hρ into mark π pr q

theorem th_detect_third :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (q : Piece (third I) (fourth I) Z),
      let E := stable (residual S θ V C (h.firstMap D C I hn))
      Vanishes (tensor V q.p) E E E := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn q E
  let R₂ := Piece.standard (third_le I)
  have br := h.co_beta D C mom Q I V R₂ hn
  exact (third_reduction V R₂ q _ br).mp
    (third_image D Q r hz h C mom reg b₀ b₁ cpt r₁ qi hc one I V hn q)

end QINilpotent.PaperI.Geometry
