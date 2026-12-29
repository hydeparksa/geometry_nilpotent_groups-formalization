module

public import QINilpotent.PaperI.DetectMark.Third

/-! Paper I §§7–8, th:detect, second assertion. The ordinary cubic is already zero, so it factors through the fourth piece by the zero map. -/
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
variable {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [FiniteDimensional ℝ Z']

set_option maxHeartbeats 1300000 in
theorem th_detect_fourth :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (q₃ : Piece (third I) (fourth I) Z) (q₄ : Piece (fourth I) (fifth I) Z'),
      let b := h.firstMap D C I hn
      let E := stable (residual S θ V C b)
      E ≤ (tensor V q₃.p).common →
      (∀ a : ℝ, 2/3 < a → ModPower (b.DOver V C E)
        (fun l => errorSize V l e S θ) (tensor V q₃.p).common a) →
      Vanishes (tensor V q₄.p) E ⊤ E ∧ Vanishes (tensor V q₄.p) ⊤ E E := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn q₃ q₄ b E common power
  let R₂ := Piece.standard (third_le I)
  let p := (Q.project 0).comp V.s
  have br := h.co_beta D C mom Q I V R₂ hn
  have vanish := third_image D Q r hz h C mom reg b₀ b₁ cpt r₁ qi hc one I V hn q₃
  have zero (x y z : Image E p) : (graded Q).stratified.tensor.T x.val y.val z.val = 0 := by
    have eq := ordinary_cube D Q I V E q₃ x y z
    rw [vanish] at eq
    exact eq.symm.trans (map_zero _)
  apply (fourth_reduction V R₂ q₃ q₄ p br common).mp
  apply passing_zero D Q r hz h C mom reg b₀ b₁ cpt r₁ qi I V hn _ 0
    (fun x y z => (zero x y z).symm)
  intro P φ s n W h3 hm ρ hρ into mark π pr
  exact Free.passing_fourth D C Q P r hz h mom hc one reg s I V R₂ hn W h3 hm ρ hρ into mark π pr
    q₃ vanish q₄ (fourth_eligible V R₂ _ _ q₃ q₄ common power)

end QINilpotent.PaperI.Geometry
