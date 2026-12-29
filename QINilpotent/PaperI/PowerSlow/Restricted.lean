module

public import QINilpotent.PaperI.PowerSlow.Stage

/-! The ordinary restricted power conclusion of th:powers suffices for fourth-component detection. -/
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
variable {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [FiniteDimensional ℝ Z']

theorem fourth_of_power :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (q₃ : Piece (third I) (fourth I) Z) (q₄ : Piece (fourth I) (fifth I) Z'),
      let b := h.firstMap D C I hn
      let E := stable (residual S θ V C b)
      let T := tensor V q₃.p
      (∀ a : ℝ, 2/3 < a → ModPower (b.DOver V C T.first)
        (fun l => errorSize V l e S θ) T.common a) →
      Vanishes (tensor V q₄.p) E ⊤ E ∧ Vanishes (tensor V q₄.p) ⊤ E E := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn q₃ q₄ b E T power
  have le := stable_common D Q r hz h C mom reg b₀ b₁ cpt r₁ qi hc one I V hn q₃
  apply th_detect_fourth D Q r hz h C mom reg b₀ b₁ cpt r₁ qi hc one I V hn q₃ q₄ le
  exact fun a ha l hl => (power a ha l hl).restrict
    (b.mono V C (le.trans T.common_le_first))

end QINilpotent.PaperI.Powers
