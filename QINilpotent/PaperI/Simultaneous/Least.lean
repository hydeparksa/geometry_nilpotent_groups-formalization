module

public import QINilpotent.PaperI.ChoiceLift.Stationary

/-! The isomorphism constructed in §17 carries the intrinsic second marking of the least ideal. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open PaperII Detection Mark Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open OneThird

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    {Z : Change e S d} (h : F.Marked e S Z.θ) (mom : ∀ t, PolyMoments μ (rep (Z.θ t)))
    (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω))
    (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)

include Q C h mom reg b₀ b₁ cpt r₁ qi hc one
universe w
variable (FR : Heat.Input.{0,w})
include FR

variable {P : ℕ → Space S} (hP : Common e P)
    (Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (correct : ∀ t a, Tendsto t atTop (𝓝 a) → Λ t = a)
include hP correct

set_option maxHeartbeats 800000 in
theorem Cocycle.Marked.least_lift :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ : LieModule.IsNilpotent M M := nilpotence D
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∀ (I : LieIdeal ℝ M) (_least : F.Least e S I.toSubmodule) (hz : Cocycle.Realising I.toSubmodule Z),
    let mc := (hz.changed D h Q).mc D C
    ∃ B : L ≃ₗ⁅ℝ⁆ M,
      mc.Matches h.stationary C.smooth ((Cocycle.concentrated_iff D I).mp hz.attained)
        (Piece.standard (second_le I)) (Piece.standard (third_le I)) hP Λ B.toLinearEquiv.toLinearMap := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  intro _ _ _ _ _ I least hz mc
  obtain ⟨s,hs⟩ := split_boundary (boundary e)
  obtain ⟨B,_,hb⟩ := h.specified_lift Q C mom reg b₀ b₁ cpt r₁ qi hc one FR hP Λ correct s hs I
    (Piece.standard (second_le I)) (Piece.standard (third_le I)) least hz
  exact ⟨B,hb⟩

end QINilpotent.PaperI.Scaling
