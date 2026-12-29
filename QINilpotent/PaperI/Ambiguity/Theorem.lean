module

public import QINilpotent.PaperI.Ambiguity.Detection

/-! Paper I, th:ambiguity, for two arbitrary systems of cuts and linear extensions. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

open PaperII Detection Geometry Estimates Transfer Areas Measure Powers OneThird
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
variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {P P' : ℕ → Space S} (hP : Common e P) (hP' : Common e P')
    (Λ Λ' : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (correct : ∀ t a, Tendsto t atTop (𝓝 a) → Λ t = a)
    (correct' : ∀ t a, Tendsto t atTop (𝓝 a) → Λ' t = a)
include correct correct'

set_option maxHeartbeats 800000 in
theorem th_ambiguity :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ : LieModule.IsNilpotent M M := nilpotence D
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (T : Piece (Mark.second I) (third I) W)
      (_least : F.Least e S I.toSubmodule) (hz : Cocycle.Realising I.toSubmodule Z),
    let mc := (hz.changed D h Q).mc D C
    let hn := (Cocycle.concentrated_iff D I).mp hz.attained
    ∀ B B' : L ≃ₗ⁅ℝ⁆ M,
      mc.Matches h.stationary C.smooth hn V T hP Λ B.toLinearEquiv.toLinearMap →
      mc.Matches h.stationary C.smooth hn V T hP' Λ' B'.toLinearEquiv.toLinearMap →
      ∃! A : LieDerivation ℝ M M, Shear I B B' A := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  intro _ _ _ _ _ I V T least hz mc hn
  obtain ⟨central,test⟩ := test_of_least Q C h mom reg b₀ b₁ cpt r₁ qi hc one FR I V least hz
  exact compare h.stationary C mc hn V T hP hP' Λ Λ' correct correct' h.strong central test

end QINilpotent.PaperI.Ambiguity
