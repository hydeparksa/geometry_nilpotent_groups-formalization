module

public import QINilpotent.PaperI.Ambiguity.Compare

/-! The maximal-rank forms supply separating measurements with the required powers. -/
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

set_option maxHeartbeats 800000 in
theorem test_of_least :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U)
      (_least : F.Least e S I.toSubmodule) (_hz : Cocycle.Realising I.toSubmodule Z),
      Central I ∧ PowerTest e S Z.ψ V := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V least hz
  have act := hz.changed D h Q
  have hn := (Cocycle.concentrated_iff D I).mp hz.attained
  have poly := h.after_moments D C mom (hz.gauge h) (hz.twisted D h)
  have central := (Upper.th_class Q C h mom reg b₀ b₁ cpt r₁ qi hc one FR I V least hz).central
  refine ⟨central,fun z hz' hne => ?_⟩
  let P := Piece.standard (Detection.fourth_le I)
  obtain ⟨q,_,max,ne⟩ := separates V P central hz' hne
  obtain ⟨_,_,_,_,⟨n,⟨A⟩⟩,ins,_⟩ :=
    inside_of_least Q C h mom reg b₀ b₁ cpt r₁ qi hc one FR I V least hz P q max
  exact ⟨_,n,Exterior.lifted V (q.comp P.p) A (kills_fourth P q),ne,
    kernel_powers Q C act poly I V hn (q.comp P.p) (kills_fourth P q) A ins⟩

end QINilpotent.PaperI.Ambiguity
