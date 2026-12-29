module

public import QINilpotent.PaperI.UpperPair.Clean
public import QINilpotent.PaperI.UpperPair.Cleaned
public import QINilpotent.PaperI.UpperPair.Row

/-! The pairing proposition for the least realised ideal. The first section is arbitrary. Only the diagonal contradiction uses a corrected section. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Transport Discrepancy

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
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω))
    (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)

include Q C h mom reg b₀ b₁ cpt r₁ qi hc one
universe w
variable (FR : Heat.Input.{0,w})
include FR

set_option maxHeartbeats 1000000 in
theorem pr_pair :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U)
      (_least : F.Least e S I.toSubmodule) (hz : Cocycle.Realising I.toSubmodule Z),
    let b := hz.firstMap D C h I rfl
    let E := stable (residual S Z.ψ V C b)
    Paired V E := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V least hz b E p inv zero z hz'
  by_contra ne
  have read : Reading I p (avg Z.ψ) := reading_of_invariant inv
  have act := hz.changed D h Q
  have hn := (Cocycle.concentrated_iff D I).mp hz.attained
  have poly := h.after_moments D C mom (hz.gauge h) (hz.twisted D h)
  let P := Piece.standard (fourth_le I)
  have := ((fourth I).toSubmodule.comap (third I).toSubmodule.subtype).isClosed_of_finiteDimensional
  have comm := stable_common (Z := Factor (third I) (fourth I))
    D Q h.acts hz.log act C poly reg b₀ b₁ cpt r₁ qi hc one I V hn P
  have inside : E ≤ (tensor V p).common := by
    intro w hw
    refine (tensor V p).mem_common.mpr fun x y => ?_
    have mem : ⁅V.s x,⁅V.s y,V.s w⁆⁆ ∈ third I :=
      LieSubmodule.lie_mem_lie (V.mem x) (LieSubmodule.lie_mem_lie (V.mem y) (V.mem w))
    exact read.kill _ ((P.zero _ mem).mp ((tensor V P.p).mem_common.mp (comm hw) x y))
  have scalar := scalar_of_least Q C h mom reg b₀ b₁ cpt r₁ qi hc one FR I V least hz p read
  obtain ⟨n,⟨A⟩⟩ := scalar.1.diagonal
  have : Nonempty (Fin n) := active V A read hz' ne
  obtain ⟨A',clean⟩ := cleaned_diagonal V A read.kill
  exact clean_contradiction Q C h mom reg b₀ b₁ cpt r₁ qi hc one FR
    I (corrected V p A) least hz p read A' clean (cleaned_zero V A read.kill inside zero)

end QINilpotent.PaperI.Upper
