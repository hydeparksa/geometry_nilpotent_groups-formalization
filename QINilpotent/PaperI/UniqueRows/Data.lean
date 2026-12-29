module

public import QINilpotent.PaperI.UniqueRows.Limit

/-! Choose one maximal measurement. Its active kernel is precisely the common first radical. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise
open OneThird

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
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

set_option maxHeartbeats 800000 in
theorem regular_data :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U)
      (_least : F.Least e S I.toSubmodule) (_hz : Cocycle.Realising I.toSubmodule Z)
      (P : Piece (third I) (Detection.fourth I) W),
      ∃ (f : Dual ℝ M) (n : ℕ) (A : Mark.Diagonal V f n),
        (∀ v, v ∈ (tensor V P.p).first ↔ ∀ i, A.x i v = 0) ∧
        (∀ i a v, A.x i (V.act (avg Z.ψ) a v) = 0) ∧
        ∀ i, Windows e S ((eta V.p Z.ψ).flip (A.x i)) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V least hz P
  obtain ⟨q,hq⟩ := Kernels.maximal_exists (tensor V P.p)
  obtain ⟨central,image,commute,ref,⟨n,⟨A⟩⟩,ins,powers⟩ :=
    inside_of_least Q C h mom reg b₀ b₁ cpt r₁ qi hc one FR I V least hz P q hq
  have act := hz.changed D h Q
  have hn := (Cocycle.concentrated_iff D I).mp hz.attained
  have poly := h.after_moments D C mom (hz.gauge h) (hz.twisted D h)
  have he := ((common_of_least Q C h mom reg b₀ b₁ cpt r₁ qi hc one FR
    I V least hz P).2 q hq).1
  refine ⟨_,n,Exterior.lifted V (q.comp P.p) A (kills_fourth P q),fun v => ?_,
    Exterior.lifted_zero V (q.comp P.p) (kills_fourth P q) A _ image,?_⟩
  · rw [← he]; exact A.first _
  exact Exterior.third_windows Q C act poly (hc.adjust Q hz.log)
    I V hn (q.comp P.p) (kills_fourth P q) A ins powers central image commute ref

end QINilpotent.PaperI.Ambiguity
