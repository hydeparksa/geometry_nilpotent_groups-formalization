module

public import QINilpotent.PaperI.MaximalJoint.Inside
public import QINilpotent.PaperI.ExteriorEndpoint.Theorem

/-! Apply the exterior argument to every maximal measurement of the least realisation. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Transport Kernels Upper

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
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

set_option maxHeartbeats 800000 in
theorem windows_of_least :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U)
      (_least : F.Least e S I.toSubmodule) (_hz : Cocycle.Realising I.toSubmodule Z)
      (P : Piece (third I) (Detection.fourth I) W),
    Central I ∧ MaximalWindows e S Z.ψ V P := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V least hz P
  have act := hz.changed D h Q
  have hn := (Cocycle.concentrated_iff D I).mp hz.attained
  have poly := h.after_moments D C mom (hz.gauge h) (hz.twisted D h)
  refine ⟨(th_class Q C h mom reg b₀ b₁ cpt r₁ qi hc one FR I V least hz).central,?_⟩
  intro q _ max T
  obtain ⟨central,image,commute,ref,⟨n,⟨A⟩⟩,ins,powers⟩ :=
    inside_of_least Q C h mom reg b₀ b₁ cpt r₁ qi hc one FR I V least hz P q max
  exact ⟨image,n,A,Exterior.third_windows Q C act poly (hc.adjust Q hz.log)
    I V hn (q.comp P.p) (kills_fourth P q) A ins powers central image commute ref⟩

end QINilpotent.PaperI.OneThird
