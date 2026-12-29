module

public import QINilpotent.PaperI.PowerPhysical.Square

/-! The two-slow vanishing passes through every measurement of the third layer. The full subquotient uses its quotient norm for the geometric argument. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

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
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
include h C mom reg b₀ b₁ cpt r₁ qi
variable (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)
include hc one

theorem two_slow_measurement :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (q : M →ₗ[ℝ] Z) (_kill : ∀ z ∈ fourth I, q z = 0),
    let F₀ := residual S θ V C (h.firstMap D C I hn)
    TwoSlow (tensor V q) (chain F₀ 1) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn q kill F₀
  let W := Factor (third I) (fourth I)
  let A : Piece (third I) (fourth I) W := Piece.standard (fourth_le I)
  have := ((fourth I).toSubmodule.comap (third I).toSubmodule.subtype).isClosed_of_finiteDimensional
  have off := (le_twoslow (Z := W) D Q r hz h C mom reg b₀ b₁ cpt r₁ qi hc one I V hn A).2
  have pass (x y z : U) (zero : (tensor V A.p).T x y z = 0) : (tensor V q).T x y z = 0 := by
    have mem : ⁅V.s x,⁅V.s y,V.s z⁆⁆ ∈ third I :=
      LieSubmodule.lie_mem_lie (V.mem x) (LieSubmodule.lie_mem_lie (V.mem y) (V.mem z))
    exact kill _ ((A.zero _ mem).mp zero)
  exact ⟨fun x hx y hy z hZ => pass x y z (off.last x hx y hy z hZ),
    fun x hx y hy z hZ => pass x y z (off.first x hx y hy z hZ)⟩

end QINilpotent.PaperI.Powers
