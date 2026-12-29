module

public import QINilpotent.PaperI.UpperTwo.Theorem

/-! Paper I §14, eq:isotropic for the actual scalar tensor. This uses the powers derived from the scalar normal form. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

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
include h C mom reg b₀ b₁ cpt r₁ qi
variable (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)
include hc one
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isotropic :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let b := h.firstMap D C I hn
    let F₀ := residual S θ V C b
    ∀ (A : Diagonal T ι),
    HiddenPowers A (b.D C) (b.DOver V C T.first) (b.DOver V C T.common)
      (fun l => errorSize V l e S θ) →
    stable F₀ ≤ orth (Loops.tau V p) (stable F₀) → Isotropic F₀ T (Loops.tau V p) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill T b F₀ A rates zero
  have two := altpassive Q C h mom I V hn p kill A rates
  apply Passive.conclude rates two (residual_mono V C b) rfl (tau_skew V p) _ zero
  let P := Piece.standard (fourth_le I)
  have := ((fourth I).toSubmodule.comap (third I).toSubmodule.subtype).isClosed_of_finiteDimensional
  have comm := stable_common (Z := Factor (third I) (fourth I))
    D Q r hz h C mom reg b₀ b₁ cpt r₁ qi hc one I V hn P
  intro z hz
  refine T.mem_common.mpr fun x y => ?_
  have mem : ⁅V.s x,⁅V.s y,V.s z⁆⁆ ∈ third I :=
    LieSubmodule.lie_mem_lie (V.mem x) (LieSubmodule.lie_mem_lie (V.mem y) (V.mem z))
  exact kill _ ((P.zero _ mem).mp ((tensor V P.p).mem_common.mp (comm hz) x y))

end QINilpotent.PaperI.Upper
