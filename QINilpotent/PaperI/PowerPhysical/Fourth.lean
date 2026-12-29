module

public import QINilpotent.PaperI.PowerPhysical.Restricted
public import QINilpotent.PaperI.PowerSlow.Restricted

/-! Paper I, eq:fourentry. The endpoint power bound supplies both of the fourth-component vanishings. -/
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
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
include h C mom reg b₀ b₁ cpt r₁ qi
variable [FiniteDimensional ℝ Z]
    (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)
include hc one

theorem four_entry :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (q₃ : Piece (third I) (fourth I) Z),
      let b := h.firstMap D C I hn
      let T := tensor V q₃.p
      ModPower (b.DOver V C T.first) (fun l => errorSize V l e S θ) T.common (2/3) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn q₃ b T
  obtain ⟨f⟩ := Flag.frame (tensor V q₃.p)
  have p := th_powers D Q r hz h C mom reg b₀ b₁ cpt r₁ qi hc one I V hn q₃.p q₃.kill f
  have rows := (inner_bounds (D := D) C h mom I V hn).rows
  exact p.mod_restricted (rows.restrict (fun _ hg => hg.1))

variable {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [FiniteDimensional ℝ Z']

theorem fourth_vanishing :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (_q₃ : Piece (third I) (fourth I) Z) (q₄ : Piece (fourth I) (fifth I) Z'),
      let b := h.firstMap D C I hn
      let E := stable (residual S θ V C b)
      Vanishes (tensor V q₄.p) E ⊤ E ∧ Vanishes (tensor V q₄.p) ⊤ E E := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn q₃ q₄
  have p := four_entry D Q r hz h C mom reg b₀ b₁ cpt r₁ qi hc one I V hn q₃
  exact fourth_of_power D Q r hz h C mom reg b₀ b₁ cpt r₁ qi hc one I V hn q₃ q₄
    (fun _ ha l hl => (p l hl).raise ha.le)

end QINilpotent.PaperI.Powers
