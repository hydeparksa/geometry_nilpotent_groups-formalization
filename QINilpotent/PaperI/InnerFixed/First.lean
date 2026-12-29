module

public import QINilpotent.PaperI.InnerFixed.Chain

/-! The first residual space is fixed for any gauge realising the ideal. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}
variable (h : F.Marked e S θ) (mom : ∀ a, PolyMoments μ (rep (θ a)))
    (hx : Gauge e h.acts.spatial x) (s : F.Twisted e x α) (hα : Concentrated N α)
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

include D C h mom hx s hα

theorem Marked.gauge_fixed :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (_ : I.toSubmodule = N) (V : Piece I (second I) U)
      (a : FirstMap e (avg α) I),
      Scaling.residual S α V C a ⊤ ≤ fixedLayer (avg α) V := by
  intro _ _ I hi V a
  subst N
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨B,hB,_⟩ := h.after_gauge D C hx s
  have ha := (concentrated_iff D I).mp hα
  have hm := h.after_moments D C mom hx s
  rw [residual_top]
  exact (hB.le_conj D C Q hm I V ha).1.le

end Cocycle

end QINilpotent.PaperI.Scaling
