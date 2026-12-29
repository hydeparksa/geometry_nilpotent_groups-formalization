module

public import QINilpotent.PaperI.DetectMark.Undo

/-! The original cone identification can be read from any marked change of gauge. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Cuts PaperII.Weak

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
variable (P : Split C)

include h in
theorem marked_limit : ∃ Φ : Identification P Q, F.Limit P Q Φ.map ∧
    ∀ x, Φ.map (P.pr 0 x) = Q.pr 0 (mean μ (θ x)) := by
  have v := h.velocity.ergodic Q h.acts h.strong P h.stationary
  obtain ⟨φ,s⟩ := v.conclusion h.strong h.bounded
  have hs : ∀ y, ∃ x, Cocycle.marking Q θ x = Q.pr 0 y := by
    intro y
    obtain ⟨x,hx⟩ := h.onto y
    rw [Cocycle.derived_top D,Q.mem_iff] at hx
    have eq := hx 0 (by decide)
    rw [map_sub,sub_eq_zero] at eq
    exact ⟨x,eq.symm⟩
  let Φ : Identification P Q :=
    ⟨LinearEquiv.ofBijective φ.toLinearMap (s.iso h.dims hs),s.limit.prod,s.blocks 0⟩
  refine ⟨Φ,undo_limit D Q r hz C P s.limit,fun x => ?_⟩
  rw [← Φ.first]
  exact s.first x

end QINilpotent.PaperI.Geometry
