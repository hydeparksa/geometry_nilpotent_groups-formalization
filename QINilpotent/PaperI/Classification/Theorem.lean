module

public import QINilpotent.PaperI.Classification.Forward
public import QINilpotent.PaperI.Classification.Reverse

/-! Classification in global exponential coordinates. No choice of basepoint and no measurability of the original map are required. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory Metric
open scoped Pointwise ContDiff
open Mark Cuts Geometry

universe u w
variable {L : Type u} {G H M : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G] [IsTopologicalGroup G]
    [Group H] [MetricSpace H] [IsIsometricSMul H H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e : ExpChart G L} {d : ExpChart H M} {c m : ℕ}
    (C : CentralFiltration e c) (D : CentralFiltration d m)
    (FR : Estimates.Heat.Input.{0,w})
    (u : Subdivision G) (v : Subdivision H)
include C D FR u v

theorem iso_of_quasi {A E : ℝ} {f : G → H} (h : QuasiIsometry A E f) :
    ∃ g : G ≃ₜ* H, SmoothIso e d g := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨K,hK⟩ := exists_nat_gt (A + E + A*E)
  exact iso_of_word C D FR (u.compact 1) (unit_nhds G) (v.compact 1) (unit_nhds H)
    ((Hull.based_metric h (f 1)⁻¹).words (by simp) u v hK)

/-- Paper I, main:classification. The subdivision property holds for the
Riemannian distance by riemannian_subdivision. -/
theorem classification :
    (∃ (f : G → H) (A E : ℝ), QuasiIsometry A E f) ↔ ∃ g : G ≃ₜ* H, SmoothIso e d g := by
  constructor
  · rintro ⟨f,A,E,h⟩
    exact iso_of_quasi C D FR u v h
  · rintro ⟨g,_⟩
    have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
    have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
    exact ⟨g,quasi_of_iso u v g⟩

end QINilpotent.PaperI.Scaling
