module

public import QINilpotent.PaperI.ConeLines.Centred

/-! The first displacement is constant modulo the common kernel along the normal closure of a letter whose power kills the third coordinate. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure NNReal

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [IsIsometricSMul G G] {K : ℝ≥0}
    [MeasurableSpace G] [BorelSpace G] {ρ : Measure G}
    [IsFiniteMeasureOnCompacts ρ] [IsMulRightInvariant ρ] [IsOpenPosMeasure ρ]
    {law : smoothLaw e}
    [LocallyCompactSpace G] [FiniteDimensional ℝ V]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {t : Triple V Z} {B : G → G} {F : Components V Z (Functional e univ)}

theorem offset_normal (T : Triangular e) (b : Centred D B) (o : Continuous (offset P B))
    (eq : ∀ l, F.u l = regular ρ e univ (coordinates o l))
    (sys : F.solves t (horizontal law univ P.incl))
    {v : V} (h : PurePower F (horizontal law univ P.incl) v)
    {y : G} (hy : y ∈ P.I (ℝ ∙ v)) (x : G) : offset P B (x*y) - offset P B x ∈ t.common := by
  intro i j
  apply (evalEquiv ℝ Z).injective
  apply LinearMap.ext
  intro p
  let l := p.comp (t.T i j)
  have a : Power (horizontal law univ P.incl v) (F.u l) :=
    projected_power sys (central_horizontal law T _ _) h j i p
  rw [eq] at a
  obtain ⟨_,u⟩ := b.offset_lip P
  have lp := l.toContinuousLinearMap.lipschitzWith.comp u
  have m := power_normal (P := P) (f := coordinates o l) T lp (b.flat P l) v a hy x
  change p (t.T i j (offset P B (x*y) - offset P B x)) = p 0
  rw [map_sub,map_sub,map_zero,sub_eq_zero]
  exact m

end QINilpotent.PaperI.Cones
