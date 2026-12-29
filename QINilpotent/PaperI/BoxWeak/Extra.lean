module

public import QINilpotent.PaperI.BoxWeak.Reindex

/-! The two extra equations hold on test functions by projection and constancy along half-weight lines. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [FiniteDimensional ℝ V] {B : V ≃ₗ[ℝ] V}
variable [IsTopologicalGroup G] (law : smoothLaw e)
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} {f : Flag.Frame τ ι}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [IsMulRightInvariant μ] {u : G → V} (hu : Continuous u)

omit [IsTopologicalGroup G] [IsMulRightInvariant μ] in
theorem projected_weak (proj : ∀ x, clean f (u x) = u x) (p : Dual ℝ V) :
    regular μ e univ (coordinates hu (p - p.comp (clean f))) = 0 := by
  have he : coordinates hu (p - p.comp (clean f)) = 0 := by
    refine ContinuousMap.ext fun x => ?_
    change p (u x) - p (clean f (u x)) = 0
    rw [proj,sub_self]
  rw [he,map_zero]

theorem half_weak (b : BlockIso f B)
    (half : ∀ x, ∀ {v : V}, v ∈ f.layer (1/2) →
      piece f 1 (u (x * P.lift v)) = piece f 1 (u x))
    (k : V) (hk : k ∈ f.layer (1/2)) (p : Dual ℝ V) :
    horizontal law univ (targetFrame P B).incl k
      (regular μ e univ (coordinates hu (p.comp (piece f 1)))) = 0 := by
  rw [← map_zero (regular μ e univ)]
  apply regular_derivative
  intro x t
  have eq (s : ℝ) :
      piece f 1 (u (x * e.exp (s • (targetFrame P B).incl k))) = piece f 1 (u x) := by
    rw [← map_smul]
    exact half x (b.inv _ _ ((f.layer (1/2)).smul_mem _ hk))
  change HasDerivAt (fun s : ℝ => p (piece f 1 (u (x * e.exp (s • (targetFrame P B).incl k))))) 0 t
  simp only [eq]
  exact hasDerivAt_const _ _

end QINilpotent.PaperI.Geometry
