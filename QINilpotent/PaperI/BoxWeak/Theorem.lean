module

public import QINilpotent.PaperI.BoxWeak.Extra

/-! The limiting contact equations and the two normalisations imply vanishing of all sufficiently long words on the original group. -/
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
variable [FiniteDimensional ℝ Z] [FiniteDimensional ℝ L]
    {w : G → V →ₗ[ℝ] Z} {z : G → Z}
    (hw : ∀ a, Continuous (fun x => w x a)) (hz : Continuous z)

include hw hz in
theorem variation_killed (T : Triangular e) (b : BlockIso f B)
    (proj : ∀ x, clean f (u x) = u x)
    (half : ∀ x, ∀ {v : V}, v ∈ f.layer (1/2) →
      piece f 1 (u (x * P.lift v)) = piece f 1 (u x))
    (sys : HorizontalSystem (targetFrame P B) f.leading u w z) :
    ∃ n, ∀ p : Dual ℝ V, killed (horizontal law univ P.incl) n
      (regular μ e univ (coordinates hu p)) := by
  let F := components hu hw hz μ e
  have sol : BoxSystem f F (horizontal law univ (targetFrame P B).incl) :=
    ⟨weak_equations hu hw hz μ law sys,
      projected_weak μ hu proj,half_weak law μ hu b half⟩
  obtain ⟨n,k⟩ := BoxSystem.bound (M := Functional e univ) f T.depth
  exact ⟨n,fun p => killed_original P B law (k _ (central_horizontal law T _ _) F sol p)⟩

end QINilpotent.PaperI.Geometry
