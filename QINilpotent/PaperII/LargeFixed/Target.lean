module

public import QINilpotent.PaperII.LargeFixed.Trace
public import QINilpotent.PaperII.SymbolLossDescent.Theorem

/-! The extended matrices are an admissible target for the quadratic descent theorem. -/
@[expose] public section
namespace QINilpotent.PaperII.LargeMatrix
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Images
open Spherical
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

universe w
variable {G L : Type*} {V : Type w} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {x y z : V} {A X J : V →L[ℝ] V}
variable {t : ℝ} (d : Large (fullGroup H.horizontal) Y μ α x J t)

theorem action (a : X ∈ derived (alg (fullGroup H.horizontal))) :
    Acts (image d) X (LieAlgebra.ad ℝ _ (diag d.closed d.rev (t * (μ (coroot α)-4)) a)) :=
  ⟨fun u v => leibniz_lie (diag d.closed d.rev (t * (μ (coroot α)-4)) a) u v,fun v => natural d.closed d.polar d.rev _ a v⟩

theorem target : Target H (image d) := by
  refine ⟨fun X a => ⟨_,action d a⟩,fun K e => ?_⟩
  have f : Fixed d.closed d.rev K := fun X h => e X h _ (action d h)
  exact f.separate d (mul_ne_zero d.positive.ne' (by linarith [d.weight]))

end QINilpotent.PaperII.LargeMatrix
