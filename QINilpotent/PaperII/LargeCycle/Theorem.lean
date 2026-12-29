module

public import QINilpotent.PaperII.LargeCycle.NoLift

/-! Paper II §§23–24. The rank-one obstruction for a reduced or a non-reduced restricted root system. -/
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

theorem rank_one (d : Spherical.Context (fullGroup H.horizontal) Y μ α x)
    (loss : Descent.{w} H Y μ) (small : Descent.{0} H Y μ)
    (f : H.tensor.first = ⊥) (n : ∃ a b c, H.tensor.T a b c ≠ 0)
    (bad : ¬ positiveTest H (fullGroup H.horizontal)) : False := by
  obtain ⟨k,b,m⟩ := d.large_even loss small f n bad
  have h : 5 < μ (coroot α) := by linarith [show (3:ℝ) ≤ k by exact_mod_cast b]
  obtain ⟨J,g,_⟩ := d.reversal m
  obtain ⟨t,z⟩ := d.large g h
  exact excluded z loss (Short.short_quadratic d.toSummit d.single bad (by linarith))

end QINilpotent.PaperII.LargeMatrix
