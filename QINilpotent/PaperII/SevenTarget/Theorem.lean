module

public import QINilpotent.PaperII.SevenTarget.Action

/-! The short fundamental G₂ case of Paper II §22. The argument takes precisely the descent conclusion of §21 as a premise. -/
@[expose] public section
namespace QINilpotent.PaperII.Seven
open Module Set
open Images
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {S₀ : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : S₀} {μ ν α β δ κ : S₀ →ₗ[ℝ] ℝ}
    {x y z : V} {A X : V →L[ℝ] V}

theorem excluded (d : Descent.{0} H Y μ) (q : Quadratic H Y μ)
    (s : Source (fullGroup H.horizontal) Y μ x rules) : False := by
  obtain ⟨f,h⟩ := Images.compare s.peak_highest positive s.peak_spans
  exact forbidden h (d.quadratic q (target h) (s.test (quadratic h)))

theorem short_g (d : Descent.{0} H Y μ) (q : Quadratic H Y μ)
    (p : Images.Pair (fullGroup H.horizontal) Y μ x α β 3 1 0) : False := by
  obtain ⟨X,l⟩ := unit_exists p.left.1
  obtain ⟨Z,r⟩ := unit_exists p.right.1
  exact excluded d q (p.source l r)

end QINilpotent.PaperII.Seven
