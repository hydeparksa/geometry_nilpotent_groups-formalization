module

public import QINilpotent.PaperII.ImagePair.Triple

/-! The two adjoint contradictions in §22. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Higher

universe w
variable {G L : Type*} {V : Type w} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {x y z : V} {A X : V →L[ℝ] V}

variable {a : ℕ} {m n₀ : ℝ}

namespace Pair

variable (d : Descent.{w} H Y μ) (q : Quadratic H Y μ)
include d q

theorem excluded {p : Pair (fullGroup H.horizontal) Y μ x α β a m n₀}
    (b : p.HighestRoot ν) : False := by
  obtain ⟨X,l⟩ := unit_exists p.left.1
  obtain ⟨Z,r⟩ := unit_exists p.right.1
  have t := flip p.toChamber b.root
  rw [neg_neg] at t
  obtain ⟨A,k,n⟩ := mem_adjointWeights.mp t
  have h : ν ≠ 0 := ne_of_positive (G := fullGroup H.horizontal) (D := Y)
    ⟨p.left.1.1.trans b.tall,b.root⟩
  exact (p.source l r).exclude d q p.maximum k n h
    (p.cases b.tall b.tall') (p.model l r b k)

theorem adjoint_a (p : Pair (fullGroup H.horizontal) Y μ x α β 1 1 1) : False :=
  excluded d q p.a_two

theorem adjoint_g (p : Pair (fullGroup H.horizontal) Y μ x α β 3 0 1) : False :=
  excluded d q p.g_two

end Pair

end QINilpotent.PaperII.Images
