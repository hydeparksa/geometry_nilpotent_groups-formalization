module

public import QINilpotent.PaperII.ImageFaces.Whole

/-! A short mark on a double bond cannot occur in a proper two-node subdiagram. This removes the spin and primitive cases. -/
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

variable {γ : T →ₗ[ℝ] ℝ}
    (f : Frame (fullGroup H.horizontal) Y μ x)
    (p : properFaces e i (fullGroup H.horizontal) Y μ x)
    (d : Descent.{w} H Y μ) (q : Quadratic H Y μ)
include f p d q

theorem double_bond (s : Sole (fullGroup H.horizontal) Y μ α)
    (k : β ∈ nodes (fullGroup H.horizontal) Y) (b : Bond α β 2 1)
    (m : γ ∈ nodes (fullGroup H.horizontal) Y) (n : γ ≠ α) (l : γ ≠ β) : False := by
  have j := Set.insert_subset s.node (Set.singleton_subset_iff.mpr k)
  have v : piece μ {α,β} ≠ ⊤ := by
    intro t
    rw [all_nodes f.toChamber j t] at m
    simp [n,l] at m
  have u := (p _ j ⟨_,Set.mem_insert _ _,s.marked⟩ v).1
  obtain ⟨P,a⟩ := unit_exists s.node.1
  obtain ⟨Q,h⟩ := unit_exists k.1
  exact Four.excluded ⟨f,s,k,b,a,h⟩ u v d q

theorem no_spin (s : Sole (fullGroup H.horizontal) Y μ γ)
    (t : Chain3 (fullGroup H.horizontal) Y α β γ 1 2) : False :=
  double_bond f p d q s t.middle t.double.flip t.left t.ends_ne t.first_ne

theorem no_primitive (s : Sole (fullGroup H.horizontal) Y μ β)
    (t : Chain3 (fullGroup H.horizontal) Y α β γ 2 1) : False :=
  double_bond f p d q s t.right t.double t.left t.first_ne t.ends_ne

end QINilpotent.PaperII.Images
