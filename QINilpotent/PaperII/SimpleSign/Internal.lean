module

public import QINilpotent.PaperII.SimpleSign.Generate

/-! At the exposing bound it suffices to test one raising on each simple line of the face. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering WallSpectrum
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {b : ℕ} {C : Chain L n} {N : Submodule ℝ L}

namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x)
include f

theorem of_simple (a : J ⊆ nodes (fullGroup H.horizontal) Y)
    (l : ξ ∈ AddSubmonoid.closure J) (h : Words e i c σ q)
    {z : classes H q n j}
    (m : z ∈ weight ((representation f.polar h n j).axis T) ((j:ℝ) • μ - ξ))
    (p : ∀ α ∈ J, ∃ X, UnitLowering (fullGroup H.horizontal) α X ∧
      (representation f.polar h n j).d (X†) z = 0) :
    InternalHighest (representation f.polar h n j) Y J z := by
  intro β v _ B r
  refine simple_raising f.toChamber ?_ v r
  intro α b X g
  by_cases k : α ∈ J
  · obtain ⟨U,u,t⟩ := p _ k
    obtain ⟨w,rfl⟩ := Edge.line_smul u.1 u.ne (f.lines (a k)) g
    rw [adj_smul,map_smul,smul_apply,t,smul_zero]
  by_contra n
  obtain ⟨Z,d⟩ := outside f.toChamber a
  have y := f.torus.adj_root f.closed f.polar g
  rw [neg_neg] at y
  have s := Face.weight_bound f.polar h f.torus (f.exposes d)
    (Rep.shift f.torus f.closed y m) n
  rw [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,loss_vanish d.vanish l,
    smul_eq_mul,sub_zero,d.unit _ b k] at s
  linarith

end Frame

end QINilpotent.PaperII.Higher
