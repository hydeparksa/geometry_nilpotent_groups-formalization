module

public import QINilpotent.PaperII.Path.Bottom

/-! Paper II §7, common:path. Only the extreme lines and
the level between them are needed, without a model of the entire
representation on the face. -/
@[expose] public section
namespace QINilpotent.PaperII.Path
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Edge

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β η δ γ : T →ₗ[ℝ] ℝ} {J I S R : Set (T →ₗ[ℝ] ℝ)}
    {x y z : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}

theorem common_path (p : Marked (fullGroup H.horizontal) Y μ α J η)
    (wall : Commutes e i (piece μ {α})) (nz : ∃ x y z, H.tensor.T x y z ≠ 0) :
    η ∈ positive (fullGroup H.horizontal) Y ∧ Reduced (fullGroup H.horizontal) η ∧
    2 * μ (sharp T η) = 2 * η (sharp T η) ∧
    piece μ J ≠ ⊤ ∧ Commutes e i (piece μ J) ∧
    (∃ x ∈ piece μ J, x ∈ hSpace T (μ-(η+η)) ∧ x ≠ 0) ∧
    ∀ β ∈ J, finrank ℝ (piece μ (J \ {β})) + 2 ≤ finrank ℝ (piece μ J) := by
  have t := p.commutes wall
  refine ⟨p.shape.root,(p.shape.longer p.line).2,?_,t.proper nz,t,?_,?_⟩
  · have h := ne_of_positive p.shape.root
    rw [Edge.evaluate h μ,p.height,Edge.evaluate h η,coroot_value h]
  · obtain ⟨x,m,n⟩ := mem_weights.mp p.highest.occurs
    obtain ⟨X,u⟩ := unit_exists p.shape.root
    obtain ⟨_,_,b,k⟩ := p.string u m n
    exact ⟨_,in_piece (J := J) (μ := μ) (by rw [sub_sub_cancel]; exact add_mem p.route.loss p.route.loss) b,b,k⟩
  intro β a
  have d := p.drop a (I := J \ {β}) (sdiff_subset.trans p.route.nodes) (fun m => m.2 rfl)
  rwa [inf_eq_right.mpr (piece_mono sdiff_subset)] at d

end QINilpotent.PaperII.Path
