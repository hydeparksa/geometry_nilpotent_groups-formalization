module

public import QINilpotent.PaperII.Relation.Direction

/-! The one-direction recognition argument of Paper II §5.
An assignment invariant along a single non-zero direction inside
its source summand is constant. Pairwise disjointness is sufficient. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}
    {A : V →ₗ[ℝ] V} {J K : V →L[ℝ] V} {a : G → ℂ}
    {P : L →L[ℝ] L} {b χ : G → ℝ} {x y : G}
    {E F W : Submodule ℝ V} {v w : V} {s : Set (Submodule ℝ V)}
    [LocallyCompactSpace G] [IsIsometricSMul G G] {B : G ≃ G} {k l : ℝ≥0}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] {S : G → Prop}
open Assignment
variable {ι : Type*} [Finite ι] {R : ι → Submodule ℝ V} {j d : ι}

theorem line_recognition (H : Stratified e D i c) (hf : LipschitzWith k B)
    (hi : LipschitzWith l B.symm) (hv : v ∈ E) (nv : v ≠ 0)
    (disj : Pairwise fun j d => Disjoint (R j) (R d))
    (cover : ∀ a ∈ fullGroup H.horizontal, ∃ j, E.map a.toLinearMap = R j)
    (inv : ∀ j, Invariant H.horizontal μ v (imageEvent H.horizontal B E (R j))) :
    ∃ j, constantAssignment H.horizontal μ B E (R j) := by
  let S (j : ι) := imageEvent H.horizontal B E (R j)
  have : ConnectedSpace G := e.exp.surjective.connectedSpace e.exp.continuous
  have ha : ∀ᵐ x ∂μ, ∃ j ∈ (univ : Set ι), S j x := by
    filter_upwards [H.ae_block μ hf] with x hx
    obtain ⟨A,m⟩ := hx
    let a := LinearEquiv.ofBijective A (H.block_equiv hf hi m).1
    obtain ⟨j,h⟩ := cover a (blockAt.mem_fullGroup (a := a) m hf hi)
    exact ⟨_,mem_univ _,_,m,h⟩
  have uniq : ∀ j ∈ (univ : Set ι), ∀ d ∈ (univ : Set ι), ∀ x ∈ essential μ (S j),
      x ∈ essential μ (S d) → j = d := by
    intro j _ d _ x h k
    by_contra n
    apply line_moves H hf nv x
    intro t
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp (disj n) _
      (increments H hf hv (inv j) h t) (increments H hf hv (inv d) k t))
  obtain ⟨j,_,hj⟩ := single_event finite_univ ha uniq
  refine ⟨j,?_⟩
  filter_upwards [hj] with x hx
  obtain ⟨A,m,p⟩ := hx
  intro b hb
  rwa [hb.unique m]

end QINilpotent.PaperII.Relation
