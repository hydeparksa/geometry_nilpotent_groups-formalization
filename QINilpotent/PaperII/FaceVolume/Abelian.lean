module

public import QINilpotent.PaperII.FaceVolume.Top

/-! On an abelian subalgebra every supported chain is a cycle and the only boundary is zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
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
    {p : Fin (n+1) → L} {N : Submodule ℝ L}

omit [FiniteDimensional ℝ V]

theorem abelian_part (H : Stratified e D i c) (h : ∀ u ∈ N, ∀ v ∈ N, e.ad u v = 0)
    (n : ℕ) : part N n ≤ closedChains H n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    apply part_le
    intro p m
    have v := ih (simple_mem (u := Fin.tail p) (fun j => m j.succ))
    have z : absorbs e (p 0) (Fin.tail p) := by
      intro j
      rw [h _ (m 0) (Fin.tail p j) (m j.succ)]
      exact Submodule.zero_mem _
    have t := closed_insert z v
    rw [insert_simple,show Matrix.vecCons (p 0) (Fin.tail p) = p from
      funext (fun j => by cases j using Fin.cases <;> rfl)] at t
    exact t

theorem abelian_live (H : Stratified e D i c) (h : ∀ u ∈ N, ∀ v ∈ N, e.ad u v = 0)
    {C : Chain L n} (m : C ∈ part N n) (p : C ≠ 0) :
    C ∈ cyclesOn H N n ∧ C ∉ boundsOn H N n := by
  refine ⟨⟨m,abelian_part H h _ m⟩,?_⟩
  rintro ⟨B,k,rfl⟩
  exact p (closed_succ.mp (abelian_part H h _ k))

omit [FiniteDimensional ℝ L] in
theorem commuting_leaf (t : Path.Commutes e i E) :
    ∀ u ∈ leafSpace e i E, ∀ v ∈ leafSpace e i E, e.ad u v = 0 := by
  have g : leafSpace e i E ≤ (i.comp E.subtype).range := by
    refine iSup_le (stratum_le (fun a => ⟨a,rfl⟩) ?_)
    rintro a _ ⟨b,rfl⟩
    change e.ad (i a) (i b) ∈ _
    rw [t _ a.property _ b.property]
    exact Submodule.zero_mem _
  intro u l v p
  obtain ⟨a,rfl⟩ := g l
  obtain ⟨b,rfl⟩ := g p
  exact t _ a.property _ b.property

end QINilpotent.PaperII.Higher
