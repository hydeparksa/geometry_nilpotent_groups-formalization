module

public import QINilpotent.PaperII.FaceVolume.Simple

/-! Unimodularity gives a surviving top cycle on every leaf. -/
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

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem basis_in_frame (h : LinearIndependent ℝ p) (e : frame p = N) :
    ∃ b : Basis (Fin (n+1)) ℝ N, N.subtype ∘ b = p := by
  subst N
  refine ⟨Basis.span h,?_⟩
  funext j
  exact congrArg Subtype.val (Basis.span_apply h j)

omit [FiniteDimensional ℝ V] in
theorem top_live (H : Stratified e D i c) (E : Submodule ℝ V)
    (h : LinearIndependent ℝ p) (g : frame p = leafSpace e i E) :
    simple p ∈ cyclesOn H (leafSpace e i E) (n+1) ∧
    simple p ∉ boundsOn H (leafSpace e i E) (n+1) := by
  have v := frame_dimension h
  rw [g] at v
  refine ⟨⟨simple_mem (fun j => g ▸ frame_mem p j),closed_succ.mpr ((cycle_iff H).mp ?_)⟩,?_⟩
  · obtain ⟨b,rfl⟩ := basis_in_frame h g
    have l : simple b ∈ cycles (H.leafChart E) (H.leaf_invariant E).restrict n (H.leaf E).dimension :=
      ⟨volume_cycle (H.leaf E) b,volume_weight (H.leaf E) b⟩
    exact (include_cycle l).1
  rw [boundsOn,part_above (show finrank ℝ (leafSpace e i E) < n+1+1 by omega),Submodule.map_bot]
  exact simple_ne h

end QINilpotent.PaperII.Higher
