module

public import QINilpotent.PaperII.LastClass.Support

/-! Restrict the word model to the neutral subspace. The based group acts by orthogonal transformations on this model. -/
@[expose] public section
namespace QINilpotent.PaperII.LastClass
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume WallClass LastCut LastLowering

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} 
    {b : Volume H μ α 2}
    {U R₀ : V →L[ℝ] V}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {z z' : W}

noncomputable def standard (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] : Rotations.Frame W :=
  let e := stdOrthonormalBasis ℝ W
  ⟨innerₗ W,fun u v => real_inner_comm v u,e,fun i =>
    (real_inner_self_eq_norm_sq _).trans (by rw [e.orthonormal.norm_eq_one i,one_pow]),
    e.sum_repr'⟩

namespace Section
variable (m : Model H W) (N : Submodule ℝ L)

noncomputable abbrev space := N.comap m.map.toLinearMap

noncomputable def project : space m N →ₗ[ℝ] L := m.map.toLinearMap.domRestrict _

theorem mem (x : space m N) : project m N x ∈ N := x.property

theorem onto (u : L) (hu : u ∈ N) : ∃ x, project m N x = u := by
  obtain ⟨z,rfl⟩ := m.map.surjective u
  exact ⟨⟨z,hu⟩,rfl⟩

theorem action (a : X ∈ operators (K (fullGroup H.horizontal)))
    (p : ∀ u ∈ N, extend H X u ∈ N) :
    ∃ R : Module.End ℝ (space m N), (standard _).Orthogonal R ∧
      ∀ x, extend H X (project m N x) = project m N (R x) := by
  have t : ∀ z ∈ space m N, m.ρ.act X z ∈ space m N := by
    intro z hz
    change m.map (m.ρ.act X z) ∈ N
    rw [← m.intertwine (mem_K.mp a).1]
    exact p _ hz
  refine ⟨(m.ρ.act X).toLinearMap.restrict t,?_,fun x => m.intertwine (mem_K.mp a).1 x.val⟩
  intro x y
  change ⟪m.ρ.act X x.val,m.ρ.act X y.val⟫ = ⟪x.val,y.val⟫
  rw [← ContinuousLinearMap.adjoint_inner_right,← mul_apply_eq_comp,m.ρ.orthogonal a]
  rfl

end Section

end QINilpotent.PaperII.LastClass
