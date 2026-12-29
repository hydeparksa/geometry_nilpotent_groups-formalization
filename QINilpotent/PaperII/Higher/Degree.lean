module

public import QINilpotent.PaperII.Higher.Sign

/-! A class with non-zero loss or non-zero ordinary degree has positive exterior degree. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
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

omit [FiniteDimensional ℝ V] in
theorem zero_relation {C : Chain L 0} (nz : C ∉ boundsOn H N 0)
    (u : C + (-r) • C ∈ boundsOn H N 0) : r = 1 := by
  by_contra v
  apply nz
  apply ((boundsOn H N 0).smul_mem_iff (sub_ne_zero.mpr (Ne.symm v))).mp
  rwa [sub_smul (1:ℝ) r C,one_smul ℝ C,sub_eq_add_neg,← neg_smul r C]

theorem FaceClass.positive (g : FaceClass H Y μ J j ξ C) (k : j ≠ 0 ∨ ξ ≠ 0) : 0 < n := by
  cases n with
  | succ n => exact Nat.succ_pos _
  | zero =>
    have u (A : L →L[ℝ] L) : pushChain A 0 C = C :=
      fixed_chain.mp (empty_fixed A (show C ∈ (⊤ : Submodule ℝ _) from trivial))
    have v := g.homogeneous 2 (by norm_num)
    rw [u] at v
    have d : j = 0 := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
      ((zero_relation g.live v).trans (pow_zero _).symm)
    apply ((k.resolve_left (not_not.mpr d)) _).elim
    ext Z
    have m := g.eigen Z
    rw [u] at m
    have w := Real.exp_injective ((zero_relation g.live m).trans Real.exp_zero.symm)
    simpa [d] using w

namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x)
include f

theorem sign_of_loss (a : J ⊆ nodes (fullGroup H.horizontal) Y)
    (l : EvenLoss J ξ) (p : Even j) (t : SeparatesNodes (fullGroup H.horizontal) Y J ξ)
    (c₀ : FaceClass H Y μ J j ξ C) (u : j ≠ 0 ∨ ξ ≠ 0)
    (bad : ¬ positiveTest H (fullGroup H.horizontal)) :
    piece μ J = ⊤ ∧ ∀ α ∈ J, (j:ℝ) * μ (coroot α) - ξ (coroot α) = 0 := by
  cases n with
  | zero => exact (lt_irrefl _ (c₀.positive u)).elim
  | succ n => exact f.split_sign a l p t c₀ bad

end Frame

end QINilpotent.PaperII.Higher
