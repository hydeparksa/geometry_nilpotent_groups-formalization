module

public import QINilpotent.PaperII.WallVolume.Dichotomy

/-! Paper II §12, mult:simple. The unit in degree zero works at any cut with trivial normalised character and even volume weight. -/
@[expose] public section
namespace QINilpotent.PaperII.WallClass
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}

noncomputable def empty (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] : Chain L 0 :=
  simple Fin.elim0

omit [FiniteDimensional ℝ L] in
theorem empty_fixed (A : L →L[ℝ] L) : pushChain A _ (empty L) = empty L := by
  apply ContinuousLinearMap.ext
  intro a
  exact congrArg a (show A ∘ (Fin.elim0 : Fin 0 → L) = Fin.elim0 from funext fun j => j.elim0)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem empty_weight : chainWeight e D 0 (empty L) := by
  intro r _ a
  rw [pow_zero,one_smul]
  exact DFunLike.congr_fun (empty_fixed (D.linear e r)) a

omit [FiniteDimensional ℝ V] in
theorem empty_cycle (H : Stratified e D i c) (N : Submodule ℝ L) :
    empty L ∈ cyclesOn H N 0 := ⟨simple_mem fun j => j.elim0,trivial⟩

omit [FiniteDimensional ℝ V] in
theorem empty_live (H : Stratified e D i c) (N : Submodule ℝ L) :
    empty L ∉ boundsOn H N 0 := by
  rintro ⟨C,_,eq⟩
  rw [boundary_zero] at eq
  exact zero_ne_one (DFunLike.congr_fun eq
    (ContinuousAlternatingMap.constOfIsEmpty ℝ L (Fin 0) (1 : ℝ)))

theorem unit_test (d : ActivePair (fullGroup H.horizontal) Y μ α)
    (s : Setting H Y μ α θ) (cut : 1 < θ) (b : Volume H μ α θ)
    (ev : Even b.degree) (t : Trivial s) : positiveTest H (fullGroup H.horizontal) := by
  refine b.suffices_class d s cut (empty_cycle H _) (empty_live H _) empty_weight
    (k := 0) (by simp) ev ?_
  intro X m
  rw [t X m,one_smul,empty_fixed]

end QINilpotent.PaperII.WallClass
