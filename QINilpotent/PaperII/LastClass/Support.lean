module

public import QINilpotent.PaperII.LastClass.Detection

/-! Chains on the abelian last layer have zero boundary. The bivector is homogeneous of twice the last degree. -/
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
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {b : Volume H μ α 2}
    {U R₀ : V →L[ℝ] V}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {z z' : W}

omit [FiniteDimensional ℝ V] in
theorem abelian_boundary (H : Stratified e D i c)
    (a : ∀ ⦃u⦄, u ∈ N → ∀ ⦃v⦄, v ∈ N → e.ad u v = 0)
    {C : Chain L (j+1)} (hc : C ∈ part N (j+1)) : boundaryMap H j C = 0 := by
  cases j with
  | zero => exact boundary_zero _ _
  | succ j =>
    suffices part N (j+2) ≤ LinearMap.ker (boundaryMap H (j+1)) from this hc
    apply part_le
    intro w hw
    rw [LinearMap.mem_ker,boundary_pairs]
    have z (l m) : e.ad (w l) (w m) = 0 := a (hw _) (hw _)
    simp only [z,← insert_simple,insert_zero,smul_zero,Finset.sum_const_zero]

variable (f : Rotations.Frame W) {J : L →L[ℝ] L}

theorem supported (h : ∀ x, q x ∈ N) (g : ∀ y ∈ N, J y ∈ N) :
    bivector f q J ∈ part N 2 :=
  Submodule.sum_mem _ (fun j _ => insert_mem (h (f.e j)) (insert_mem (g _ (h (f.e j)))
    (simple_mem (u := (Fin.elim0 : Fin 0 → L)) fun l => l.elim0)))

omit [FiniteDimensional ℝ V] in
theorem weight (H : Stratified e D i c) (h : ∀ x, q x ∈ N) (g : ∀ y ∈ N, J y ∈ N)
    (hn : N ≤ stratum e i n) : chainWeight e D (n+1+(n+1)) (bivector f q J) := by
  have term (a) : chainWeight e D (n+1+(n+1)) (wedgePair q J (f.e a) (f.e a)) :=
    insert_weight H (hn (h _)) (insert_weight H (hn (g _ (h _))) WallClass.empty_weight)
  intro r hr
  have t : pushChain (D.linear e r) 2 (bivector f q J) =
      r^(n+1+(n+1)) • bivector f q J := by
    unfold bivector
    rw [map_sum,Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => ContinuousLinearMap.ext (term a r hr)
  exact DFunLike.congr_fun t

end QINilpotent.PaperII.LastClass
