module

public import QINilpotent.PaperII.WallClass.Unit
public import QINilpotent.PaperII.Relation.Horizontal

/-! Loss two in the horizontal layer gives a neutral cycle. A horizontal closed covector detects its class. -/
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

theorem horizontal_live (H : Stratified e D i c) (N : Submodule ℝ L) (hx : x ≠ 0) :
    insertAt 0 (i x) (empty L) ∉ boundsOn H N 1 := by
  rintro ⟨C,_,eq⟩
  apply hx
  apply form_sep
  intro ξ
  have t := DFunLike.congr_fun eq (Relation.cov (Relation.hor H ξ))
  rw [boundary_apply,show ce e (Relation.cov (Relation.hor H ξ)) = 0 from
    Relation.hor_closed H ξ,map_zero] at t
  change 0 = ξ (H.first (i x)) at t
  rwa [H.first_incl,eq_comm,← map_zero ξ] at t

theorem horizontal_test (d : ActivePair (fullGroup H.horizontal) Y μ α)
    (s : Setting H Y μ α 2) (b : Volume H μ α 2) (odd : Odd b.degree)
    (h : x ∈ hSpace T (μ - (2:ℝ) • α)) (nx : x ≠ 0)
    (fix : ∀ X, ∀ m : Based (fullGroup H.horizontal) Y μ α X, X x = m.orient s • x) :
    positiveTest H (fullGroup H.horizontal) := by
  have hN : i x ∈ zeroPart H μ α 2 := by
    rw [neutral_span s]
    exact Submodule.subset_span ⟨0,2,.first (by simpa using h),show amount 2 0 2 = 0 by
      norm_num [amount]⟩
  have cycle : insertAt 0 (i x) (empty L) ∈ cyclesOn H (zeroPart H μ α 2) 1 :=
    ⟨insert_mem hN (empty_cycle H _).1, boundary_zero _ _⟩
  refine b.suffices_class d s (by norm_num) cycle (horizontal_live H _ nx)
    (insert_weight H (mem_first_stratum e i _) empty_weight) (k := 2)
    (by norm_num) (odd.add_odd odd_one) ?_
  intro X m
  rw [push_insert,empty_fixed,m.first,fix X m,map_smul i,insert_scale]

end QINilpotent.PaperII.WallClass
