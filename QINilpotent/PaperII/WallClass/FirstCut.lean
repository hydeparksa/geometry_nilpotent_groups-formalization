module

public import QINilpotent.PaperII.WallClass.Square
public import QINilpotent.PaperII.WallClass.Horizontal

/-! Paper II §12, mult:simple. The first cut settles every odd volume and every trivial character. -/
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

theorem odd_test (d : ActivePair (fullGroup H.horizontal) Y μ α)
    (s : Setting H Y μ α 2) (b : Volume H μ α 2) (odd : Odd b.degree) :
    positiveTest H (fullGroup H.horizontal) := by
  rcases dichotomy d s with t|t
  · obtain ⟨v,hv,nv,f⟩ := square_vector d
    exact horizontal_test d s b odd hv nv (fun X m => by rw [t X m,one_smul,f X m])
  obtain ⟨x,hx,nx⟩ := mem_weights.mp d.highest.occurs
  obtain ⟨Z,hZ,nZ⟩ := mem_adjointWeights.mp d.long.2
  have act := d.toPair.long_active d.toGenerated d.active_root
  have nz := d.move d.highest act hZ nZ hx nx
  have h : Z x ∈ hSpace T (μ - (2:ℝ) • α) := by
    rw [two_smul,sub_eq_add_neg]
    exact root_shift hZ hx
  refine horizontal_test d s b odd h nz ?_
  intro X m
  rw [← rot_apply m.normal.orthogonal,t.2 X m Z hZ,m.top x hx,smul_apply]

structure EvenCut (H : Stratified e D i c) (Y : T) (μ α : T →ₗ[ℝ] ℝ)
    (b : Volume H μ α 2) : Prop extends ActivePair (fullGroup H.horizontal) Y μ α where
  setting : Setting H Y μ α 2
  even : Even b.degree
  long_line : multiplicity (fullGroup H.horizontal) (α+α) = 1

theorem first_cut (d : ActivePair (fullGroup H.horizontal) Y μ α)
    (a : α ∈ nodes (fullGroup H.horizontal) Y) (b : Volume H μ α 2) :
    positiveTest H (fullGroup H.horizontal) ∨ EvenCut H Y μ α b := by
  have s : Setting H Y μ α 2 := ⟨d.toGenerated,a,by norm_num,by linarith [d.four]⟩
  rcases Nat.even_or_odd b.degree with e|e
  · rcases dichotomy d s with t|t
    · exact .inl (unit_test d s (by norm_num) b e t)
    exact .inr ⟨d,s,e,t.1⟩
  exact .inl (odd_test d s b e)

end QINilpotent.PaperII.WallClass
