module

public import QINilpotent.PaperII.LastLowering.Descent

/-! Repeating the unit lowering reaches the final loss before the cut. -/
@[expose] public section
namespace QINilpotent.PaperII.LastLowering
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume WallClass LastCut
open scoped Submodule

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

theorem reach_last (m : Model H W) (d : ActivePair (fullGroup H.horizontal) Y μ α)
    (w : WallWord e i μ α n k u) (p : 0 < amount 2 n k) (v : u ≠ 0) :
    ∃ y, WallWord e i μ α n (2*n+1) y ∧ y ≠ 0 := by
  obtain ⟨X,a⟩ := unit_exists d.short
  suffices ∀ j, k ≤ j → j ≤ 2*n+1 → ∃ y, WallWord e i μ α n j y ∧ y ≠ 0 from
    this _ (first_iff.mp p) le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => ⟨_,w,v⟩
  | succ j _ ih =>
    intro h
    obtain ⟨y,hy,ny⟩ := ih (by omega)
    have ne := m.lower_ne d a hy (first_iff.mpr (by omega)) ny
    by_contra! allzero
    have low : Submodule.span ℝ {z | WallWord e i μ α n (j+1) z} ≤ ⊥ :=
      Submodule.span_le.mpr fun z hz => allzero z hz
    exact ne (low (m.lower_mem a.1 hy))

theorem neutral_nonzero (d : Last H Y μ α b n) :
    ∃ y ∈ zeroPart H μ α (cut n), y ≠ 0 := by
  obtain ⟨W,ng,ip,fd,⟨m⟩⟩ := model_exists d.polar
  obtain ⟨k,u,w,p,v⟩ := d.hit
  obtain ⟨y,hy,ny⟩ := reach_last m d.toActivePair w p v
  rw [d.neutral]
  exact ⟨y,Submodule.subset_span hy,ny⟩

end QINilpotent.PaperII.LastLowering
