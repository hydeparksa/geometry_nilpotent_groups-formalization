module

public import QINilpotent.PaperII.LastCut.Parity

/-! If the first positive part were horizontal, the second would be the top line, contradicting parity. -/
@[expose] public section
namespace QINilpotent.PaperII.LastCut
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume WallClass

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
    {b : Volume H μ α 2}

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem horizontal_top (w : WallWord e i μ α 0 k u) (h : 0 < amount (cut 0) 0 k) :
    u ∈ Submodule.map i (hSpace T μ) := by
  have e : k = 0 := by
    norm_num [amount,cut,sub_pos] at h
    omega
  subst k
  cases w with
  | first hx => exact ⟨_,by simpa using hx,rfl⟩

theorem Last.pos (d : Last H Y μ α b n) : 0 < n := by
  by_contra! h
  obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
  obtain ⟨a⟩ := volume_exists d.next
  have zero (j) : a.layer j = 0 := by
    by_contra p
    have e := d.above _ (Nat.pos_of_ne_zero p) _ ((le_sup_left.trans d.split.le)
      (a.basis j).property) (a.word j).degree
    exact a.basis.ne_zero j (Subtype.ext e)
  have incl : positivePart H μ α (cut 0) ≤ Submodule.map i (hSpace T μ) := by
    rw [← frame_basis a.basis]
    apply frame_le
    intro j
    have w := a.word j
    have p := a.pos j
    rw [zero j] at w p
    exact horizontal_top w p
  have s := (Submodule.finrank_mono incl).trans (Submodule.finrank_map_le i _)
  rw [a.rank,d.line] at s
  have size := le_antisymm s (a.nonempty d.next)
  have e : a.degree = 1 := by simp [Volume.degree,zero,size]
  have p := d.even_after a
  rw [e] at p
  exact Nat.not_even_one p

theorem Last.strict (d : Last H Y μ α b n) : 1 < cut n := cut_gt d.pos

end QINilpotent.PaperII.LastCut
