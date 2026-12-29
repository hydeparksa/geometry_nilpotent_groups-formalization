module

public import QINilpotent.PaperII.WallClass.FirstCut

/-! The largest stratum meeting the first positive part is represented by a non-zero wall word. -/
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

structure Last (H : Stratified e D i c) (Y : T) (μ α : T →ₗ[ℝ] ℝ)
    (b : Volume H μ α 2) (n : ℕ) : Prop extends EvenCut H Y μ α b where
  hit : ∃ k u, WallWord e i μ α n k u ∧ 0 < amount 2 n k ∧ u ≠ 0
  above : ∀ j, n < j → ∀ u ∈ positivePart H μ α 2, u ∈ stratum e i j → u = 0

theorem last_exists (d : EvenCut H Y μ α b) : ∃ n, Last H Y μ α b n := by
  have : Nonempty (Fin b.size) := ⟨⟨0,b.nonempty d.setting⟩⟩
  obtain ⟨a,_,m⟩ := Finset.exists_max_image Finset.univ b.layer Finset.univ_nonempty
  refine ⟨b.layer a,d,⟨_,_,b.word a,b.pos a,?_⟩,?_⟩
  · exact fun h => b.basis.ne_zero a (Subtype.ext h)
  intro j hj u hu h
  have incl : positivePart H μ α 2 ≤ LinearMap.ker (H.layer j) := by
    rw [← frame_basis b.basis]
    exact frame_le fun k => H.layer_zero ((m k (Finset.mem_univ _)).trans_lt hj).ne (b.word k).degree
  exact (H.layer_eq h).symm.trans (incl hu)

noncomputable def cut (n : ℕ) := 2 - 1 / ((n:ℝ)+1)

theorem cut_bounds (n : ℕ) : 1 ≤ cut n ∧ cut n < 2 := by
  have q : 0 < (n:ℝ) + 1 := by positivity
  unfold cut
  constructor
  · have t : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_iff₀ q).mpr (by simp)
    linarith
  exact sub_lt_self _ (by positivity)

theorem cut_gt (h : 0 < n) : 1 < cut n := by
  have p : 0 < (n:ℝ) := by exact_mod_cast h
  have t : 1 / ((n:ℝ)+1) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  unfold cut
  linarith

theorem Last.next (d : Last H Y μ α b n) : Setting H Y μ α (cut n) :=
  ⟨d.toGenerated,d.setting.node,zero_lt_one.trans_le (cut_bounds n).1,
    (cut_bounds n).2.le.trans d.setting.bound⟩

end QINilpotent.PaperII.LastCut
