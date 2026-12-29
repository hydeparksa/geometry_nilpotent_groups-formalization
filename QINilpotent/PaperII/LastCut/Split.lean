module

public import QINilpotent.PaperII.LastCut.Arithmetic

/-! The old positive space is the direct sum of the new positive and neutral spaces. -/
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

namespace Last
variable (d : Last H Y μ α b n)
include d

theorem limit (w : WallWord e i μ α j k u) (h : 0 < amount 2 j k) (p : u ≠ 0) : j ≤ n := by
  by_contra! h'
  exact p (d.above j h' u ⟨w.inside,Cut.in_band h (d.setting.word w)⟩ w.degree)

theorem split :
    positivePart H μ α (cut n) ⊔ zeroPart H μ α (cut n) = positivePart H μ α 2 := by
  rw [positive_span d.next,neutral_span d.next,positive_span d.setting]
  apply le_antisymm
  · apply sup_le
    · refine Submodule.span_le.mpr ?_
      rintro u ⟨j,k,w,h⟩
      exact Submodule.subset_span ⟨j,k,w,back (mem_Ioi.mp h).le⟩
    refine Submodule.span_le.mpr ?_
    rintro u ⟨j,k,w,h⟩
    exact Submodule.subset_span ⟨j,k,w,back (mem_singleton_iff.mp h).ge⟩
  refine Submodule.span_le.mpr ?_
  rintro u ⟨j,k,w,h⟩
  by_cases z : u = 0
  · rw [z]; exact Submodule.zero_mem _
  rcases (forward (d.limit w h z) h).1.eq_or_lt with t|t
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j,k,w,t.symm⟩)
  exact Submodule.mem_sup_left (Submodule.subset_span ⟨j,k,w,t⟩)

theorem neutral :
    zeroPart H μ α (cut n) = Submodule.span ℝ {u | WallWord e i μ α n (2*n+1) u} := by
  rw [neutral_span d.next]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro u ⟨j,k,w,h⟩
    by_cases z : u = 0
    · rw [z]; exact Submodule.zero_mem _
    have p := back (mem_singleton_iff.mp h).ge
    obtain ⟨rfl,rfl⟩ := (forward (d.limit w p z) p).2 h
    exact Submodule.subset_span w
  exact Submodule.span_mono fun u w => ⟨_,_,w,last_zero n⟩

theorem degree : zeroPart H μ α (cut n) ≤ stratum e i n := by
  rw [d.neutral]
  exact Submodule.span_le.mpr fun _ w => WallWord.degree w

theorem abelian (hu : u ∈ zeroPart H μ α (cut n)) (hv : v ∈ zeroPart H μ α (cut n)) :
    e.ad u v = 0 := by
  obtain ⟨a,m⟩ := d.next.realises
  have t := Cut.ad_eig m hu.2 hv.2
  rw [zero_add] at t
  exact d.above _ (by omega) _
    ((le_sup_right.trans d.split.le) ⟨wall_stable H μ α _ hu.1 _ hv.1,t⟩)
    (H.ad_mem (d.degree hu) (d.degree hv))

end Last

end QINilpotent.PaperII.LastCut
