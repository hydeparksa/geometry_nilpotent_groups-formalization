module

public import QINilpotent.PaperII.FaceWedge.Seed

/-! For a strictly dominant cut one may append a neutral horizontal vector. Every raising changes it by a positive vector. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Cut WallClass

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
    {p : Ramp ι} {F₀ : Finset (Option ι → ℤ)}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem horizontal_seed (k : a none = 1) (h : s₀.present a)
    (z : p.score a = 0) (g : ∀ o, 0 < p.height o) :
    ∃ C : Chain L 1, Seed d p a C := by
  obtain ⟨u,v,n⟩ := (Submodule.ne_bot_iff _).mp (s₀.active_iff.mp h.2)
  obtain ⟨x,rfl⟩ : u ∈ i.range := stratum_restrict e i d.face 0
    (s₀.mem (by simpa using k : a none = ((0:ℕ):ℤ)+1) v)
  have f : i x ∈ d.zeroBand p := by
    refine ⟨s₀.in_leaf h.1 v,?_⟩
    simpa [z] using s₀.cut_scalar p h.1 v
  refine ⟨insertAt 0 (i x) (WallClass.empty L),⟨?_,?_⟩,horizontal_live H _
    (show x ≠ 0 from fun e => n (e ▸ map_zero i)),?_,?_,?_⟩
  · exact insert_mem f (empty_cycle H _).1
  · exact boundary_zero _ _
  · intro r hr
    rw [push_insert,WallClass.empty_fixed,s₀.graded_scalar h.1 v hr,insert_scale]
  · intro Z
    rw [push_insert,WallClass.empty_fixed,s₀.torus_scalar h.1 v,insert_scale]
  intro o t b
  rw [push_insert,WallClass.empty_fixed]
  exact saturated b (s₀.raising_difference h.1 v (o := o) (by have := g o; omega) t)

end Spectrum

end QINilpotent.PaperII.Higher
