module

public import QINilpotent.PaperII.ShortCells.Boundary

/-! Homogeneous tuples span, so the common Carnot degree condition holds for every tuple. The kernel of the quotient map detects exact maps. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open RankOne.Data (label)

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n}
    {m l : ℕ} {ξ : L →L[ℝ] ℝ}
    {f : Alt U (Chain L n) k} {g : Alt U (Chain L (n+1)) k}

namespace Parameters
variable (d : Parameters (fullGroup H.horizontal) Y α U)

variable [FiniteDimensional ℝ U]

theorem cycle_at (h : g ∈ d.closedMaps j t n k) (v : Fin k → U) :
    g v ∈ cycles e D n j := by
  refine ⟨(cycle_iff H).mpr ?_,graded_iff.mp (d.on_bands (g := g) (P := grade e D j (n+1)) (fun l z a => (h.1.1 l z a).1) v)⟩
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp h.2) v

omit [FiniteDimensional ℝ U] in
theorem closed_of (h : g ∈ d.cells j t (n+1) k) (z : ∀ v, Cycle e (g v)) :
    g ∈ d.closedMaps j t n k :=
  ⟨h,LinearMap.mem_ker.mpr (AlternatingMap.ext fun v => (cycle_iff H).mp (z v))⟩

omit [FiniteDimensional ℝ U] in
theorem exact_closed : d.exactMaps j t (n+1) k ≤ d.closedMaps j t n k := by
  rintro _ ⟨g,hg,rfl⟩
  exact d.closed_of (d.boundary hg) fun v => boundary_cycle H (g v)

omit [FiniteDimensional ℝ W] in
theorem exact_ker (P : Chain L (n+1) →ₗ[ℝ] W)
    (b : ∀ C ∈ cycles e D n j, P C = 0 ↔ C ∈ LinearMap.range (boundaryMap H (n+1))) :
    d.closedMaps j t n k ⊓ LinearMap.ker (LinearMap.compAlternatingMapₗ ℝ P) =
      d.exactMaps j t (n+1) k := by
  apply le_antisymm
  · rintro g ⟨h,m⟩
    exact d.exact_iff.mpr ⟨h.1,fun v =>
      (b _ (d.cycle_at h v)).mp (DFunLike.congr_fun (LinearMap.mem_ker.mp m) v)⟩
  intro g a
  exact ⟨d.exact_closed a,LinearMap.mem_ker.mpr (AlternatingMap.ext fun v =>
    (b _ (d.cycle_at (d.exact_closed a) v)).mpr ((d.exact_iff.mp a).2 v))⟩


end Parameters

end QINilpotent.PaperII.Short
