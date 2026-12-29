module

public import QINilpotent.PaperII.ThreeChain.Definition

/-! The two contractions of columns are fixed after removal of the horizontal sign. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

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
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
    {F₁ F₂ F₃ : U →ₗ[ℝ] L} {z₁ z₂ z₃ : L} {ξ η ζ : L →L[ℝ] ℝ}

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)

include h in
theorem three_based (a : Based (fullGroup H.horizontal) Y μ α X)
    (b : OrthonormalBasis I ℝ U) (n m : ℕ) :
    pushChain (extend H X) _ (three b (i x) (d.column x n) (d.column x m)) =
      three b (i x) (d.column x n) (d.column x m) := by
  have t : extend H X (i x) = i x :=
    ((extend_lift H (subset_closure a.full)).first x).trans (congrArg i (a.top x h.top))
  simp only [three,map_sum,triple_push,t,d.column_change h a]
  exact d.trace (F := Chain L 3) a.chamber b ((slots (i x)).comp (d.column x n)) (d.column x m)

include h in
theorem bracket_based (a : Based (fullGroup H.horizontal) Y μ α X)
    (b : OrthonormalBasis I ℝ U) (n m : ℕ) :
    extend H X (bracketSum e b (d.column x n) (d.column x m)) =
      bracketSum e b (d.column x n) (d.column x m) := by
  have t : ∀ u v, extend H X (e.ad u v) = e.ad (extend H X u) (extend H X v) := by
    obtain ⟨a,m,rfl⟩ := a.full
    exact Homology.bracket (extend_realises H m)
  simp only [bracketSum,map_sum,t,d.column_change h a]
  let a' := ((ContinuousLinearMap.coeLM ℝ).comp e.ad.toLinearMap).comp (d.column x n)
  exact d.trace a.chamber b a' (d.column x m)

include h in
theorem three_fixed (b : OrthonormalBasis I ℝ U) (n : ℕ) (u : U) (s : ℝ) :
    pushChain (extend H (flow ((d.lower u)†) s)) _
      (three b (i x) (d.column x (n+1)) (d.column x (n+2))) =
      three b (i x) (d.column x (n+1)) (d.column x (n+2)) := by
  simp only [three,map_sum,triple_push,d.summit_fixed h,d.column_fixed h]

end Data

end QINilpotent.PaperII.RankOne
