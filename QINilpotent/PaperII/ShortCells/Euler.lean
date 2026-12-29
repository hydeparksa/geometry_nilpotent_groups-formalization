module

public import QINilpotent.PaperII.ShortCells.Dimensions
public import QINilpotent.PaperII.ShortCells.Extremes

/-! A non-zero Euler sum in positive Carnot degree and at positive total coroot value detects a growing homology coefficient. -/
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
    {f : Alt U (Chain L n) k} {g : Alt U (Chain L (n+1)) k}

namespace Parameters
variable (d : Parameters (fullGroup H.horizontal) Y α U)
variable [FiniteDimensional ℝ U]
variable (l : Generated (fullGroup H.horizontal) Y μ)
include l

noncomputable def coefficient (j : ℕ) (t : ℝ) :=
  ∑ n ∈ Finset.range (finrank ℝ L + 1), (-1:ℝ)^n * alternating (d.cells j t n)

theorem partial_sum (p : 0 < t) (u : 0 < j) (bad : ¬ positiveTest H (fullGroup H.horizontal))
    (m : ℕ) :
    ∑ n ∈ Finset.range (m+1), (-1:ℝ)^n * alternating (d.cells j t n) =
      (-1:ℝ)^m * alternating (d.exactMaps j t m) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
    rw [show d.cells j t 0 = d.exactMaps j t 0 from funext fun _ =>
      (d.no_zero u).trans (d.bottom u).symm]
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,d.cancellation l m j t p bad,pow_succ]
    ring

theorem euler (p : 0 < t) (u : 0 < j) (a : d.coefficient j t ≠ 0) :
    positiveTest H (fullGroup H.horizontal) := by
  by_contra v
  apply a
  rw [coefficient,d.partial_sum l p u v]
  have z : alternating (d.exactMaps j t (finrank ℝ L)) = 0 := by
    unfold alternating
    apply Finset.sum_eq_zero
    intro k _
    rw [d.top,finrank_bot,Nat.cast_zero,mul_zero]
  rw [z,mul_zero]


end Parameters

end QINilpotent.PaperII.Short
