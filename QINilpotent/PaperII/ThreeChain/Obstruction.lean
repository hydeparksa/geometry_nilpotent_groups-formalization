module

public import QINilpotent.PaperII.ThreeChain.Compact

/-! Jacobi identifies the possible obstruction to closedness with the bracket of a fixed vector in even degree. -/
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

theorem bracket_degree (b : OrthonormalBasis I ℝ U) (x : V) (m n : ℕ) :
    bracketSum e b (d.column x m) (d.column x n) ∈ stratum e i (m+n+1) :=
  Submodule.sum_mem _ fun _ _ => H.ad_mem (d.column_degree _ _) (d.column_degree _ _)

include h in
theorem bracket_axis (b : OrthonormalBasis I ℝ U) (m n : ℕ) :
    bracketSum e b (d.column x m) (d.column x n) ∈ eig (axis H α)
      (((m:ℝ)+1) * μ (coroot α) - 2 + (((n:ℝ)+1) * μ (coroot α) - 2)) := by
  obtain ⟨_,a⟩ := d.axis_realised
  exact Submodule.sum_mem _ fun _ _ => ad_eig a (d.column_axis h _ _) (d.column_axis h _ _)

theorem obstruction (b : OrthonormalBasis I ℝ U) (r : d.column x (n+3) = 0) :
    e.ad (i x) (bracketSum e b (d.column x n) (d.column x (n+2))) =
      bracketSum e b (d.column x (n+1)) (d.column x (n+2)) := by
  rw [bracketSum,map_sum,bracketSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ExpChart.ad_leibniz H.smooth,← d.column_step,← d.column_step,r,LinearMap.zero_apply,
    map_zero,add_zero]

include h in
theorem obstruction_test [FiniteDimensional ℝ U] (b : OrthonormalBasis I ℝ U)
    (r : d.column x (n+3) = 0) (p : 2 < ((n:ℝ)+2) * μ (coroot α))
    (nz : bracketSum e b (d.column x (n+1)) (d.column x (n+2)) ≠ 0) :
    positiveTest H (fullGroup H.horizontal) := by
  have v : bracketSum e b (d.column x n) (d.column x (n+2)) ≠ 0 := by
    intro a
    apply nz
    rw [← d.obstruction b r,a,map_zero]
  have even : Even (n+(n+2)+1+1) := ⟨n+2,by omega⟩
  apply d.fixed_test h even (d.bracket_degree b x n (n+2)) v
    (mem_eig.mp (d.bracket_axis h b n (n+2))) _ (fun _ a => d.bracket_based h a b _ _)
  push_cast
  linarith

end Data

end QINilpotent.PaperII.RankOne
