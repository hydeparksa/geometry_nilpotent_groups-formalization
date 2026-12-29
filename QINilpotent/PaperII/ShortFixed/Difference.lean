module

public import QINilpotent.PaperII.ShortCells.Euler
public import QINilpotent.PaperII.ShortFixed.Inserted

/-! The Euler coefficient is a difference of complementary sums. The last exterior row vanishes by ordinary dimension. -/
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

noncomputable def trunc (u : L) (j : ℕ) (t : ℝ) (m : ℕ) :=
  ∑ n ∈ Finset.range (m+1), (-1:ℝ)^n * alternating (d.inserted u j t n)

theorem at_zero (a : Pairing H Y α l θ u ξ) :
    alternating (d.cells j t 0) = alternating (d.inserted u j t 0) := by
  unfold alternating
  simp_rw [d.rank_zero a]

theorem at_succ (a : Pairing H Y α l θ u ξ) :
    alternating (d.cells (l+j) (θ+t) (n+1)) =
      alternating (d.inserted u (l+j) (θ+t) (n+1)) + alternating (d.inserted u j t n) := by
  unfold alternating
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [d.rank a,Nat.cast_add,mul_add]

theorem finite_difference (a : Pairing H Y α l θ u ξ) (m : ℕ) :
    ∑ n ∈ Finset.range (m+1), (-1:ℝ)^n * alternating (d.cells (l+j) (θ+t) n) =
    d.trunc u (l+j) (θ+t) m - d.trunc u j t m +
      (-1:ℝ)^m * alternating (d.inserted u j t m) := by
  induction m with
  | zero =>
    simp only [trunc,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
      d.at_zero a,sub_add_cancel]
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,d.at_succ a]
    unfold trunc
    rw [Finset.sum_range_succ _ (m+1),Finset.sum_range_succ _ (m+1),pow_succ]
    ring

theorem difference (a : Pairing H Y α l θ u ξ) :
    d.coefficient (l+j) (θ+t) =
      d.trunc u (l+j) (θ+t) (finrank ℝ L) - d.trunc u j t (finrank ℝ L) := by
  have b : Subsingleton (Chain L (finrank ℝ L+1)) := (Module.finrank_zero_iff (R:=ℝ)).mp (by
    rw [Euler.chain_finrank,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)])
  have z : alternating (d.inserted u j t (finrank ℝ L)) = 0 := by
    unfold alternating
    apply Finset.sum_eq_zero
    intro k _
    have c : d.inserted u j t (finrank ℝ L) k = ⊥ := by
      apply bot_unique
      intro f _
      exact (Submodule.mem_bot ℝ).mpr (AlternatingMap.ext fun _ => b.elim _ _)
    rw [c,finrank_bot,Nat.cast_zero,mul_zero]
  rw [coefficient,d.finite_difference a,z,mul_zero,add_zero]


end Parameters

end QINilpotent.PaperII.Short
