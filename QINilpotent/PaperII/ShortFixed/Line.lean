module

public import QINilpotent.PaperII.ShortFixed.Difference
public import QINilpotent.PaperII.ShortFixed.Support

/-! The complementary series starts at one, yet its support in ordinary degree is finite. A positive fixed line forces a non-zero difference along the ray through that line. -/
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

variable [FiniteDimensional ℝ U]

namespace Parameters
variable (d : Parameters (fullGroup H.horizontal) Y α U)

theorem unsupported (p : j < n ∨ n*(c+1) < j) : alternating (d.inserted u j t n) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  rw [inserted,d.support p,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]

theorem large (p : finrank ℝ L * (c+1) < j) :
    d.trunc u j t (finrank ℝ L) = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  have a : n ≤ finrank ℝ L := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  rw [d.unsupported (.inr (lt_of_le_of_lt (Nat.mul_le_mul_right _ a) p)),mul_zero]

theorem one : alternating (d.cells 0 0 0) = 1 := by
  unfold alternating
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · rw [d.origin_rank,Nat.cast_one,pow_zero,one_mul]
  intro k _ h
  rw [d.zero_only h,finrank_bot,Nat.cast_zero,mul_zero]


theorem initial (a : Pairing H Y α l θ u ξ) :
    d.trunc u 0 0 (finrank ℝ L) = 1 := by
  unfold trunc
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · rw [← d.at_zero a,d.one,pow_zero,one_mul]
  intro n _ h
  rw [d.unsupported (.inl (Nat.pos_of_ne_zero h)),mul_zero]


include d in
theorem line_test (g : Generated (fullGroup H.horizontal) Y μ) (a : Line H Y α l θ u)
    (p : 0 < θ) (q : 0 < l) : positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨ξ,b⟩ := d.pairing a
  by_contra v
  have eq (m : ℕ) : d.trunc u (l*m) (θ*m) (finrank ℝ L) = 1 := by
    induction m with
    | zero => rw [Nat.cast_zero,mul_zero,mul_zero,d.initial b]
    | succ m ih =>
      have z : d.coefficient (l + l*m) (θ + θ*m) = 0 := by
        by_contra nz
        exact v (d.euler g (by positivity) (by positivity) nz)
      rw [d.difference b,sub_eq_zero,ih] at z
      rw [Nat.mul_succ,Nat.cast_succ,mul_add,mul_one,add_comm (l*m),add_comm (θ*m),z]
  let m := finrank ℝ L * (c+1) + 1
  have t : finrank ℝ L * (c+1) < l*m :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left m q)
  exact zero_ne_one ((d.large (u := u) (t := θ*m) t).symm.trans (eq m))


end Parameters

end QINilpotent.PaperII.Short
