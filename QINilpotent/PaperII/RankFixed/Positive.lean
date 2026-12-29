module

public import QINilpotent.PaperII.RankFixed.Ends

/-! A positive fixed line forces a non-zero coefficient at some positive multiple of its bidegree. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering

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

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
variable [FiniteDimensional ℝ U]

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

end Data

end QINilpotent.PaperII.RankOne
