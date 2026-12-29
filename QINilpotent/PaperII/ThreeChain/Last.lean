module

public import QINilpotent.PaperII.ThreeChain.Test

/-! Selecting the last non-zero bracket without any representation-theoretic multiplicity argument. -/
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

theorem last_column (a : d.column x l ≠ 0) :
    ∃ m, l ≤ m ∧ m < c ∧ d.column x m ≠ 0 ∧ d.column x (m+1) = 0 := by
  classical
  let S := (Finset.range c).filter (fun j => d.column x j ≠ 0)
  have f : l ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_not_ge fun b => a (d.column_above b)),a⟩
  have ne : S.Nonempty := ⟨l,f⟩
  let m := S.max' ne
  have p := Finset.mem_filter.mp (S.max'_mem ne)
  refine ⟨m,S.le_max' l f,Finset.mem_range.mp p.1,p.2,?_⟩
  by_contra v
  have s : m+1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_not_ge fun b => v (d.column_above b)),v⟩
  exact Nat.not_succ_le_self m (S.le_max' _ s)

include h in
theorem last_test [FiniteDimensional ℝ U] (p : 2 ≤ m)
    (last : d.column x m ≠ 0) (r : d.column x (m+1) = 0)
    (t : 2 < m * μ (coroot α) ∨ (c = 3 ∧ m = 2 ∧ μ (coroot α) = 1)) :
    positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  apply d.chain_test h last r
  simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.add_eq_right] using t

include h in
theorem longer [FiniteDimensional ℝ U] (p : 2 ≤ l)
    (a : d.column x l ≠ 0) (t : 2 < l * μ (coroot α)) :
    positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨m,b,_,v,w⟩ := d.last_column a
  have e : 0 < μ (coroot α) :=
    pos_of_mul_pos_right (lt_trans (by norm_num) t) (Nat.cast_nonneg _)
  exact d.last_test h (p.trans b) v w (.inl
    (lt_of_lt_of_le t (mul_le_mul_of_nonneg_right (by exact_mod_cast b) e.le)))

end Data

end QINilpotent.PaperII.RankOne
