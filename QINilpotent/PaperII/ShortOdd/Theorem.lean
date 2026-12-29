module

public import QINilpotent.PaperII.ShortOdd.Ends

/-! A single lowering rewrites the remaining corner as an interior entry. Jacobi now forces the top line into the first kernel. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open WallVolume WallSpectrum

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B : L →L[ℝ] L} {n j k : ℕ} {u v : L} {θ t : ℝ}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {a₁ : U} {q : ℕ}

namespace OddString
variable
    (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)
    (oneNode : nodes (fullGroup H.horizontal) Y = {α})
    (p : finrank ℝ U = 1) (a : ‖a₁‖ = 1)
    (w : μ (coroot α) = q) (odd : Odd q)
    (bad : ¬ positiveTest H (fullGroup H.horizontal))
include d h oneNode p a w odd bad

theorem central (large : 3 ≤ q) (j : ℕ) (g : j ≤ q) (k : ℕ) (t : k ≤ q) :
    e.ad (i x) (d.entry x a₁ j k) = 0 := by
  have v := left d h oneNode p a w odd bad
  have r := right d h oneNode p a w odd bad
  have m : e.ad (i x) (d.entry x a₁ 0 q) = 0 := by
    have l := d.entry_lower (v (q-1) (by omega))
    rw [Nat.sub_add_cancel (by omega),zero_add,add_comm] at l
    rw [eq_neg_of_add_eq_zero_left l,map_neg,
      d.entry_jacobi (v 1 (by omega)) (v (q-1) (by omega)),neg_zero]
  rcases g.eq_or_lt with rfl|g
  · rw [d.entry_skew,map_neg]
    rcases Nat.eq_zero_or_pos k with rfl|b
    · rw [m,neg_zero]
    · rw [d.entry_skew,r k t b,neg_zero,map_zero,neg_zero]
  rcases t.eq_or_lt with rfl|t
  · rcases Nat.eq_zero_or_pos j with rfl|b
    · exact m
    · rw [d.entry_skew,r j g.le b,neg_zero,map_zero]
  exact d.entry_jacobi (v j g) (v k t)

end OddString

theorem odd_test (p : Summit (fullGroup H.horizontal) Y μ x)
    (s : nodes (fullGroup H.horizontal) Y = {α})
    (r : Strings.Reduced (fullGroup H.horizontal) α)
    (w : μ (coroot α) = q) (o : Odd q) (f : H.tensor.first = ⊥) :
    positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨d⟩ := reduced_data p.toChamber s r
  have t := d.parameter_pos
  have k := mt (d.mark_even p w) (Nat.not_even_iff_odd.mpr o)
  have l := le_antisymm (Nat.le_of_not_lt k) (Nat.succ_le_of_lt t)
  by_cases z : q = 1
  · exact d.binary_one p l (by simp [w,z]) f
  obtain ⟨u,a⟩ := d.parameter
  by_contra bad
  exact d.entry_detect p l a w f (OddString.central d p s l a w o bad
    (by have := Nat.odd_iff.mp o; omega))

end QINilpotent.PaperII.Short
