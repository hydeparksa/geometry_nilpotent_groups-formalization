module

public import QINilpotent.PaperII.Loss.Finite

/-! Terms involving an omitted parameter and at least one
further lowering have height strictly above the cut. -/
@[expose] public section
namespace QINilpotent.PaperII.Loss
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
    {W : Type*} [AddCommGroup W] [Module ℝ W] {j l z : W} {π : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W}
variable {d : System G T W}

theorem System.start (d : System G T W) (m : x ∈ d.row 0) : x ∈ d.region (0 ≤ ·) :=
  d.row_le (by rw [map_zero]) m

theorem System.high (d : System G T W) (v : d.Parameters) (r : ℝ) :
    d.total v - d.below r v = d.portion (Finset.univ.filter
      (fun a => ¬ d.height a.val < r)) v := by
  rw [total,below,portion_apply,portion_apply,portion_apply,sub_eq_iff_eq_add',Finset.sum_filter_add_sum_filter_not]

theorem System.positive_power (d : System G T W) (v : d.Parameters)
    (x : V) (k : ℕ) : (d.total v ^ (k+1)) x ∈ d.region (0 < ·) := by
  rw [pow_succ']
  apply d.portion_move v (p := (0 ≤ ·)) (s := Finset.univ)
    (fun a _ _ h => add_pos_of_nonneg_of_pos h (d.positive a.property))
  rw [d.everywhere]
  trivial

theorem System.first_difference (d : System G T W) (v : d.Parameters)
    (r : ℝ) (m : x ∈ d.row 0) : d.total v x - d.below r v x ∈ d.region (r ≤ ·) := by
  change (d.total v - d.below r v) x ∈ _
  rw [d.high]
  exact d.portion_move v (fun _ a t h => le_add_of_nonneg_of_le h
    (not_lt.mp (Finset.mem_filter.mp a).2)) (d.start m)

theorem System.difference (d : System G T W) (v : d.Parameters)
    (r : ℝ) (m : x ∈ d.row 0) (k : ℕ) :
    (d.total v ^ (k+2)) x - (d.below r v ^ (k+2)) x ∈ d.region (r < ·) := by
  have move (n : ℕ)
      (w : (d.total v ^ (n+1)) x - (d.below r v ^ (n+1)) x ∈ d.region (r ≤ ·)) :
      (d.total v ^ (n+2)) x - (d.below r v ^ (n+2)) x ∈ d.region (r < ·) := by
    have e : (d.total v - d.below r v) ((d.total v ^ (n+1)) x) ∈ d.region (r < ·) := by
      rw [d.high]
      exact d.portion_move v (fun _ a _ h => lt_add_of_pos_of_le h
        (not_lt.mp (Finset.mem_filter.mp a).2)) (d.positive_power v x n)
    have t : d.below r v ((d.total v ^ (n+1)) x - (d.below r v ^ (n+1)) x) ∈
        d.region (r < ·) :=
      d.portion_move v (fun a _ _ h => lt_add_of_le_of_pos h (d.positive a.property)) w
    rw [map_sub] at t
    rw [pow_succ',pow_succ' (d.below r v)]
    change d.total v ((d.total v ^ (n+1)) x) - d.below r v ((d.total v ^ (n+1)) x) ∈ _ at e
    have q := (d.region (r < ·)).add_mem e t
    rw [sub_add_sub_cancel] at q
    exact q
  induction k with
  | zero => exact move 0 (by simpa using d.first_difference v r m)
  | succ k ih =>
    refine move (k+1) ?_
    have l : d.region (r < ·) ≤ d.region (r ≤ ·) :=
      iSup_le fun j => d.row_le (show r ≤ d.height j.val from LT.lt.le j.property)
    exact l ih

end QINilpotent.PaperII.Loss
