module

public import QINilpotent.PaperII.Loss.Difference

/-! The linear term in a row is precisely the restriction
of the matching parameter. All terms of degree at least two are
unchanged when we discard parameters at or above this height. -/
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

noncomputable def System.read (d : System G T W) (j : W) (x : V) :
    (V →L[ℝ] V) →ₗ[ℝ] V :=
  (d.row j).starProjection.toLinearMap.comp (ContinuousLinearMap.apply ℝ V x).toLinearMap

theorem System.other (d : System G T W) (v : d.Parameters) (a b : d.indices)
    (n : b ≠ a) (m : x ∈ d.row 0) : d.read a.val x (v b).val = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).mpr
    (d.orthogonal (fun e => n (Subtype.ext e)) (d.first_row (d.part_le _ (v b).property) m))

theorem System.linear (d : System G T W) (v : d.Parameters) (a : d.indices)
    (m : x ∈ d.row 0) : d.read a.val x (d.total v) = (v a).val x := by
  rw [total,portion_apply,map_sum,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
    (fun b _ n => d.other v a b n m)]
  exact Submodule.starProjection_eq_self_iff.mpr (d.first_row (d.part_le _ (v a).property) m)

theorem System.omits (d : System G T W) (v : d.Parameters) (a : d.indices)
    (m : x ∈ d.row 0) : d.read a.val x (d.below (d.height a.val) v) = 0 := by
  rw [below,portion_apply,map_sum]
  refine Finset.sum_eq_zero fun b h => d.other v a b ?_ m
  rintro rfl
  exact lt_irrefl _ (Finset.mem_filter.mp h).2

theorem System.nonlinear (d : System G T W) (v : d.Parameters) (a : d.indices)
    (m : x ∈ d.row 0) (k : ℕ) (n : k ≠ 1) :
    d.read a.val x (d.total v ^ k) = d.read a.val x (d.below (d.height a.val) v ^ k) := by
  match k with
  | 0 => rw [pow_zero,pow_zero]
  | 1 => exact (n rfl).elim
  | k+2 =>
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (d.exclude (p := (d.height a.val < ·)) (lt_irrefl _) (d.difference v _ m k))

end QINilpotent.PaperII.Loss
