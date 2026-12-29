module

public import QINilpotent.PaperII.Loss.Linear

/-! The triangular formula short:tri in a single coordinate.
The lower-power remainder is the corresponding row of a
truncated exponential. -/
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

theorem System.short_tri (d : System G T W) (v : d.Parameters) (a : d.indices)
    (m : x ∈ d.row 0) : (d.row a.val).starProjection (exp (d.total v) x) =
      (v a).val x + (d.row a.val).starProjection (exp (d.below (d.height a.val) v) x) := by
  let L := d.read a.val x
  change L (exp (d.total v)) = (v a).val x + L (exp (d.below (d.height a.val) v))
  obtain ⟨n,h,q⟩ := d.series
  rw [← sub_eq_iff_eq_add,q (d.total v) (d.portion_mem Finset.univ v),
    q (d.below (d.height a.val) v) (d.portion_mem _ v),
    map_sum,map_sum,← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem 1
      (Finset.mem_range.mpr (by omega))]
  · rw [Nat.factorial_one,Nat.cast_one,inv_one,one_smul,one_smul,pow_one,pow_one]
    rw [show L (d.total v) = _ from d.linear v a m,
      show L (d.below (d.height a.val) v) = 0 from d.omits v a m,sub_zero]
  intro k _ u
  rw [map_smul,map_smul,show L (d.total v ^ k) = _ from d.nonlinear v a m k u,sub_self]

theorem System.below_eq (d : System G T W) {v w : d.Parameters} {r : ℝ}
    (h : ∀ a : d.indices, d.height a.val < r → v a = w a) : d.below r v = d.below r w := by
  rw [below,portion_apply,portion_apply]
  exact Finset.sum_congr rfl fun a m => congrArg Subtype.val (h a (Finset.mem_filter.mp m).2)

theorem System.recover (d : System G T W) {v w : d.Parameters} (a : d.indices)
    (lower : ∀ b : d.indices, d.height b.val < d.height a.val → v b = w b)
    (row : ∀ x ∈ d.row 0, (d.row a.val).starProjection (exp (d.total v) x) =
      (d.row a.val).starProjection (exp (d.total w) x)) : v a = w a := by
  refine Subtype.ext (d.restrict_injective (v a).property (w a).property fun x m => ?_)
  have t := row x m
  rw [d.short_tri v a m,d.short_tri w a m,d.below_eq lower,add_left_inj] at t
  exact t

end QINilpotent.PaperII.Loss
