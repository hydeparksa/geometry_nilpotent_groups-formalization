module

public import QINilpotent.PaperII.NeutralGroup.Action

/-! First and second variations for an entire frame of root
vectors, along a single neutral one-parameter subgroup. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations
open WallLine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

theorem column_variation {ι : Type*} [Fintype ι] (k : B† = -B)
    (x y : ι → V →L[ℝ] V)
    (m : ∀ s, ∑ i, frob (x i) (turn B (y i) s) ≤ ∑ i, frob (x i) (y i)) :
    ∑ i, frob (x i) (br B (y i)) = 0 ∧
      0 ≤ ∑ i, frob (br B (x i)) (br B (y i)) := by
  let f (s : ℝ) := ∑ i, frob (x i) (turn B (y i) s)
  let g (s : ℝ) := ∑ i, frob (x i) (br B (turn B (y i) s))
  have p (s : ℝ) : f s ≤ f 0 := by simpa only [f,turn_zero] using m s
  have d (s : ℝ) : HasDerivAt f (g s) s :=
    HasDerivAt.fun_sum (A := fun i t => frob (x i) (turn B (y i) t))
      (fun i _ => variation_deriv B (x i) (y i) s)
  have e : HasDerivAt g (∑ i, frob (x i) (br B (br B (y i)))) 0 := by
    apply HasDerivAt.fun_sum (A := fun i t => frob (x i) (br B (turn B (y i) t)))
    intro i _
    have a := turn_deriv B (y i) 0
    rw [turn_zero] at a
    exact ((frob (x i)).comp (br B)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 a
  refine ⟨?_,?_⟩
  · have l : IsLocalMax f 0 := Eventually.of_forall p
    simpa only [g,turn_zero] using l.hasDerivAt_eq_zero (d 0)
  · have t := second_nonpos p d e
    have r (i : ι) : frob (br B (x i)) (br B (y i)) = -frob (x i) (br B (br B (y i))) := by
      rw [frob_br,k,map_neg br,LinearMap.neg_apply,map_neg]
    simpa only [r,Finset.sum_neg_distrib,neg_nonneg] using neg_nonneg.mpr t

end QINilpotent.PaperII.DoubleWall
