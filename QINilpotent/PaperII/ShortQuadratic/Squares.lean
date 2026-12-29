module

public import QINilpotent.PaperII.ShortQuadratic.Positive

/-! The sum of squares is based-invariant. Its total response is an endomorphism of the simple lowering space. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul RankOne WallVolume WallSpectrum

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Quadratic


variable (d : Parameters M D α U)

noncomputable def letter (j : Fin (finrank ℝ (rootSpace M T (-α)))) : V →L[ℝ] V :=
  ((parameterFrame M d.ne).e j).val

theorem member (j) : letter d j ∈ rootSpace M T (-α) := ((parameterFrame M d.ne).e j).property

noncomputable def squares (x : V) := ∑ j, letter d j (letter d j x)

theorem weight (p : Summit M D μ x) : squares d x ∈ hSpace T (μ - (2:ℝ) • α) := by
  apply Submodule.sum_mem
  intro j _
  rw [two_smul,← sub_sub,sub_eq_add_neg,sub_eq_add_neg]
  exact root_shift (member d j) (root_shift (member d j) p.top)

theorem fixed (p : Summit M D μ x) (m : Based M D μ α A) : A (squares d x) = squares d x := by
  rw [squares,map_sum]
  have h := WallClass.contraction (rootAction_orthogonal d.closed m.normal m.root d.ne)
    (WallClass.twice M α x)
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ => ?_
  change A (letter d j (letter d j x)) = rot A (letter d j) (rot A (letter d j) x)
  rw [← rot_apply m.normal.orthogonal,← rot_apply m.normal.orthogonal,m.top x p.top]

noncomputable def total (μ : T →ₗ[ℝ] ℝ) : Module.End ℝ (rootSpace M T (-α)) :=
  (∑ j, response μ α (letter d j)).restrict fun _ u => by
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun j _ => response_mem d.toChamber d.ne u (member d j)

theorem total_apply (μ : T →ₗ[ℝ] ℝ) (X : rootSpace M T (-α)) :
    (total d μ X).val = ∑ j, response μ α (letter d j) X.val :=
  LinearMap.sum_apply _ _ _

theorem raise (p : Summit M D μ x) (X : rootSpace M T (-α)) :
    (X.val†) (squares d x) = (total d μ X).val x := by
  rw [squares,map_sum,total_apply]
  have h (j) := raise_square p d.pos X.property (member d j)
  simp_rw [h]
  exact (map_sum (ContinuousLinearMap.apply ℝ V x)
    (fun j => response μ α (letter d j) X.val) Finset.univ).symm

end Quadratic

end QINilpotent.PaperII.Short
