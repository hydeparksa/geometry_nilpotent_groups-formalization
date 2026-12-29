module

public import QINilpotent.PaperII.LastLowering.Nonzero

/-! A concrete bivector attached to a complex structure, with its transformation rule. -/
@[expose] public section
namespace QINilpotent.PaperII.LastClass
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume WallClass LastCut LastLowering

variable {L W : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {J A : L →L[ℝ] L} {R : Module.End ℝ W}
    {q : W →ₗ[ℝ] L} {r : ℝ} {f : Rotations.Frame W}

noncomputable def wedgePair (q : W →ₗ[ℝ] L) (J : L →L[ℝ] L) :
    W →ₗ[ℝ] W →ₗ[ℝ] Chain L 2 where
  toFun x := {
    toFun := fun y => insertAt 1 (q x) (insertAt 0 (J (q y)) (WallClass.empty L))
    map_add' := by intro y z; rw [map_add,map_add,insert_add,map_add]
    map_smul' := by intro t y; rw [map_smul,map_smul,insert_scale,map_smul]; rfl }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.add_apply]
    dsimp
    rw [map_add,insert_add]
  map_smul' t x := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.smul_apply]
    dsimp
    rw [map_smul,insert_scale]

noncomputable def bivector (f : Rotations.Frame W) (q : W →ₗ[ℝ] L) (J : L →L[ℝ] L) :
    Chain L 2 := ∑ a, wedgePair q J (f.e a) (f.e a)

theorem transform (h : f.Orthogonal R) (k : ∀ x, A (q x) = q (R x))
    (g : ∀ x, A (J (q x)) = r • J (A (q x))) :
    pushChain A _ (bivector f q J) = r • bivector f q J := by
  unfold bivector
  have t := contraction (E := Chain L 2) h (wedgePair q J)
  rw [map_sum,← t,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change pushChain A _ (insertAt 1 (q (f.e a)) (insertAt 0 (J (q (f.e a))) (WallClass.empty L))) = _
  rw [push_insert,push_insert,WallClass.empty_fixed,g,k,insert_scale,map_smul]
  rfl

end QINilpotent.PaperII.LastClass
