module

public import QINilpotent.PaperII.LastClass.Bivector

/-! The area form made from a covector and its pullback by the quarter-turn detects the bivector. -/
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

omit [FiniteDimensional ℝ W] in
theorem evaluate (sq : ∀ x, J (J (q x)) = -q x) (ξ : L →L[ℝ] ℝ) (x : W) :
    wedgePair q J x x (Relation.area ξ (ξ.comp J)) =
      -(ξ (q x))^2 - (ξ (J (q x)))^2 := by
  change Relation.area ξ (ξ.comp J) (Matrix.vecCons (q x) (Matrix.vecCons (J (q x)) Fin.elim0)) = _
  rw [Relation.area_apply]
  change ξ (q x) * ξ (J (J (q x))) - ξ (J (q x)) * ξ (J (q x)) = _
  rw [sq,map_neg]
  ring

theorem nonzero (f : Rotations.Frame W) (sq : ∀ x, J (J (q x)) = -q x)
    (live : ∃ x, q x ≠ 0) : bivector f q J ≠ 0 := by
  intro e
  have vanish (a) : q (f.e a) = 0 := by
    apply form_sep
    intro ξ
    have t := DFunLike.congr_fun e (Relation.area ξ (ξ.comp J))
    simp only [bivector,sum_apply,evaluate sq] at t
    change ∑ j, (-(ξ (q (f.e j)))^2 - (ξ (J (q (f.e j))))^2) = 0 at t
    have z := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ =>
      sub_nonpos.mpr ((neg_nonpos.mpr (sq_nonneg _)).trans (sq_nonneg _)))).mp t a
        (Finset.mem_univ _)
    rw [map_zero]
    nlinarith [sq_nonneg (ξ (J (q (f.e a))))]
  obtain ⟨x,n⟩ := live
  apply n
  rw [← f.total x,map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul,vanish,smul_zero]

end QINilpotent.PaperII.LastClass
