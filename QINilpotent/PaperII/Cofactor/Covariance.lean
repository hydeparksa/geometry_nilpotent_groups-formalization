module

public import QINilpotent.PaperII.Cofactor.Intrinsic

/-! The adjugate commutes with every invertible symmetry of its
argument. In particular it respects the grading, even at a point of
singular differentiation. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {n : ℕ}
    [FiniteDimensional ℝ L]

theorem adjugate_matrix (u : Basis (Fin (n+1)) ℝ L) (A : L →L[ℝ] L) (Y : L) :
    ⇑(u.repr (adjugate A Y)) =
      (LinearMap.toMatrix u u A.toLinearMap).adjugate.mulVec (u.repr Y) := by
  rw [adjugate_eq u,cofactor_adjugate]

theorem adjugate_smul (A : L →L[ℝ] L) (r : ℝ) (Y : L) :
    adjugate A (r • Y) = r • adjugate A Y := by
  nontriviality L
  let u := finBasisOfFinrankEq ℝ L (Nat.sub_add_cancel
    (finrank_pos_iff.mpr ‹Nontrivial L›)).symm
  apply u.repr.injective
  apply DFunLike.coe_injective
  rw [map_smul u.repr,adjugate_matrix,map_smul u.repr,FunLike.coe_smul,FunLike.coe_smul,
    adjugate_matrix,Matrix.mulVec_smul]

theorem adjugate_comp (A B : L →L[ℝ] L) (Y : L) :
    adjugate (A.comp B) Y = adjugate B (adjugate A Y) := by
  nontriviality L
  let u := finBasisOfFinrankEq ℝ L (Nat.sub_add_cancel
    (finrank_pos_iff.mpr ‹Nontrivial L›)).symm
  apply u.repr.injective
  apply DFunLike.coe_injective
  rw [adjugate_matrix,adjugate_matrix,adjugate_matrix,Matrix.mulVec_mulVec,
    ← Matrix.adjugate_mul_distrib,← LinearMap.toMatrix_comp]
  rfl

theorem adjugate_commute {A T : L →L[ℝ] L} (ht : T.det ≠ 0)
    (h : ∀ X, A (T X) = T (A X)) (Y : L) :
    T (adjugate A Y) = adjugate A (T Y) := by
  have eq : A.comp T = T.comp A := ContinuousLinearMap.ext h
  have rel := congrArg T (congrArg (fun B => adjugate B (T Y)) eq)
  simp only [adjugate_comp,mul_adjugate,adjugate_mul,adjugate_smul,map_smul] at rel
  exact smul_right_injective L ht rel.symm

end QINilpotent.PaperII.Forms
