module

public import QINilpotent.PaperII.Forms.Adjugate

/-! A basis-free adjugate, with both multiplication identities in
every dimension. In dimension zero there is only one possible value. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {n : ℕ}
    [FiniteDimensional ℝ L]

noncomputable def adjugate (A : L →L[ℝ] L) (Y : L) : L :=
  if h : 0 < finrank ℝ L then
    cofactor (finBasisOfFinrankEq ℝ L (Nat.sub_add_cancel h).symm) A Y
  else 0

theorem adjugate_eq (u : Basis (Fin (n+1)) ℝ L) (A : L →L[ℝ] L) (Y : L) :
    adjugate A Y = cofactor u A Y := by
  have hn : finrank ℝ L = n+1 := (finrank_eq_card_basis u).trans (Fintype.card_fin _)
  have h : 0 < finrank ℝ L := by omega
  rw [adjugate,dite_eq_left h]
  have e : finrank ℝ L - 1 = n := by omega
  subst n
  exact cofactor_independent _ _ _ _

theorem mul_adjugate (A : L →L[ℝ] L) (Y : L) : A (adjugate A Y) = A.det • Y := by
  nontriviality L
  rw [adjugate,dite_eq_left (finrank_pos_iff.mpr ‹Nontrivial L›),mul_cofactor]

theorem adjugate_mul (A : L →L[ℝ] L) (Y : L) : adjugate A (A Y) = A.det • Y := by
  nontriviality L
  rw [adjugate,dite_eq_left (finrank_pos_iff.mpr ‹Nontrivial L›),cofactor_mul]

theorem adjugate_continuous (Y : L) : Continuous (fun A : L →L[ℝ] L => adjugate A Y) := by
  by_cases h : 0 < finrank ℝ L
  · simp only [adjugate,dite_eq_left h]
    exact cofactor_continuous _ _
  · simp only [adjugate,dite_eq_right h]
    exact continuous_const

end QINilpotent.PaperII.Forms
