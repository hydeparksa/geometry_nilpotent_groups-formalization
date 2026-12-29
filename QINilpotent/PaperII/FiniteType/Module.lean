module

public import QINilpotent.PaperII.FiniteType.Central

/-! Paper II §2, red:module. The finite-dimensionality argument on
the formal module. The zero-character test passes to the quotient by
the last layer, so induction can be applied directly to this quotient. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {ι M : Type*} [Finite ι] [AddCommGroup M] [Module ℂ M]
    {X : ι → End ℂ M} {p : Weights M}

/-- A positively graded, finitely generated module for nilpotent
horizontal operators is finite dimensional if it has no nonzero
character quotient. -/
theorem finite_dimension (n : ℕ) (step : central X n) (gen : generated X)
    (hx : ∀ i, p.raises 1 (X i)) (test : onlyZero X) : FiniteDimensional ℂ M := by
  induction n generalizing M with
  | zero =>
    exact finite_of_scalar_test step.abelian step.abelian gen.finite test.scalar
  | succ n ih =>
    have hy := nested_raises hx (n+1)
    have stable := images_stable step
    have graded := images_graded hy
    have finite := ih step.quotient (gen.quotient stable)
      (Weights.raises_quotient graded stable hx) (test.quotient stable)
    have lift := generated_of_finite_quotient (Nat.succ_pos _) hy
    exact finite_of_scalar_test step step.pair lift.finite (bracket_scalar X n)

/-- In particular, the bound is independent of the vector and the word. -/
theorem finite_type (n : ℕ) (step : central X n) (gen : generated X)
    (hx : ∀ i, p.raises 1 (X i)) (test : onlyZero X) :
    ∃ d, ∀ w : List ι, d ≤ w.length → word X w = 0 := by
  have := finite_dimension n step gen hx test
  exact words_zero hx

end QINilpotent.PaperII.FiniteType
