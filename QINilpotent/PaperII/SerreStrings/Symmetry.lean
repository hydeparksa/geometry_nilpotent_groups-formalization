module

public import QINilpotent.PaperII.SerreStrings.Injective

/-! Opposite points of a locally nilpotent string have equal multiplicities. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {a b : ℤ} {n m : ℕ} {x y : V}
namespace Ladder
variable (s : Ladder K V) [CharZero K]

theorem compare (e : a + b = -s.w) (h : b ≤ a) [FiniteDimensional K (s.P b)] :
    finrank K (s.P a) ≤ finrank K (s.P b) := by
  let n := (a-b).toNat
  have t : a - n = b := by dsimp [n]; omega
  have : FiniteDimensional K (s.P (a - n)) := by rw [t]; infer_instance
  have z := s.dimension_le (a := a) (n := n) (by omega)
  rwa [t] at z

theorem compare_both (e : a + b = -s.w) [FiniteDimensional K (s.P b)] :
    finrank K (s.P a) ≤ finrank K (s.P b) := by
  rcases le_total b a with h|h
  · exact s.compare e h
  have : FiniteDimensional K (s.reverse.P (-b)) := by
    change FiniteDimensional K (s.P (- -b))
    rw [neg_neg]
    infer_instance
  have z := s.reverse.compare (a := -a) (b := -b)
    (by change -a + -b = - -s.w; omega) (by omega)
  change finrank K (s.P (- -a)) ≤ finrank K (s.P (- -b)) at z
  rwa [neg_neg,neg_neg] at z

theorem symmetry (e : a + b = -s.w) [FiniteDimensional K (s.P a)]
    [FiniteDimensional K (s.P b)] :
    finrank K (s.P a) = finrank K (s.P b) :=
  le_antisymm (s.compare_both e) (s.compare_both (by rw [add_comm,e]))

end Ladder

end QINilpotent.PaperII.Serre
