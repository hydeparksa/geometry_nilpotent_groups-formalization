module

public import QINilpotent.PaperII.ShortExterior.Exact

/-! The alternating rank detects an invariant simultaneous highest vector among the coefficient values. -/
@[expose] public section
namespace QINilpotent.PaperII.Short.Exterior
open Module Koszul
open scoped RealInnerProductSpace
variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}
    {C : U →ₗ[ℝ] Module.End ℝ U} {A B : Module.End ℝ U}

variable {J : Type*} [Fintype J] {K : J → Module.End ℝ U} {M : J → Module.End ℝ W}
    {E : I → Module.End ℝ W} {f : Alt U W k} {r : I → ℕ}


variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    {S : ∀ k, Submodule ℝ (Alt U W k)}

namespace Test

theorem partial_sum (a : Test b C X R S) (t : Trivial R S) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), (-1:ℝ)^k * (finrank ℝ (S k) : ℝ) =
      (-1:ℝ)^n * (finrank ℝ ((S n).map (d R C n)) : ℝ) := by
  induction n with
  | zero =>
    have e := Euler.rank_restriction (S 0) (d R C 0)
    rw [exact_zero C t,finrank_bot,add_zero] at e
    simp [e]
  | succ n ih =>
    have e := Euler.rank_restriction (S (n+1)) (d R C (n+1))
    rw [← a.exact_at n] at e
    rw [Finset.sum_range_succ,ih,← e,pow_succ]
    push_cast
    ring

theorem cancel (a : Test b C X R S) (t : Trivial R S) : alternating S = 0 := by
  let n := finrank ℝ U
  have z : (S n).map (d R C n) = ⊥ :=
    bot_unique fun f _ => (Submodule.mem_bot ℝ).mpr (beyond (Nat.lt_succ_self n) f)
  rw [alternating,a.partial_sum t,z,finrank_bot,Nat.cast_zero,mul_zero]

theorem detect (a : Test b C X R S) (e : alternating S ≠ 0) :
    ∃ f ∈ S 0, f ≠ 0 ∧ ∀ v u, R u (f v) = 0 := by
  by_contra! h
  exact e (a.cancel fun f hf p => by
    by_contra n
    obtain ⟨v,u,d⟩ := h _ hf n
    exact d (p v u))

end Test

end QINilpotent.PaperII.Short.Exterior
