module

public import QINilpotent.PaperII.Koszul.Exact
public import QINilpotent.PaperII.Euler.Fixed

/-! The coefficient on a fixed homology space detects the simultaneous kernel of the raisings. -/
@[expose] public section
namespace QINilpotent.PaperII.Koszul
open Module
open scoped RealInnerProductSpace

variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    {S : ∀ k, Submodule ℝ (Alt U W k)}

noncomputable def alternating {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : ∀ k, Submodule ℝ (Alt U E k)) : ℝ :=
  ∑ k ∈ Finset.range (finrank ℝ U + 1), (-1:ℝ)^k * (finrank ℝ (S k) : ℝ)

theorem Slice.partial_sum (a : Slice b X R S) (t : Trivial R S) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), (-1:ℝ)^k * (finrank ℝ (S k) : ℝ) =
      (-1:ℝ)^n * (finrank ℝ ((S (n+1)).map (down b X n)) : ℝ) := by
  induction n with
  | zero => rw [a.exact_zero t]; simp
  | succ n ih =>
    have e := Euler.rank_restriction (S (n+1)) (down b X n)
    rw [← a.exact_at n] at e
    rw [Finset.sum_range_succ,ih,← e,pow_succ]
    push_cast
    ring

theorem Slice.cancel (a : Slice b X R S) (t : Trivial R S) : alternating S = 0 := by
  let n := finrank ℝ U
  have z : S (n+1) = ⊥ :=
    bot_unique fun f _ => (Submodule.mem_bot ℝ).mpr (beyond (Nat.lt_succ_self n) f)
  rw [alternating,a.partial_sum t,z,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]

theorem Slice.test (a : Slice b X R S) (e : alternating S ≠ 0) :
    ∃ f ∈ S 0, f ≠ 0 ∧ ∀ v u, R u (f v) = 0 := by
  by_contra! h
  exact e (a.cancel fun f hf p => by
    by_contra n
    obtain ⟨v,u,d⟩ := h _ hf n
    exact d (p v u))

end QINilpotent.PaperII.Koszul
