module

public import QINilpotent.PaperII.SerreStrings.Ladder

/-! An elementary string argument replaces the exponential Weyl operator. Induct first on the number of steps up to the top. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {a b : ℤ} {n m : ℕ} {x y : V}
namespace Ladder
variable (s : Ladder K V) [CharZero K]

theorem top_zero (h : x ∈ s.P a) (t : s.E x = 0) (r : (n : ℤ) ≤ s.w + 2*a)
    (k : (s.F ^ n) x = 0) : x = 0 := by
  induction n with
  | zero => exact k
  | succ n ih =>
    have e := s.comm_pow h n
    rw [k,map_zero,t,map_zero,zero_add] at e
    have u : (n:K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have v : ((s.w + 2 * a : ℤ) : K) - n ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast (show s.w + 2*a ≠ (n : ℤ) by omega)
    exact ih (by omega) ((smul_eq_zero.mp e.symm).resolve_left (mul_ne_zero u v))

theorem zero_of_power_aux (h : x ∈ s.P a) (t : (s.E ^ m) x = 0)
    (r : (n : ℤ) ≤ s.w + 2*a) (k : (s.F ^ n) x = 0) : x = 0 := by
  induction m generalizing a n x with
  | zero => exact t
  | succ m ih =>
    rw [pow_succ,mul_apply_eq_comp] at t
    have l : (s.F ^ (n + 1)) x = 0 := by rw [pow_succ',mul_apply_eq_comp,k,map_zero]
    have e := s.comm_pow h n
    rw [l,map_zero,k,smul_zero,add_zero] at e
    have top := ih (s.up h) t (n := n+1) (by omega) e.symm
    exact s.top_zero h top r k

theorem zero_of_power (h : x ∈ s.P a) (r : (n : ℤ) ≤ s.w + 2*a)
    (k : (s.F ^ n) x = 0) : x = 0 := by
  obtain ⟨m,t⟩ := s.nilE h
  exact s.zero_of_power_aux h t r k

theorem dimension_le (r : (n : ℤ) ≤ s.w + 2*a) [FiniteDimensional K (s.P (a - n))] :
    finrank K (s.P a) ≤ finrank K (s.P (a - n)) := by
  let f : s.P a →ₗ[K] s.P (a - n) := (s.F ^ n).restrict (fun _ h => s.down_pow h n)
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  intro x y h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply s.zero_of_power ((s.P a).sub_mem x.property y.property) r
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg Subtype.val h)

end Ladder

end QINilpotent.PaperII.Serre
