module

public import QINilpotent.PaperII.LayerCocycle.Identity

/-! Swapping the two arguments forces the total degree times the pairing to vanish. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable {o : ι} {p q : (ι → ℤ) → Prop}
variable {l : ℤ} {φ : Positive K A →ₗ[K] K}

namespace TraceTest
variable [CharZero K] (t : TraceTest o l φ)
include t

theorem bracket_zero (p : 0 < a) (q : 0 < b) (e : a+b = l)
    (h : u ∈ layer K A o a) (k : v ∈ layer K A o b) : φ ⁅u,v⁆ = 0 := by
  have g : (a : K) + (b : K) ≠ 0 := by exact_mod_cast (add_pos p q).ne'
  have r := t.identity q k a p ((add_comm _ _).trans e) u h
  rw [← lie_skew v u,map_neg,t.identity p h b q e v k,t.symm v u] at r
  have f : ((a : K) + (b : K)) * t.B u v = 0 := by
    rw [add_mul,← r,add_neg_cancel]
  rw [t.identity p h b q e v k,(mul_eq_zero.mp f).resolve_left g,mul_zero]

theorem vanish (p : 1 < l) (h : u ∈ layer K A o l) : φ u = 0 :=
  layer_zero_test φ (by omega) (fun e => False.elim (by omega)) t.old
    (fun _ _ a b e _ x _ y => t.bracket_zero a b e x y) h

end TraceTest

theorem degree_one_vanish (g : φ (gen K A o) = 0)
    (step : ∀ i : Node o, ∀ x ∈ layer K A o 1, φ ⁅gen K A i.val,x⁆ = 0)
    (h : u ∈ layer K A o 1) : φ u = 0 :=
  layer_zero_test φ (by decide) (fun _ => g) step
    (fun _ _ _ _ e => False.elim (by omega)) h

end QINilpotent.PaperII.Serre
