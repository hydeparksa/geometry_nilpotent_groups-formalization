module

public import QINilpotent.PaperII.Strings.Integrality

/-! Pairings along a string. Only the highest vector on
the right needs to be killed by the raising operator. -/
@[expose] public section
namespace QINilpotent.PaperII.Strings
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {E F H : Module.End ℝ W} {u v : W} {q : ℝ} {k n : ℕ}

variable (P : W → W →ₗ[ℝ] ℝ)

theorem Ladder.pair (p : Ladder F E H) (adj : ∀ a b, P (F a) b = P a (E b))
    (h : H v = (n : ℝ) • v) (z : E v = 0) (u : W) {k l : ℕ} (e : k + l = n) :
    (l.factorial : ℝ) * P ((F ^ k) u) ((F ^ k) v) =
      (k.factorial : ℝ) * n.factorial * P u v := by
  induction k generalizing l with
  | zero =>
    rw [zero_add] at e
    subst l
    simp
  | succ k ih =>
    have t : (n : ℝ) - k = l + 1 := by exact_mod_cast (show (n : ℤ) - k = l + 1 by omega)
    rw [step F u,adj,p.string h z,map_smul,smul_eq_mul,t,Nat.factorial_succ]
    have r := ih (l := l+1) (by omega)
    rw [Nat.factorial_succ] at r
    push_cast at r ⊢
    linear_combination ((k : ℝ) + 1) * r

theorem Ladder.endpoint (p : Ladder F E H) (adj : ∀ a b, P (F a) b = P a (E b))
    (h : H v = (n : ℝ) • v) (z : E v = 0) (u : W) :
    P ((F ^ n) u) ((F ^ n) v) = (n.factorial : ℝ)^2 * P u v := by
  simpa only [Nat.factorial_zero,Nat.cast_one,one_mul,pow_two] using
    p.pair P adj h z u (Nat.add_zero n)

end QINilpotent.PaperII.Strings
