module

public import QINilpotent.PaperII.ExtraPair.Torus

/-! Normalising the extra pair. The last non-zero vector in the string fixes the ratio of the two eigenvalues before any rescaling. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {r : Chevalley K (A.base o) L}
theorem iter_weight {c e : K} (h : ⁅a,x⁆ = c • x) (g : ⁅a,z⁆ = e • z) (n : ℕ) :
    ⁅a,iter x n z⁆ = (n*c+e) • iter x n z := by
  let F := -LieDerivation.inner K L L a
  have t (u : L) : F u = ⁅a,u⁆ := lie_skew _ _
  rw [← t]
  exact eigen_iter ((t _).trans h) ((t _).trans g) n

variable [CharZero K]

theorem iter_lower {c e : K} (h : ⁅⁅x,y⁆,x⁆ = c • x) (g : ⁅⁅x,y⁆,z⁆ = e • z)
    (k : ⁅y,z⁆ = 0) (n : ℕ) : ⁅y,iter x (n+1) z⁆ =
      -(((n:K)+1)*(e+n*c/2)) • iter x n z := by
  induction n with
  | zero =>
    rw [iter_step,iter_zero,leibniz_lie,← lie_skew y x,neg_lie,k,lie_zero,g]
    simp
  | succ n ih =>
    rw [iter_step,leibniz_lie,← lie_skew y x,neg_lie,iter_weight h g,ih,lie_smul,
      ← iter_step x z n,← neg_smul,← add_smul]
    congr 1
    push_cast
    ring

theorem string_ratio {c e : K} (h : ⁅⁅x,y⁆,x⁆ = c • x) (g : ⁅⁅x,y⁆,z⁆ = e • z)
    (k : ⁅y,z⁆ = 0) {n : ℕ} (a : iter x (n+1) z = 0) (b : iter x n z ≠ 0) :
    e = -(n*c/2) := by
  have q := iter_lower h g k n
  rw [a,lie_zero] at q
  exact eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp (neg_eq_zero.mp ((smul_eq_zero.mp q.symm).resolve_right b))).resolve_left
      (by exact_mod_cast Nat.succ_ne_zero n))

def ExactRow (r : Chevalley K (A.base o) L) (x : L) : Prop :=
  ∀ i : Node o, A.bond i.val o ≠ 0 → iter x (A.bond o i.val+1) (r.X i) = 0 ∧
    iter x (A.bond o i.val) (r.X i) ≠ 0

theorem Highest.full_row [FiniteDimensional K L] (h : Highest D r x) (k : ExactRow r x)
    (i : Node o) : iter x (A.bond o i.val+1) (r.X i) = 0 ∧ iter x (A.bond o i.val) (r.X i) ≠ 0 := by
  by_cases z : A.bond i.val o = 0
  · rw [A.zero _ _ z,iter_step,iter_zero,← lie_skew,h.unmarked z,neg_zero]
    exact ⟨rfl,(r.triple i (h.regular i)).e_ne_zero⟩
  exact k i z

end QINilpotent.PaperII.PeriodicModel
