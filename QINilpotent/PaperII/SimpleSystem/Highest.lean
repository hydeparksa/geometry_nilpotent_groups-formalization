module

public import QINilpotent.PaperII.SimpleSystem.Serre

/-! The string bound on a highest vector needs only a finite-dimensional stable space containing it. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
variable {W : Type*} [AddCommGroup W] [Module K W]
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Chevalley
variable (s : Chevalley K A L) (t : Chevalley K A (End K W)) {P : Submodule K W}

theorem power_zero [CharZero K] [FiniteDimensional K W] {n : ℕ} {u : W}
    (h : t.H i u = -(n : K) • u) (k : t.Y i u = 0) : (t.X i ^ (n + 1)) u = 0 := by
  by_cases z : u = 0
  · rw [z,map_zero]
  by_cases a : t.H i = 0
  · have g := t.hx i i
    rw [a,zero_lie,Datum.entry,ite_eq_left rfl] at g
    have e : t.X i = 0 := (smul_eq_zero.mp g.symm).resolve_left (by norm_num)
    rw [e,zero_pow (Nat.succ_ne_zero _)]
    rfl
  have p : (t.triple i a).symm.HasPrimitiveVectorWith u (n:K) := by
    refine ⟨z,?_,k⟩
    change -(t.H i u) = _
    rw [h,neg_smul,neg_neg]
  exact p.pow_toEnd_f_eq_zero_of_eq_nat rfl

theorem restrict_power (m : t.Stable P) (i : ι) (n : ℕ) (u : P) :
    (((t.restrict m).X i ^ n) u).val = (t.X i ^ n) u.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' (t.X i),mul_apply_eq_comp,mul_apply_eq_comp,← ih]
    rfl

theorem finite_string [CharZero K] [FiniteDimensional K P] (m : t.Stable P) {n : ℕ} {u : W}
    (b : u ∈ P) (h : t.H i u = -(n : K) • u) (k : t.Y i u = 0) :
    (t.X i ^ (n + 1)) u = 0 := by
  let v : P := ⟨u,b⟩
  have z := (t.restrict m).power_zero (i := i) (u := v) (n := n) (Subtype.ext h) (Subtype.ext k)
  exact (t.restrict_power m i (n+1) v).symm.trans (congrArg Subtype.val z)

end Chevalley

end QINilpotent.PaperII.Serre
