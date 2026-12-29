module

public import QINilpotent.PaperII.SerreHighest.Primitive

/-! The first vector beyond a simple string is highest for every raising. Irreducibility forces it to vanish. -/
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
variable {u v w : W} {wt : ι → K} {n : ℕ}
variable [Fintype ι]

omit [Fintype ι] in
theorem power_highest [CharZero K] (h : t.H i u = -(n : K) • u)
    (k : ∀ j, t.Y j u = 0) (j : ι) : t.Y j ((t.X i ^ (n + 1)) u) = 0 := by
  by_cases r : j = i
  · subst j
    by_cases z : u = 0
    · simp [z]
    by_cases a : t.H i = 0
    · have g := t.hx i i
      rw [a,zero_lie,Datum.entry,ite_eq_left rfl] at g
      have e : t.X i = 0 := (smul_eq_zero.mp g.symm).resolve_left (by norm_num)
      rw [e,zero_pow (Nat.succ_ne_zero _),LinearMap.zero_apply,map_zero]
    have p : (t.triple i a).symm.HasPrimitiveVectorWith u (n:K) := by
      refine ⟨z,?_,k i⟩
      change -(t.H i u) = _
      rw [h,neg_smul,neg_neg]
    have e := p.lie_e_pow_succ_toEnd_f n
    rw [sub_self,mul_zero,zero_smul] at e
    exact e
  have g : Commute (t.Y j) (t.X i) := by
    have e := t.yx j i
    rw [ite_eq_right r,Ring.lie_def,sub_eq_zero] at e
    exact e
  rw [← mul_apply_eq_comp,(g.pow_right (n+1)).eq,mul_apply_eq_comp,k,map_zero]

theorem power_eig (i : ι) (h : u ∈ t.eig wt 0) (n : ℕ) :
    (t.X i ^ n) u ∈ t.eig wt (n • unit i) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,add_smul,one_smul]
    exact t.eig_next i ih

theorem simple_string [CharZero K] (p : PositiveDatum A) (s : t.Simple P)
    (m : u ∈ P) (h : u ∈ t.eig wt 0) (w : wt i = -(n:K)) (k : ∀ j, t.Y j u = 0) :
    (t.X i ^ (n + 1)) u = 0 := by
  by_cases z : u = 0
  · rw [z,map_zero]
  have b (a : ℕ) : (t.X i ^ a) u ∈ P := by
    induction a with
    | zero => exact m
    | succ a ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact s.stable.x i _ ih
  have q : 0 < (n + 1) • unit i := by
    refine lt_of_le_of_ne (nsmul_nonneg (unit_nonneg i) _) ?_
    intro e
    have := congrFun e i
    simp at this
    omega
  exact t.primitive_zero p s m h z (b _) (t.power_eig i h _) q
    (t.power_highest (by rw [t.mem_origin.mp h,w]) k)

end Chevalley

end QINilpotent.PaperII.Serre
