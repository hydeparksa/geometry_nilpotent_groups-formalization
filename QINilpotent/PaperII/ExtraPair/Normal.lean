module

public import QINilpotent.PaperII.ExtraPair.String

/-! A marked node detects the coroot by the invariant form. Thus the scalar found by the string calculation is invertible. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
attribute [local instance 100] LieRing.ofAssociativeRing
variable [Fintype ι] [CharZero K] {r : Chevalley K (A.base o) L}

structure Normal (r : Chevalley K (A.base o) L) (x y : L) : Prop where
  low : ∀ i, ⁅r.X i,y⁆ = 0
  weight : ∀ i, ⁅r.H i,y⁆ = (A.bond i.val o : K) • y
  first : ⁅⁅x,y⁆,x⁆ = (2:K) • x
  second : ⁅⁅x,y⁆,y⁆ = -((2:K) • y)
  rowX : ∀ i : Node o, ⁅⁅x,y⁆,r.X i⁆ = -(A.bond o i.val : K) • r.X i
  rowY : ∀ i : Node o, ⁅⁅x,y⁆,r.Y i⁆ = (A.bond o i.val : K) • r.Y i

theorem Highest.normal [FiniteDimensional K L] (h : Highest D r x)
    (p : PositiveDatum (A.base o)) (k : ExactRow r x) : ∃ y, Normal r x y := by
  obtain ⟨y,g⟩ := h.dual p
  have t := h.torus g p
  obtain ⟨c,u,v⟩ := torus_pair r t (fun i => -(A.bond i.val o : K)) h.weight
    (y := y) (by intro i; rw [g.weight,neg_smul,neg_neg])
  have row (i : Node o) : ⁅⁅x,y⁆,r.X i⁆ = -((A.bond o i.val : K)*c/2) • r.X i ∧
      ⁅⁅x,y⁆,r.Y i⁆ = ((A.bond o i.val : K)*c/2) • r.Y i := by
    obtain ⟨e,a,b⟩ := torus_pair r t (fun j => ((A.base o).entry j i : K))
      (fun j => r.hx j i) (fun j => r.hy j i)
    obtain ⟨d,l⟩ := h.full_row k i
    have q := string_ratio u a (by rw [← lie_skew,g.low,neg_zero]) d l
    simp only [a,b,q,neg_smul,neg_neg,and_self]
  have nc : c ≠ 0 := by
    obtain ⟨i,m⟩ := h.marked
    intro z
    exact marked_nonzero g m (row i).1 (by rw [z,mul_zero,zero_div,neg_zero])
  have a : 2/c*c = 2 := div_mul_cancel₀ _ nc
  have b (z : K) : 2/c*(z*c/2) = z := by field_simp
  refine ⟨(2/c) • y,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [lie_smul,g.low,smul_zero]
  · intro i
    rw [lie_smul,g.weight,smul_comm]
  · rw [lie_smul,smul_lie,u,smul_smul,a]
  · rw [lie_smul,lie_smul,smul_lie,v,smul_neg,smul_neg,smul_smul (2/c) c y,a,smul_comm]
  · intro i
    rw [lie_smul,smul_lie,(row i).1,smul_smul,mul_neg,b]
  intro i
  rw [lie_smul,smul_lie,(row i).2,smul_smul,b]

end QINilpotent.PaperII.PeriodicModel
