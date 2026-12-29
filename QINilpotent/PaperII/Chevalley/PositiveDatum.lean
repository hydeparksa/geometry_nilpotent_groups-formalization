module

public import QINilpotent.PaperII.Chevalley.Triangular

/-! The two lattice properties used in the finite presentation follow from positivity on the span of the ordinary roots. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
variable [Fintype ι]

def PositiveDatum (A : Datum ι) : Prop :=
  ∀ d : ι → ℤ, (∀ i, d i * mark A i d ≤ 0) → d = 0

theorem PositiveDatum.separate (h : PositiveDatum A) (eql : ∀ i, mark A i d = mark A i e) :
    d = e := by
  apply sub_eq_zero.mp
  apply h
  intro i
  rw [sub_eq_add_neg,mark_add,mark_neg,eql i,add_neg_cancel,mul_zero]

theorem PositiveDatum.descent (h : PositiveDatum A) (n : d ≠ 0) (p : 0 ≤ d) :
    ∃ i, 0 < mark A i d := by
  by_contra! e
  exact n (h d (fun i => mul_nonpos_of_nonneg_of_nonpos (p i) (e i)))

theorem PositiveDatum.injective (K : Type*) [Field K] [CharZero K] (h : PositiveDatum A) :
    Function.Injective (fun d : ι → ℤ => fun i => (mark A i d : K)) :=
  fun _ _ e => h.separate (fun i => Int.cast_injective (α := K) (congrFun e i))

namespace Chevalley
variable (s : Chevalley K A L)

theorem no_lowest [CharZero K] [FiniteDimensional K L] (p : 0 < mark A i d)
    (h : x ∈ piece K s.X d) (k : ⁅s.Y i,x⁆ = 0) : x = 0 := by
  by_contra n
  have t := s.weight i h
  have a : (mark A i d : K) ≠ 0 := by exact_mod_cast p.ne'
  have u : s.H i ≠ 0 := by
    intro e
    rw [e,zero_lie] at t
    exact (smul_ne_zero a n) t.symm
  have prim : (s.triple i u).symm.HasPrimitiveVectorWith x (-(mark A i d : K)) :=
    ⟨n,by rw [neg_lie,t,neg_smul],k⟩
  obtain ⟨m,e⟩ := prim.exists_nat
  have : -mark A i d = (m:ℤ) := by exact_mod_cast e
  omega

end Chevalley

end QINilpotent.PaperII.Serre
