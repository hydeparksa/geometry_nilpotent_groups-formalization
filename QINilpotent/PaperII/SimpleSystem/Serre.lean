module

public import QINilpotent.PaperII.SimpleSystem.Generation

/-! The negative simple vectors already satisfy the old Serre relations, by the rank-one string through each other simple vector. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
namespace Chevalley
variable (s : Chevalley K A L)

theorem serreX [CharZero K] [FiniteDimensional K L] (h : ∀ i, s.H i ≠ 0) : Satisfies A s.X := by
  intro i j n
  have t : (s.triple i (h i)).symm.HasPrimitiveVectorWith (s.X j) (A.bond i j : K) := by
    refine ⟨(s.triple j (h j)).e_ne_zero,?_,?_⟩
    · simp [neg_lie,s.hx,Datum.entry,n]
    rw [s.yx,ite_eq_right n]
  rw [← ad_pow K]
  exact t.pow_toEnd_f_eq_zero_of_eq_nat rfl

def map (f : L →ₗ⁅K⁆ M) : Chevalley K A M where
  X i := f (s.X i)
  Y i := f (s.Y i)
  H i := f (s.H i)
  hh i j := by rw [← f.map_lie,s.hh,map_zero]
  hx i j := by rw [← f.map_lie,s.hx,map_smul]
  hy i j := by rw [← f.map_lie,s.hy,map_neg,map_smul]
  xy i j := by
    rw [← f.map_lie,s.xy]
    split <;> simp

end Chevalley

end QINilpotent.PaperII.Serre
