module

public import QINilpotent.PaperII.SerreQuotient.Map

/-! The Cartan operators intertwine on the whole presentation, including its generators of degree zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open LieAlgebra.SemiDirectSum

variable {K ι L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    [DecidableEq ι] {A : Datum ι} {o : ι} {i j : Node o} {u v : Positive K A}
    {s : Chevalley K (A.base o) L} {τ : L →ₗ⁅K⁆ LieDerivation K M M}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Highest
variable (B : Highest A o s τ)
variable (h : Satisfies A B.images)

theorem axis_letter (i : Node o) (j : ι) :
    ⁅inr τ (s.H i),lift K h (gen K A j)⁆ = lift K h (axis K A i.val (gen K A j)) := by
  by_cases n : j = o
  · subst j
    rw [axis_other _ _ _ i.property,map_smul,B.lift_extra,right_left,B.label,map_smul]
  let k : Node o := ⟨j,n⟩
  change ⁅inr τ (s.H i),lift K h (gen K A k.val)⁆ =
    lift K h (axis K A i.val (gen K A k.val))
  rw [axis_gen,map_smul,B.lift_old,← LieHom.map_lie,s.hx,entry_base,map_smul]

theorem cartan (i : Node o) (u : Positive K A) :
    ⁅inr τ (s.H i),lift K h u⁆ = lift K h (axis K A i.val u) := by
  refine Serre.induction (fun z => ⁅inr τ (s.H i),lift K h z⁆ =
    lift K h (axis K A i.val z)) (B.axis_letter h i) (by simp) ?_ ?_ ?_ u
  · intro x y a b
    rw [map_add,lie_add,a,b,map_add,map_add]
  · intro t x a
    rw [map_smul,lie_smul,a,map_smul,map_smul]
  · intro x y a b
    rw [LieHom.map_lie,leibniz_lie,a,b,LieDerivation.apply_lie_eq_add,map_add,
      LieHom.map_lie,LieHom.map_lie,add_comm]

end Highest

end QINilpotent.PaperII.Serre
