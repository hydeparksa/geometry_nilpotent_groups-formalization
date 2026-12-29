module

public import QINilpotent.PaperII.SerreQuotient.Cartan

/-! The raising identity on the whole presentation retains the scalar coroot term. That term vanishes on the ideal. -/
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

theorem raising_letter (i : Node o) (j : ι) :
    ⁅inr τ (s.Y i),lift K h (gen K A j)⁆ =
      lift K h ((lowering K A i.val).value (gen K A j)) +
      (lowering K A i.val).coeff (gen K A j) • inr τ (s.H i) := by
  rw [lower_gen,map_zero,zero_add,coeff_gen]
  by_cases n : j = o
  · subst j
    rw [B.lift_extra,right_left,B.top,map_zero,ite_eq_right i.property,zero_smul]
  let k : Node o := ⟨j,n⟩
  have t : lift K h (gen K A j) = inr τ (s.X k) := B.lift_old h k
  rw [t,← LieHom.map_lie,s.yx]
  by_cases a : i = k
  · rw [ite_eq_left a,ite_eq_left (show i.val = j from congrArg Subtype.val a),map_neg,
      neg_one_smul]
  rw [ite_eq_right a,ite_eq_right (show i.val ≠ j from fun e => a (Subtype.ext e)),map_zero,zero_smul]

theorem raising (i : Node o) (u : Positive K A) :
    ⁅inr τ (s.Y i),lift K h u⁆ =
      lift K h ((lowering K A i.val).value u) +
      (lowering K A i.val).coeff u • inr τ (s.H i) := by
  let f := lowering K A i.val
  refine Serre.induction (fun z => ⁅inr τ (s.Y i),lift K h z⁆ =
    lift K h (f.value z) + f.coeff z • inr τ (s.H i))
    (B.raising_letter h i) (by simp) ?_ ?_ ?_ u
  · intro x y a b
    rw [map_add,lie_add,a,b,map_add,map_add,map_add,add_smul,add_add_add_comm]
  · intro t x a
    rw [map_smul,lie_smul,a,smul_add,map_smul,map_smul,map_smul,smul_assoc]
  · intro x y a b
    rw [LieHom.map_lie,leibniz_lie,a,b,add_lie,lie_add,smul_lie,lie_smul,B.cartan,
      ← lie_skew (lift K h x) (inr τ (s.H i)),B.cartan,smul_neg,Variation.rule,
      Variation.coeff_lie,zero_smul,add_zero,map_sub,map_add,map_add,map_smul,map_smul,
      LieHom.map_lie,LieHom.map_lie]
    abel

theorem raising_upper (i : Node o) (m : u ∈ upper K A o) :
    ⁅inr τ (s.Y i),lift K h u⁆ = lift K h ((lowering K A i.val).value u) := by
  rw [B.raising,coeff_upper i m,zero_smul,add_zero]

end Highest

end QINilpotent.PaperII.Serre
