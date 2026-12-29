module

public import QINilpotent.PaperII.PeriodicTest.Descent

/-! The descended pairing is invariant under both simple families. The extra terms in the lowering rule vanish on both arguments. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
variable [Fintype ι] {φ : Positive K A →ₗ[K] K}
variable [CharZero K] {f : Evaluation s} {C : LinearMap.BilinForm K L}

namespace Represents
variable (g : Represents f o n φ C) (k : Fixed o n φ)
include g k

omit [Fintype ι] [CharZero K] in
theorem old_skew (i : Node o) (a : u ∈ layer K A o 1) (b : v ∈ layer K A o (n-1)) :
    C ⁅s.X i.val,f.map u⁆ (f.map v) = -C (f.map u) ⁅s.X i.val,f.map v⁆ := by
  have t := k.old i ⁅u,v⁆ (by
    have := layer_lie a b
    rwa [show 1 + (n-1) = n by omega] at this)
  rw [leibniz_lie,map_add,add_eq_zero_iff_eq_neg] at t
  rw [← f.letter,← LieHom.map_lie,← LieHom.map_lie,g _ (layer_step i a) _ b,
    g _ a _ (layer_step i b)]
  exact t

omit [CharZero K] in
theorem opposite_skew (p : 1 < n) (i : Node o) (a : u ∈ layer K A o 1)
    (b : v ∈ layer K A o (n-1)) :
    C ⁅s.Y i.val,f.map u⁆ (f.map v) = -C (f.map u) ⁅s.Y i.val,f.map v⁆ := by
  have t := k.opposite i ⁅u,v⁆ (by
    have := layer_lie a b
    rwa [show 1 + (n-1) = n by omega] at this)
  have e := coeff_upper i (layer_le (by decide) a)
  have j := coeff_upper i (layer_le (by omega) b)
  rw [Variation.rule,e,j,zero_smul,zero_smul,add_zero,sub_zero,map_add,
    add_comm,add_eq_zero_iff_eq_neg] at t
  rw [f.raising,f.raising,e,j,zero_smul,add_zero,add_zero,
    g _ (down_block (· = 1) i a) _ b,g _ a _ (down_block (· = n-1) i b)]
  exact t

end Represents

end QINilpotent.PaperII.PeriodicModel
