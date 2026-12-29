module

public import QINilpotent.PaperII.SerreQuotient.Lengths

/-! Paper II §13, split:layers. An evaluation of the positive algebra in a finite Lie algebra having simple pairs at all nodes, including the extra one. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped RealInnerProductSpace

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
variable {o : ι} {u v : Positive K A} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {s : Chevalley K A L}

structure Evaluation (s : Chevalley K A L) where
  map : Positive K A →ₗ⁅K⁆ L
  letter : ∀ i, map (gen K A i) = s.X i
  regular : ∀ i, s.H i ≠ 0

namespace Evaluation
variable (f : Evaluation s)

noncomputable def ofFinite [CharZero K] [FiniteDimensional K L] (s : Chevalley K A L)
    (n : ∀ i, s.H i ≠ 0) : Evaluation s :=
  ⟨lift K (s.serreX n),lift_gen _,n⟩

theorem cartan (i : ι) (u : Positive K A) :
    ⁅s.H i,f.map u⁆ = f.map (axis K A i u) := by
  refine Serre.induction (fun z => ⁅s.H i,f.map z⁆ = f.map (axis K A i z)) ?_
    (by simp) ?_ ?_ ?_ u
  · intro j
    rw [axis_gen,map_smul,f.letter,s.hx]
  · intro x y a b
    rw [map_add,lie_add,a,b,map_add,map_add]
  · intro t x a
    rw [map_smul,lie_smul,a,map_smul,map_smul]
  · intro x y a b
    rw [LieHom.map_lie,leibniz_lie,a,b,LieDerivation.apply_lie_eq_add,map_add,
      LieHom.map_lie,LieHom.map_lie,add_comm]

theorem raising (i : ι) (u : Positive K A) :
    ⁅s.Y i,f.map u⁆ =
      f.map ((lowering K A i).value u) + (lowering K A i).coeff u • s.H i := by
  let δ := lowering K A i
  refine Serre.induction (fun z => ⁅s.Y i,f.map z⁆ =
    f.map (δ.value z) + δ.coeff z • s.H i) ?_ (by simp) ?_ ?_ ?_ u
  · intro j
    unfold δ
    rw [f.letter,s.yx,lower_gen,map_zero,zero_add,coeff_gen]
    split <;> simp
  · intro x y a b
    rw [map_add,lie_add,a,b,map_add,map_add,map_add,add_smul,add_add_add_comm]
  · intro t x a
    rw [map_smul,lie_smul,a,smul_add,map_smul,map_smul,map_smul,smul_assoc]
  · intro x y a b
    rw [LieHom.map_lie,leibniz_lie,a,b,add_lie,lie_add,smul_lie,lie_smul,f.cartan,
      ← lie_skew (f.map x) (s.H i),f.cartan,smul_neg,Variation.rule,Variation.coeff_lie,
      zero_smul,add_zero,map_sub,map_add,map_add,map_smul,map_smul,LieHom.map_lie,
      LieHom.map_lie]
    abel

theorem weight [Fintype ι] (i : ι) (h : u ∈ slice K A d) :
    ⁅s.H i,f.map u⁆ = (mark A i d : K) • f.map u := by
  rw [f.cartan,marked i h,map_smul]

end Evaluation

end QINilpotent.PaperII.Serre
