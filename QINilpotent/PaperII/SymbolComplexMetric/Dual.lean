module

public import QINilpotent.PaperII.SymbolComplexMetric.Pair
public import QINilpotent.PaperII.SymbolComplexWeights.Frame

/-! Duality and orthogonality for a positive Hermitian form. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest
open scoped TensorProduct ComplexConjugate

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
namespace RealPair
variable (B : RealPair E)

theorem h_injective : Function.Injective B.h := by
  intro x y e
  have t : B.h (x-y) = 0 := by
    rw [sub_eq_add_neg,← neg_one_smul ℂ y,B.h_add,B.h_smul,map_neg,map_one,neg_one_smul,
      e,add_neg_cancel]
  exact sub_eq_zero.mp (B.h_eq_zero (fun y => by rw [t]; rfl))

theorem h_onto [FiniteDimensional ℝ E] : Function.Surjective B.h := by
  have q : Function.Surjective B.b := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Dual])).mp
    apply LinearMap.ker_eq_bot.mp
    refine eq_bot_iff.mpr fun x t => ?_
    rw [Submodule.mem_bot]
    by_contra v
    exact (B.pos _ v).ne (by rw [LinearMap.mem_ker.mp t]; rfl)
  intro w
  obtain ⟨x,h⟩ := q (Complex.reLm.comp (row w))
  obtain ⟨y,l⟩ := q (Complex.imLm.comp (row w))
  have p (v : E) : B.h (inc v) = co (B.b v) :=
    base_ext (fun x => by rw [B.h_inc,co_inc])
  refine ⟨inc x + (-Complex.I) • inc y,?_⟩
  rw [B.h_add,B.h_smul,p,p,h,l,map_neg,Complex.conj_I,neg_neg,co_decomp]

def orth (S : Submodule ℂ (Vec E)) : Submodule ℂ (Vec E) where
  carrier := {x | ∀ y ∈ S, B.h y x = 0}
  zero_mem' := fun y _ => map_zero _
  add_mem' {x y} p q := fun z t => by rw [map_add,p _ t,q _ t,zero_add]
  smul_mem' r x p := fun z t => by rw [map_smul,p _ t,smul_zero]

theorem orth_ne [FiniteDimensional ℝ E] {S : Submodule ℂ (Vec E)} (t : S ≠ ⊤) :
    B.orth S ≠ ⊥ := by
  obtain ⟨l,m,v⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.dualAnnihilator_eq_bot_iff.mp t)
  obtain ⟨x,rfl⟩ := B.h_onto l
  have u : x ∈ B.orth S := by
    intro y h
    rw [← B.h_sym x y,(Submodule.mem_dualAnnihilator _).mp m y h,map_zero]
  intro z
  rw [z,Submodule.mem_bot] at u
  exact v (by rw [u,B.h_zero])

def Symmetric (A : End ℂ (Vec E)) := ∀ x y, B.h (A x) y = B.h x (A y)

end RealPair

end SymbolComplex

end QINilpotent.PaperII
