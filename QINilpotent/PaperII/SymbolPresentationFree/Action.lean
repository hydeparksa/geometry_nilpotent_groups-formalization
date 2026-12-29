module

public import QINilpotent.PaperII.SymbolPresentationFree.Derivation

/-! The induced derivations give a representation of all infinitesimal changes of generators. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open scoped TensorProduct

variable {E Y W : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    {j k n q : ℕ}

theorem unique_derivation (A : End ℂ E) (D : End ℂ (Free E))
    (gen : ∀ x, D (generator E x) = generator E (A x))
    (step : ∀ x y, D ⁅x,y⁆ = ⁅D x,y⁆ + ⁅x,D y⁆) : D = derivation A := by
  apply LinearMap.ext
  intro x
  induction x using free_induction with
  | gen v => rw [gen,derivation_gen]
  | zero => rw [map_zero,map_zero]
  | add v w p q => rw [map_add,map_add,p,q]
  | mul t v p => rw [map_smul,map_smul,p]
  | bracket v w p q => rw [step,derivation_lie,p,q]

noncomputable def action (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    End ℂ E →ₗ[ℂ] End ℂ (Free E) where
  toFun := derivation
  map_add' A B := by
    symm
    apply unique_derivation
    · intro x
      rw [LinearMap.add_apply,derivation_gen,derivation_gen,LinearMap.add_apply,map_add]
    intro x y
    simp only [LinearMap.add_apply,derivation_lie,add_lie,lie_add]
    abel
  map_smul' t A := by
    rw [RingHom.id_apply]
    symm
    apply unique_derivation
    · intro x
      rw [LinearMap.smul_apply,derivation_gen,LinearMap.smul_apply,map_smul]
    intro x y
    simp only [LinearMap.smul_apply,derivation_lie,smul_lie,lie_smul,smul_add]

theorem derivation_comm (A B : End ℂ E) :
    derivation (A.comp B - B.comp A) =
      (derivation A).comp (derivation B) - (derivation B).comp (derivation A) := by
  symm
  apply unique_derivation
  · intro x
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,derivation_gen,map_sub]
  intro x y
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,derivation_lie,map_add,sub_lie,lie_sub]
  abel

end SymbolComplex.Presentation

end QINilpotent.PaperII
