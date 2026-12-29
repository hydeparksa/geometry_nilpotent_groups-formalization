module

public import QINilpotent.PaperI.StableBracket.Stage

/-! The invisible part of the stable space vanishes against the whole stable space. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    {F : Submodule ℝ U → Submodule ℝ U} {β : U →ₗ[ℝ] U →ₗ[ℝ] W}

open Submodule
variable (h : Monotone F) (t : TwoLengths F β) [FiniteDimensional ℝ U]

namespace TwoLengths
include h t

theorem invisible {K R : Submodule ℝ U} (skew : ∀ i j, β i j = -β j i)
    (bound : F K ≤ R) (zero : map₂ β (stable F) R = ⊥) :
    map₂ β (stable F) (K ⊓ stable F) = ⊥ := by
  have hh := (sup_le_iff.mp (t (show K ⊓ stable F ≤ stable F from inf_le_right))).2
  rw [stable_fixed h,sup_eq_right.mpr inf_le_right] at hh
  have le : F (K ⊓ stable F) ≤ R := (h inf_le_left).trans bound
  have vanish : map₂ β (F (K ⊓ stable F)) (stable F) ≤ ⊥ := by
    refine map₂_le.mpr fun x hx y hy => ?_
    have he := apply_mem_map₂ β hy (le hx)
    rw [zero,Submodule.mem_bot] at he
    rw [skew x y,he,neg_zero,Submodule.mem_bot]
  refine eq_bot_iff.mpr (map₂_le.mpr fun x hx y hy => ?_)
  have he := (hh.trans vanish) (apply_mem_map₂ β hy hx)
  rw [Submodule.mem_bot] at he
  rw [skew x y,he,neg_zero,Submodule.mem_bot]

end TwoLengths

end QINilpotent.PaperI.Scaling
