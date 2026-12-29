module

public import QINilpotent.PaperI.RelativeSecond.Equations
public import Mathlib.GroupTheory.Abelianization.Defs

/-! Additivity of an abelian quotient on the last surviving term of the lower central series. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Geometry

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} (D : CentralFiltration d m)
    {A : Type*} [CommGroup A] (f : H →* A)
namespace Abelian
variable {i : ℕ} (ht : ∀ x ∈ series D (i+1), f (d.exp x) = 1)
include ht

theorem agree {x y : M} (h : x-y ∈ series D (i+1)) :
    f (d.exp x) = f (d.exp y) := by
  have hideal : d.ideal (series D (i+1)) := fun z _ hw =>
    (intrinsic D).nested (Nat.le_succ _) ((intrinsic D).lower z hw)
  have he := ht _ ((D.relative_mem hideal y x).mpr h)
  rw [d.exp_relative,map_mul,map_inv,inv_mul_eq_one] at he
  exact he.symm

theorem add (x : M) {y : M} (hy : y ∈ series D i) :
    f (d.exp (x + y)) = f (d.exp x) * f (d.exp y) := by
  have he := (intrinsic D).product_error (show x-x ∈ series D i by simp)
    (show y-0 ∈ series D i by simpa)
  have hh : d.product (x,0) = x := by simp [ExpChart.product,d.zero]
  rw [hh,add_zero,sub_self,sub_zero] at he
  simpa only [ExpChart.product,d.exp.apply_symm_apply,map_mul] using (agree D f ht he).symm

end Abelian

end QINilpotent.PaperI.Scaling
