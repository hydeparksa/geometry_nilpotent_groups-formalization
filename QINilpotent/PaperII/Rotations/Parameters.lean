module

public import QINilpotent.PaperII.Rotations.Plane

/-! Apply the rotation calculation to the two negative root
spaces. Their metrics are the normalised parameter products,
and the Clifford action is the restricted commutator. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable (d : Pair G D α)

noncomputable def parameterFrame (G : Subgroup (V ≃ₗ[ℝ] V)) (h : α ≠ 0) :
    Rotations.Frame (rootSpace G T (-α)) :=
  Rotations.frame (parameterCore G h)

theorem parameter_dot (h : α ≠ 0) (X Y : rootSpace G T (-α)) :
    (parameterFrame G h).dot X Y = dot α X.val Y.val := rfl

noncomputable def Pair.generator :
    rootSpace G T (-(α+α)) →ₗ[ℝ] Module.End ℝ (rootSpace G T (-α)) where
  toFun Z := spin d Z.property
  map_add' A B := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    rw [spin_apply,Submodule.coe_add,map_add,LinearMap.add_apply]
    rfl
  map_smul' r A := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    rw [spin_apply,Submodule.coe_smul_of_tower,map_smul,LinearMap.smul_apply]
    rfl

theorem Pair.generator_apply (Z : rootSpace G T (-(α+α))) (X : rootSpace G T (-α)) :
    (d.generator Z X).val = cliff Z.val X.val := rfl

noncomputable def Pair.system : Rotations.System (rootSpace G T (-α)) (rootSpace G T (-(α+α))) where
  short := parameterFrame G d.ne
  long := parameterFrame G (ne_of_positive d.long)
  J := d.generator
  skew := by
    intro z x y
    rw [parameter_dot,parameter_dot,d.generator_apply,d.generator_apply]
    exact cliff_skew α z.val x.val y.val
  anti := by
    intro z w
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [LinearMap.add_apply,mul_apply_eq_comp,LinearMap.smul_apply,
      one_apply_eq_self,Submodule.coe_add,Submodule.coe_smul_of_tower,
      d.generator_apply,parameter_dot]
    exact d.anticommutator w.property z.property x.property

theorem Pair.short_dot (X Y : rootSpace G T (-α)) :
    d.system.short.dot X Y = dot α X.val Y.val := rfl

theorem Pair.long_dot (X Y : rootSpace G T (-(α+α))) :
    d.system.long.dot X Y = dot (α+α) X.val Y.val := rfl

theorem Pair.J_apply (Z : rootSpace G T (-(α+α))) (X : rootSpace G T (-α)) :
    (d.system.J Z X).val = cliff Z.val X.val := rfl

end QINilpotent.PaperII.DoubleWall
