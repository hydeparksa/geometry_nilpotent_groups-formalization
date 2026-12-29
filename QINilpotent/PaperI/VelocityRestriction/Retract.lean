module

public import QINilpotent.PaperI.VelocityRestriction.Closed

/-! A retract for writing the restricted cocycle on every sample point. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ}
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (v : F.Velocity e θ)
variable {N : Submodule ℝ M} {U : Submodule ℝ L} {J : Subgroup G} {K : Subgroup H}
    (mJ : e.matches J U) (mK : d.matches K N) (law : smoothLaw d)
    (h : ∀ g : J, ∀ᵐ ω ∂μ, F.b g.val ω ∈ N)

noncomputable def back (N : Submodule ℝ M) : M →ₗ[ℝ] N :=
  (N.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    Subtype.val_injective)).choose

omit [FiniteDimensional ℝ M] in
theorem back_sub (a : N) : back N a.val = a :=
  LinearMap.congr_fun (N.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).choose_spec a

omit [FiniteDimensional ℝ M] in
theorem back_val {a : M} (ha : a ∈ N) : (back N a).val = a :=
  congrArg Subtype.val (back_sub (N := N) ⟨a,ha⟩)

omit [IsTopologicalGroup H]
theorem sub_product (x y : N) :
    ((mK.restrict law).product (x,y)).val = d.product (x.val,y.val) := rfl

theorem back_product {x y : M} (hx : x ∈ N) (hy : y ∈ N) :
    back N (d.product (x,y)) = (mK.restrict law).product (back N x,back N y) := by
  have hh := back_sub ((mK.restrict law).product (back N x,back N y))
  rwa [sub_product,back_val hx,back_val hy] at hh

end Cocycle

end QINilpotent.PaperI.Scaling
