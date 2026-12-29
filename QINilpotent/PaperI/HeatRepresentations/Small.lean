module

public import QINilpotent.PaperI.HeatSymmetry.Theorem
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Logic.Small.Basic

/-! One orbit of a non-zero vector separates an irreducible unitary representation. This controls the universe of the representation in the Rockland condition. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology
open scoped InnerProductSpace
open FreeAlgebra (lift lift_ι_apply)

namespace Unitary

universe w
variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (π : Unitary G E)

noncomputable def orbitTests (x : E) : E →ₗ[ℂ] G → ℂ :=
  LinearMap.pi fun g => (innerSL ℂ (π.act g x)).toLinearMap

theorem orbitTests_injective (h : π.Irreducible) {x : E} (hx : x ≠ 0) :
    Function.Injective (π.orbitTests x) := by
  let W := (π.orbitTests x).ker
  have mem {y : E} : y ∈ W ↔ ∀ g, inner ℂ (π.act g x) y = 0 :=
    ⟨fun h g => congrFun (LinearMap.mem_ker.mp h) g,fun h => funext h⟩
  have cl : IsClosed (W : Set E) := by
    have eq : (W : Set E) = ⋂ g, {y | inner ℂ (π.act g x) y = 0} := by
      ext y
      rw [mem_iInter]
      exact mem
    rw [eq]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_const.inner continuous_id)
      continuous_const
  have inv (g : G) (y : E) (hy : y ∈ W) : π.act g y ∈ W := by
    refine mem.mpr fun k => ?_
    have r := (π.act g).inner_map_map (π.act (g⁻¹*k) x) y
    rw [← π.mul,mul_inv_cancel_left] at r
    exact r.trans (mem.mp hy _)
  apply LinearMap.ker_eq_bot.mp
  refine (h W cl inv).resolve_right fun t => ?_
  have z := mem.mp (show x ∈ W by rw [t]; exact Submodule.mem_top) 1
  rw [π.one,inner_self_eq_zero] at z
  exact hx z

theorem small [Small.{w} G] (h : π.Irreducible) (n : π.NontrivialAction) : Small.{w} E := by
  obtain ⟨g,x,a⟩ := n
  exact small_of_injective (π.orbitTests_injective h
    (show x ≠ 0 from fun e => a (by rw [e,map_zero])))

end Unitary

end QINilpotent.PaperI.Estimates
