module

public import QINilpotent.PaperI.BoxSymbol.Top

/-! Only half-weight letters can detect the last slot of a top vector. Both possibilities for the scalar frequency on such a letter give zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
variable {f} {F : Components V Z ℂ} {ξ : V →ₗ[ℝ] ℂ}
namespace BoxSystem
variable (h : BoxSystem f F (scalars ξ))
include h

theorem half_zero (a k : V) (hk : k ∈ f.layer (1/2)) (p : Dual ℝ Z) :
    F.u (p.comp (f.leading.T a k)) = 0 := by
  rcases eq_or_ne (ξ k) 0 with hz|hn
  · have g := h.contact.1 a k p
    simpa only [scalars,hz,zero_smul,LinearMap.zero_apply,zero_add] using g
  · exact (mul_eq_zero.mp (h.square k hk _)).resolve_left hn

theorem sample_common (l : Dual ℝ ℂ) : Cones.sample F l ∈ τ.common := by
  rw [← f.common_eq]
  suffices Flag.Frame.turn f.leading.T (Cones.sample F l) = 0 from
    fun x y => LinearMap.congr_fun (LinearMap.congr_fun this x) y
  refine f.e.ext fun i => f.e.ext fun j => ?_
  change f.leading.T (f.e i) (f.e j) (Cones.sample F l) = 0
  rcases (f.bounds j).1.eq_or_lt with he|lt
  · apply (evalEquiv ℝ Z).injective
    refine LinearMap.ext fun p => ?_
    change p (f.leading.T (f.e i) (f.e j) _) = p 0
    have g := h.half_zero (f.e i) (f.e j) (f.in_layer he.symm) p
    rw [← LinearMap.comp_apply,Cones.sample_apply,g,map_zero,map_zero]
  · rw [f.leading_layers (f.in_layer rfl) (f.in_layer rfl) (h.sample_top l),
      ite_eq_right (by linarith [(f.bounds i).1])]

end BoxSystem

end QINilpotent.PaperI.Geometry
