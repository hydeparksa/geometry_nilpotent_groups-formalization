module

public import QINilpotent.PaperI.BoxSymbol.Equations

/-! At a scalar character the commutator vanishes. Every real reading of the first component therefore lies in the top layer. -/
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

theorem sample_top (l : Dual ℝ ℂ) : Cones.sample F l ∈ f.layer 1 := by
  apply f.first_le
  rw [← f.first_eq]
  apply f.leading.mem_first.mpr
  intro x y
  apply (evalEquiv ℝ Z).injective
  refine LinearMap.ext fun p => ?_
  change p (f.leading.T (Cones.sample F l) x y) = p 0
  rw [← Cones.commutator h.contact]
  simp only [scalars,LinearMap.smul_apply,one_apply_eq_self,smul_eq_mul]
  rw [mul_left_comm,sub_self,map_zero,map_zero]

theorem top (p : Dual ℝ V) : F.u (p.comp (piece f 1)) = F.u p := by
  apply (evalEquiv ℝ ℂ).injective
  refine LinearMap.ext fun l => ?_
  change l (F.u _) = l (F.u _)
  rw [← Cones.sample_apply,← Cones.sample_apply,LinearMap.comp_apply,piece_self f (h.sample_top l)]

theorem square (k : V) (hk : k ∈ f.layer (1/2)) (p : Dual ℝ V) : ξ k * F.u p = 0 := by
  have g := h.half k hk p
  rw [h.top] at g
  exact g

end BoxSystem

end QINilpotent.PaperI.Geometry
