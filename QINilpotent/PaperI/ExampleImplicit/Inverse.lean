module

public import QINilpotent.PaperI.ExampleImplicit.Smooth

/-! The inverse of a small Lipschitz perturbation of the identity is a smooth fixed point. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Implicit
open Module Set Filter Topology
open scoped ContDiff
open scoped NNReal
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

noncomputable def back (u : E → E) (z : E) := point (fun x => z-u x)

variable {u : E → E} (h : Small u)
include h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Small.reverse (z : E) : Small (fun x => z-u x) := by
  obtain ⟨K,hK,hl⟩ := h
  refine ⟨K,hK,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_sub_left]
  exact hl.dist_le_mul _ _

theorem back_left (x : E) : back u (x+u x) = x :=
  unique (h.reverse _) (by simp)

theorem back_right (z : E) : back u z + u (back u z) = z :=
  (sub_eq_iff_eq_add.mp (show z - u (back u z) = back u z from eq (h.reverse z))).symm

theorem back_smooth (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (back u) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact smooth (f := fun z x => z-u x) (Eventually.of_forall h.reverse)
    (contDiffAt_fst.sub (hu.contDiffAt.comp _ contDiffAt_snd))

end QINilpotent.PaperI.Examples.Implicit
