module

public import QINilpotent.PaperI.FibreCover.Raise

/-! The kernel has an exponential chart and a surjective continuous endomorphism is injective. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G N L M : Type*} [Group G] [TopologicalSpace G] [Group N] [TopologicalSpace N]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    (e : ExpChart G L) (d : ExpChart N M) {π : G →* N}

theorem match_ker (hc : Continuous π) :
    e.matches π.ker (LinearMap.ker (e.logHom d π hc).toLinearMap) := by
  intro x
  change π (e.exp x) = 1 ↔ e.logHom d π hc x = 0
  rw [← d.exp.injective.eq_iff (a := e.logHom d π hc x),d.zero,e.exp_logHom]

include e in
theorem injective_endo [FiniteDimensional ℝ L] (F : G →* G)
    (hc : Continuous F) (ho : Function.Surjective F) : Function.Injective F := by
  let A := (e.logHom e F hc).toLinearMap
  have ha : Function.Surjective A := by
    intro x
    obtain ⟨y,hy⟩ := ho (e.exp x)
    refine ⟨e.exp.symm y,e.exp.injective ?_⟩
    change e.exp (e.logHom e F hc (e.exp.symm y)) = _
    rw [e.exp_logHom,e.exp.apply_symm_apply,hy]
  have hi := LinearMap.injective_iff_surjective.mpr ha
  intro x y he
  apply e.exp.symm.injective
  apply hi
  change e.exp.symm (F (e.exp (e.exp.symm x))) = e.exp.symm (F (e.exp (e.exp.symm y)))
  rw [e.exp.apply_symm_apply,e.exp.apply_symm_apply,he]

end QINilpotent.PaperI.Geometry
