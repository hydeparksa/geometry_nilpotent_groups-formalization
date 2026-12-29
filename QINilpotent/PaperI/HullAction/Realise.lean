module

public import QINilpotent.PaperI.HullClosure.Model
public import QINilpotent.PaperI.HullAction.Basic

/-! The action of the source group rebases the maps. Both evaluation and the logarithmic velocity are continuous on the compact hull. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

open Geometry

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
variable [IsTopologicalGroup G] [IsTopologicalGroup H]
    {B : Set G} {R : Set H} (T : Family e d B R)
variable {Ω : Type*} [TopologicalSpace Ω] (π : Ω ≃ₜ T.carrier)

namespace Family

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem based (ω : Ω) : (π ω).val 1 = 1 := (T.qi _ (π ω).property).based

theorem evaluation : Continuous (fun z : G × Ω => (π z.2).val z.1) :=
  (joint T.law T.out T.fits).comp ((π.continuous.comp continuous_snd).prodMk continuous_fst)

noncomputable def motion : Motion G Ω where
  act x ω := π.symm ⟨rebased (π ω).val x,T.shift _ (π ω).property x⟩
  one ω := by
    apply π.injective
    rw [π.apply_symm_apply]
    apply Subtype.ext
    ext x
    simp [rebased,T.based π]
  mul x y ω := by
    simp only [π.apply_symm_apply]
    apply congrArg π.symm
    exact Subtype.ext (rebase_twice _ _ _).symm
  cont := by
    have hc : Continuous (fun z : G × Ω => rebased (π z.2).val z.1) := by
      apply continuous_pi
      intro k
      exact (T.evaluation π).inv.mul
        ((T.evaluation π).comp ((continuous_fst.mul continuous_const).prodMk continuous_snd))
    exact π.symm.continuous.comp (hc.subtype_mk _)

theorem rebase (g : G) (ω : Ω) : (π ((T.motion π).act g ω)).val = rebased (π ω).val g := by
  simp only [motion,π.apply_symm_apply]

noncomputable def log (x : G) (ω : Ω) : M := d.exp.symm ((π ω).val x)

theorem log_cont : Continuous (Function.uncurry (T.log π)) :=
  d.exp.symm.continuous.comp (T.evaluation π)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem log_zero (ω : Ω) : T.log π 1 ω = 0 := by
  rw [log,T.based π,log_one]

theorem log_rule (g h : G) (ω : Ω) : T.log π (g*h) ω =
    d.product (T.log π g ω,T.log π h ((T.motion π).act g ω)) := by
  simp only [log,ExpChart.product,T.rebase π,rebased,d.exp.apply_symm_apply,
    mul_inv_cancel_left]

noncomputable def jet (ω : Ω) : L →L[ℝ] M :=
  fderiv ℝ (fun t : L => T.log π (e.exp t) ω) 0

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem formula (ω : Ω) :
    ∃ p : T.atlas.Param, ∀ t : L, ‖t‖ ≤ T.atlas.radius →
      T.log π (e.exp t) ω = Atlas.value e d p t := by
  obtain ⟨p,hp⟩ := T.fits _ (π ω).property 1
  refine ⟨p,fun t ht => ?_⟩
  simpa only [log,T.based π,inv_one,one_mul] using hp t ht

theorem jet_cont : Continuous (T.jet π) := by
  apply T.atlas.derivative_continuous T.law T.out
    (u := fun ω t => T.log π (e.exp t) ω) _ (T.formula π)
  intro t
  exact (T.log_cont π).comp (continuous_const.prodMk continuous_id)

end Family

end QINilpotent.PaperI.Hull
