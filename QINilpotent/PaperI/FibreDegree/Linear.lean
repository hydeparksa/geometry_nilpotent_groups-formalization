module

public import QINilpotent.PaperI.FibreDegree.Compare

/-! On the relation subgroup the logarithm of the lift is linear. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {π : G →* N} (h : Flow.Graded d j e i π LinearMap.id)
variable {F : G → N} (hf : LipschitzWith K F)
    (one : F 1 = 1) (left : ∀ a, π a = 1 → ∀ x, F (a*x) = F a * F x)
    [FiniteDimensional ℝ L]

include H h hf one left in
omit [IsTopologicalGroup N] in
theorem linear_fibre :
    ∃ A : L →ₗ[ℝ] M, ∀ x, π (e.exp x) = 1 → d.exp.symm (F (e.exp x)) = A x := by
  let R : π.ker →* N := {
    toFun x := F x
    map_one' := one
    map_mul' x y := left x x.property y }
  have hc : Continuous R := hf.continuous.comp continuous_subtypeVal
  let W := LinearMap.ker (e.logHom d π h.cont).toLinearMap
  let q := (match_ker e d h.cont).restrict H.smooth
  obtain ⟨p,hp⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨(q.logHom d R hc).toLinearMap.comp p,fun x he => ?_⟩
  let w : W := ⟨x,(match_ker e d h.cont x).mp he⟩
  have hw : p x = w := LinearMap.congr_fun hp w
  rw [LinearMap.comp_apply,hw]
  rfl

end QINilpotent.PaperI.Geometry
