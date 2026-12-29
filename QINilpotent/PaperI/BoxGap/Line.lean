module

public import QINilpotent.PaperI.BoxGap.Uniform

/-! On a matching generator the diagonal coordinate is read exactly, even in weight one. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {D : Dilations G} (P : Horizontal e D V)
variable [Fintype ι] [FiniteDimensional ℝ V]
    {F : G → V} {A : V ≃ₗ[ℝ] V} {K : ℝ} {d t : ℝ}

variable {f P}

omit [FiniteDimensional ℝ V] [Fintype ι] in
theorem Model.line_of_ne (m : Model f P K F A) (hs : s ≠ 1) (x : V) :
    piece f s (clean f (F (P.lift x))) = clean f (piece f s (A x)) := by
  have ht := m.top (P.lift x)
  rw [Horizontal.lift,P.proj] at ht
  have h := piece_layer f s ht
  rw [ite_eq_right (Ne.symm hs),map_sub,sub_eq_zero] at h
  rw [(clean_block f).piece_apply,Horizontal.lift,h]

omit [FiniteDimensional ℝ V] [Fintype ι] in
theorem Model.matching (m : Model f P K F A) (hx : x ∈ f.layer s) :
    piece f s (clean f (F (P.lift x))) = targetBlock f A x := by
  rw [targetBlock,LinearMap.comp_apply,blocks_apply _ _ hx,LinearEquiv.coe_toLinearMap]
  by_cases hs : s = 1
  · subst s
    rw [m.line x hx,(clean_block f).piece_apply]
  exact m.line_of_ne hs x

end QINilpotent.PaperI.Geometry
