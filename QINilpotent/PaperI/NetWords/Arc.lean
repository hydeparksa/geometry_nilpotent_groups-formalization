module

public import QINilpotent.PaperI.NetWords.Segment

/-! The speed estimate depends linearly on the size of the new letter and is independent of the starting point. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    [IsIsometricSMul G G]
variable {Ω E : Type*} [NormedAddCommGroup E]
variable {K : ℝ≥0} {f : Ω → E → G → V}
    (ctrl : Controlled (fun ω (p : E × L) => f ω p.1 (e.exp p.2)))
    (lip : ∀ ω x, LipschitzWith K (f ω x))
    {g : Ω → E → G} {v : Ω → E → V}
    (base : Controlled (fun ω x => e.exp.symm (g ω x))) (lettr : Controlled v)

include H lip lettr

theorem segment_speed (g : Ω → E → G) :
    SegmentSpeed (fun ω x => f ω x ∘ path H.horizontal (g ω x) (v ω x)) := by
  obtain ⟨C,hC⟩ := lift_bound H.horizontal
  obtain ⟨k,_,b⟩ := lettr.size
  refine ⟨k+1,?_⟩
  filter_upwards [b,eventually_ge_atTop ((K:ℝ)*C)] with R h hR ω x hx
  let L := nnDist 1 (H.horizontal.lift (v ω x))
  have hl : LipschitzWith L (path H.horizontal (g ω x) (v ω x)) := by
    have hh := (H.horizontal.lines ⊤).lip ⟨v ω x,Submodule.mem_top⟩
    simpa only [Horizontal.lines,one_smul,one_mul,L,Function.comp_def] using!
      (isometry_mul_left (g ω x)).lipschitzWith.comp hh
  refine ⟨_,(lip ω x).comp hl,?_⟩
  rw [NNReal.coe_mul,pow_succ,mul_comm (R^k)]
  exact (mul_le_mul_of_nonneg_left (hC (v ω x)) K.coe_nonneg).trans
    (by
      rw [← mul_assoc]
      exact mul_le_mul hR (h ω x hx) (norm_nonneg _)
        ((mul_nonneg K.coe_nonneg C.coe_nonneg).trans hR))

include ctrl base in
theorem controlled_segment_arc :
    Controlled (fun ω x => e.exp.symm (arc H (f ω x ∘ path H.horizontal (g ω x) (v ω x)) 1)) :=
  controlled_arc H (controlled_segment H ctrl base lettr) (segment_speed H lip lettr g)

end QINilpotent.PaperI.Geometry
