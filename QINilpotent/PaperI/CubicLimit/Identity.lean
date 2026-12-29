module

public import QINilpotent.PaperI.CubicLimit.First

/-! Lifting the first projection of a word returns its original endpoint. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]

theorem projected_arc (x : G) (v : V) :
    arc H (H.horizontal.p ∘ path H.horizontal x v) 1 = H.horizontal.lift v := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨_,hp⟩ := H.horizontal.proj_lip
  obtain ⟨_,hx⟩ := path_lip H.horizontal x v
  obtain ⟨_,hy⟩ := path_lip H.horizontal 1 v
  obtain ⟨one,⟨_,hl⟩,k⟩ := arc_spec H (hp.comp hx)
  have he := lifts_eq H hl hy (by simp [one,path,Horizontal.lift,e.zero])
    (fun t => by
      simp only [k,Function.comp_apply,path,H.horizontal.add,H.horizontal.one,zero_smul,
        Horizontal.lift,map_zero,e.zero,mul_one,zero_add,add_sub_cancel_left])
  rw [he,path,one_mul,one_smul]

theorem projected_travel (w : List V) :
    travel H H.horizontal.p w = wordPoint H w := by
  induction w with
  | nil => rfl
  | cons v w ih => rw [travel,wordPoint,ih,projected_arc]

end QINilpotent.PaperI.Geometry
