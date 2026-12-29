module

public import QINilpotent.PaperII.AuditExamples.Layers

/-! The images of the two generators determine all brackets in a target of step at most three. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff

abbrev full : Plane →ₗ[ℝ] Plane := LinearMap.id

abbrev single : Plane →ₗ[ℝ] ℝ := LinearMap.fst _ _ _

theorem full_surj : Function.Surjective full := Function.surjective_id

theorem single_surj : Function.Surjective single := fun t => ⟨(t,0),rfl⟩

theorem free_layers : Layers (e full) (incl Plane) (layers Plane) 3 := grading full full_surj

theorem engel_layers : Layers (e single) (incl ℝ) (layers ℝ) 3 := grading single single_surj

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}
    (C : CentralFiltration d 3) (f : Plane →ₗ[ℝ] M)

noncomputable def generator (d : ExpChart H M) (f : Plane →ₗ[ℝ] M) := d.ad (f X) (f Y)

theorem xy_coordinates (x : Plane) : x = x.1 • X + x.2 • Y := by
  ext <;> simp [X,Y]

include C

theorem area_bracket (x y : Plane) :
    d.ad (f x) (f y) = area x y • generator d f := by
  rw [xy_coordinates x,xy_coordinates y]
  simp only [map_add,map_smul,add_apply,smul_apply,ExpChart.ad_self C.smooth,
    ExpChart.ad_skew C.smooth (f Y) (f X),smul_zero,zero_add,add_zero]
  simp only [area,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,X,Y,
    smul_eq_mul,mul_one,mul_zero,zero_add,add_zero,smul_smul,smul_neg,sub_smul,generator]
  rw [mul_comm y.1 x.2,mul_comm y.2 x.1]
  abel

theorem central (x y : M) : d.ad x (d.ad y (generator d f)) = 0 := by
  have m : f Y ∈ C.stage 0 := by rw [C.start]; exact Submodule.mem_top
  have z := C.lower x (C.lower y (C.lower (f X) m))
  rw [show 0 + 1 + 1 + 1 = 3 from rfl,C.stop,Submodule.mem_bot] at z
  exact z

end QINilpotent.PaperII.Audit.Examples
