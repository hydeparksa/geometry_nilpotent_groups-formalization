module

public import QINilpotent.PaperI.FreeModel.Graph

/-! The universal property in exponential coordinates. A linear assignment
on the generators may be arbitrary, even when the target has smaller class. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}

structure Generator (e : ExpChart G L) (i : V →ₗ[ℝ] L) (c : ℕ) where
  central : CentralFiltration e c
  total : algebraSpan e i = ⊤
  maximal : Maximal V c (finrank ℝ L)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M}
variable {n : ℕ}

def lengthen (D : CentralFiltration d n) (le : n ≤ c) : CentralFiltration d c where
  smooth := D.smooth
  stage := D.stage
  start := D.start
  stop := bot_unique ((D.nested le).trans D.stop.le)
  nested := D.nested
  lower := D.lower

namespace Generator
variable (F : Generator e i c) (D : CentralFiltration d n) (le : n ≤ c) (j : V →ₗ[ℝ] M)

include F D le in
theorem extension :
    ∃ f : G →* H, Continuous f ∧ ∀ v, f (e.exp (i v)) = d.exp (j v) := by
  let _ := d.exp.symm.isEmbedding.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric H
  obtain ⟨A,mark,mul⟩ := graph_marking F.central (lengthen D le) F.total F.maximal j
  let f : G →* H := {
    toFun x := d.exp (A (e.exp.symm x))
    map_one' := by rw [e.exp.symm_apply_eq.mpr e.zero.symm,map_zero,d.zero]
    map_mul' x y := by
      obtain ⟨u,rfl⟩ := e.exp.surjective x
      obtain ⟨v,rfl⟩ := e.exp.surjective y
      simp only [ExpChart.product] at mul
      rw [mul u v,e.exp.symm_apply_apply,e.exp.symm_apply_apply,d.exp.apply_symm_apply] }
  refine ⟨f,d.exp.continuous.comp (A.continuous_of_finiteDimensional.comp e.exp.symm.continuous),?_⟩
  intro v
  change d.exp (A (e.exp.symm (e.exp (i v)))) = _
  rw [e.exp.symm_apply_apply,mark]

noncomputable def hom : G →* H := (F.extension D le j).choose

theorem cont : Continuous (F.hom D le j) := (F.extension D le j).choose_spec.1

theorem hom_lift (v : V) : F.hom D le j (e.exp (i v)) = d.exp (j v) :=
  (F.extension D le j).choose_spec.2 v

end Generator

end QINilpotent.PaperI.Geometry.Free
