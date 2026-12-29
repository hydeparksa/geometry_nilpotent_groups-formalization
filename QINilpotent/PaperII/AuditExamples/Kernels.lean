module

public import QINilpotent.PaperII.AuditExamples.Quotient
public import QINilpotent.PaperII.Shared.Examples

/-! The model tensors in §1 are the actual triple brackets of the two groups. Their kernels are therefore the claimed ones. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff



variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (q : Plane →ₗ[ℝ] Z)

theorem tensor (x y z : Plane) :
    (e q).ad (incl Z x) ((e q).ad (incl Z y) (incl Z z)) = third Z ((model q).T x y z) := by
  rw [triple,map_smul]
  rfl

theorem triple_zero (x y z : Plane) :
    (e q).ad (incl Z x) ((e q).ad (incl Z y) (incl Z z)) = 0 ↔ (model q).T x y z = 0 := by
  rw [tensor]
  constructor
  · intro h
    exact congrArg (fun u : L Z => u.2.2) h
  · intro h
    rw [h,map_zero]

theorem engel_kernels : let _ := engel_layers.metric;
    engel_layers.stratified.tensor.common = ⊥ ∧
    engel_layers.stratified.tensor.first = Submodule.span ℝ ({Y} : Set Plane) := by
  let _ := engel_layers.metric
  constructor
  · apply bot_unique
    intro x h
    have p : x ∈ engel.common := fun y z => (triple_zero single _ _ _).mp (h y z)
    rwa [engel_common] at p
  ext x
  rw [Triple.mem_first,Submodule.mem_span_singleton]
  constructor
  · intro h
    have p : x ∈ engel.first := engel.mem_first.mpr fun y z => (triple_zero single _ _ _).mp (h y z)
    have z := (engel_first x).mp p
    exact ⟨x.2,by ext <;> simp [Y,z]⟩
  rintro ⟨s,rfl⟩ y z
  exact (triple_zero single _ _ _).mpr (engel.mem_first.mp ((engel_first (s • Y)).mpr (by simp [Y])) y z)

theorem engel_not_first : let _ := engel_layers.metric;
    engel_layers.stratified.tensor.first ≠ ⊥ := by
  let _ := engel_layers.metric
  intro _ h
  have z := Submodule.span_singleton_eq_bot.mp (engel_kernels.2.symm.trans h)
  simp [Y] at z

end QINilpotent.PaperII.Audit.Examples
