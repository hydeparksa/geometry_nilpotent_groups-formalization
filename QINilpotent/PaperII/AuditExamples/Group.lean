module

public import QINilpotent.PaperII.AuditExamples.Law

/-! The polynomial law in the preceding lemma defines a topological group. The chosen coordinates are exponential since lines are one-parameter subgroups. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (q : Plane →ₗ[ℝ] Z)

@[ext] structure G (q : Plane →ₗ[ℝ] Z) where
  coord : L Z

noncomputable instance G.group : Group (G q) where
  one := ⟨0⟩
  mul x y := ⟨mul q x.coord y.coord⟩
  inv x := ⟨-x.coord⟩
  mul_assoc _ _ _ := G.ext (assoc q _ _ _)
  one_mul _ := G.ext (left_unit q _)
  mul_one _ := G.ext (right_unit q _)
  inv_mul_cancel _ := G.ext (left_inv q _)

instance G.topology : TopologicalSpace (G q) := TopologicalSpace.induced G.coord inferInstance

def chart : L Z ≃ₜ G q where
  toFun := G.mk
  invFun := G.coord
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_id
  continuous_invFun := continuous_induced_dom

theorem smooth : ContDiff ℝ ∞ (fun p : L Z × L Z => mul q p.1 p.2) := by
  have sm : ContDiff ℝ ∞ q := q.toContinuousLinearMap.contDiff
  unfold mul correction area
  fun_prop

instance G.topGroup : IsTopologicalGroup (G q) where
  continuous_mul := (chart q).continuous.comp
    ((smooth q).continuous.comp (((chart q).symm.continuous.comp continuous_fst).prodMk
      ((chart q).symm.continuous.comp continuous_snd)))
  continuous_inv := (chart q).continuous.comp (chart q).symm.continuous.neg

noncomputable def e : ExpChart (G q) (L Z) where
  exp := chart q
  zero := rfl
  line x s t := G.ext (line q x s t)
  smooth := (smooth q).differentiable (by simp) _

theorem product (x y : L Z) :
    (e q).exp x * (e q).exp y = (e q).exp (mul q x y) := rfl

theorem inverse (x : L Z) : ((e q).exp x)⁻¹ = (e q).exp (-x) := rfl

end QINilpotent.PaperII.Audit.Examples
