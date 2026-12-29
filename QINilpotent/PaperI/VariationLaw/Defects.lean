module

public import QINilpotent.PaperI.VariationLaw.Conjugation

/-! Polynomial defects after division by the small parameter. At zero they are the linear adjoint transport terms. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (R : Triple V Z)

noncomputable def defect₂ (ε : ℝ) (v p q : V) :=
  -cross R v p + (ε/2) • cross R p q

noncomputable def defect₃ (ε : ℝ) (v p q : V) (w y : V →L[ℝ] Z) :=
  -w v + (1/2:ℝ) • cross R v p v + (ε/2) • (y p - (w - cross R v p) q) +
    (ε^2/12) • cross R p q (p-q)

theorem zero₂ (v p q : V) : defect₂ R 0 v p q = -cross R v p := by simp [defect₂]

theorem zero₃ (v p q : V) (w y : V →L[ℝ] Z) :
    defect₃ R 0 v p q w y = -w v + (1/2:ℝ) • cross R v p v := by simp [defect₃]

variable {I : Type*} [TopologicalSpace I] {ε : I → ℝ} {v p q : I → V} {w y : I → V →L[ℝ] Z}

theorem continuous₂ (he : Continuous ε) (hv : Continuous v) (hp : Continuous p)
    (hq : Continuous q) : Continuous (fun i => defect₂ R (ε i) (v i) (p i) (q i)) := by
  unfold defect₂
  fun_prop

theorem continuous₃ (he : Continuous ε) (hv : Continuous v) (hp : Continuous p)
    (hq : Continuous q) (hw : Continuous w) (hy : Continuous y) :
    Continuous (fun i => defect₃ R (ε i) (v i) (p i) (q i) (w i) (y i)) := by
  unfold defect₃
  fun_prop

end QINilpotent.PaperI.Geometry.Variation
