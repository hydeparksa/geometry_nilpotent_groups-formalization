module

public import QINilpotent.PaperI.EstimateOperator.Grade
public import QINilpotent.PaperI.EstimateConvolution.Scale
public import QINilpotent.PaperI.EstimateRaw.Scale

/-! Realisation of a formal operator on kernels and on the corresponding
weak families. Reversal of the word order is part of transposition. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace Operator
open FreeAlgebra (lift lift_ι_apply)
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c) {ι : Type*} (X : ι → L)

noncomputable def onS (C : CentralFiltration e c) (X : ι → L) :
    Operator ι →ₐ[ℝ] (𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ)) :=
  lift ℝ (fun i => leftS C (X i))

noncomputable def onK (law : smoothLaw e) (X : ι → L) :
    Operator ι →ₐ[ℝ] End ℝ (Kernel e) :=
  lift ℝ (fun i => testField law univ (X i))

theorem onS_letter (j : ι) : onS C X (FreeAlgebra.ι ℝ j) = leftS C (X j) :=
  lift_ι_apply _ _

omit [FiniteDimensional ℝ L] in
theorem onK_letter (law : smoothLaw e) (j : ι) :
    onK law X (FreeAlgebra.ι ℝ j) = testField law univ (X j) := lift_ι_apply _ _

theorem onS_test (P : Operator ι) (φ : Kernel e) :
    onS C X P (asSchwartz φ) = asSchwartz (onK C.smooth X P φ) := by
  induction P using FreeAlgebra.induction generalizing φ with
  | grade0 t =>
    rw [AlgHom.commutes,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one,smul_apply,LinearMap.smul_apply,asSchwartz_smul]
    rfl
  | grade1 i => rw [onS_letter,onK_letter X C.smooth,leftS_test]
  | mul P Q ih jh =>
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,jh,ih]
  | add P Q ih jh => rw [map_add,map_add,add_apply,LinearMap.add_apply,ih,jh,asSchwartz_add]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def onD (law : smoothLaw e) (X : ι → L) (μ : Measure Ω) :
    Operator ι →ₐ[ℝ] End ℝ (Family e μ) :=
  lift ℝ (fun i => D law (X i))

omit [FiniteDimensional ℝ L] in
theorem onD_test (law : smoothLaw e) (P : Operator ι) :
    onD law X μ P = act μ (onK law X (adj P)) := by
  induction P using FreeAlgebra.induction with
  | grade0 t =>
    rw [adj_constant,AlgHom.commutes,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one,map_smul,act_one]
  | grade1 i =>
    rw [adj_letter,map_neg,onK_letter]
    exact lift_ι_apply (fun i => D law (X i)) i
  | mul P Q ih jh => rw [map_mul,adj_mul,map_mul,act_mul,ih,jh]
  | add P Q ih jh => rw [map_add,map_add,map_add,map_add,ih,jh]

theorem onD_realised {u : Family e μ} {W : Raw L Ω} (h : Realised u W)
    (P : Operator ι) :
    Realised (onD C.smooth X μ P u) (pre (onS C X (adj P)) W) := by
  intro n φ
  rw [onD_test X C.smooth,act_apply]
  simp only [pre_apply,onS_test]
  exact h n _

end Operator

end QINilpotent.PaperI.Estimates
