module

public import QINilpotent.PaperI.EstimateRaw.Field
public import QINilpotent.PaperI.EstimateHeat.Word

/-! Transposing finite words with random coefficients. Only their
individual polynomial moment bounds enter. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

open Scaling Operator Heat
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] {ν : Measure L} {W U : Raw L Ω}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} [BorelSpace L] [IsAddHaarMeasure ν]
    (H : Stratified e δ i c)
    {ι κ : Type*} {Y : Ω → ι → L}

namespace Heat

omit [MeasurableSpace L] [BorelSpace L] [MeasurableSpace Ω] in
theorem applied_mul (C : CentralFiltration e c) (P Q : Operator ι) :
    applied C Y (P*Q) W = applied C Y Q (applied C Y P W) := by
  funext n ω
  apply ContinuousLinearMap.ext
  intro f
  simp only [applied,ContinuousLinearMap.comp_apply,map_mul,mul_apply_eq_comp]

noncomputable def action (C : CentralFiltration e c) (Y : Ω → ι → L) (W : Raw L Ω) :
    Operator ι →ₗ[ℝ] Raw L Ω where
  toFun P := applied C Y P W
  map_add' P Q := by
    funext n ω
    apply ContinuousLinearMap.ext
    intro f
    simp only [applied,ContinuousLinearMap.comp_apply,map_add,add_apply,Pi.add_apply]
  map_smul' t P := by
    funext n ω
    apply ContinuousLinearMap.ext
    intro f
    simp only [applied,ContinuousLinearMap.comp_apply,map_smul,smul_apply,Pi.smul_apply,
      RingHom.id_apply]

end Heat

variable [IsProbabilityMeasure μ]

theorem RawHigh.operator (h : RawHigh e μ (Square μ) ν W)
    (hy : ∀ j, PolyMoments μ (fun ω => Y ω j)) (P : Operator ι) :
    RawHigh e μ (Square μ) ν (applied H.central Y P W) := by
  induction P using FreeAlgebra.induction generalizing W with
  | grade0 t =>
    have eq : applied H.central Y (algebraMap ℝ _ t) W = t • W := by
      funext n ω
      apply ContinuousLinearMap.ext
      intro f
      simp only [applied,ContinuousLinearMap.comp_apply,map_one,
        Algebra.algebraMap_eq_smul_one,smul_apply,map_smul,Pi.smul_apply]
      rfl
    rw [eq]
    exact h.scale t
  | grade1 i =>
    have eq : applied H.central Y (FreeAlgebra.ι ℝ i) W =
        randomField H.central (fun ω => Y ω i) W := by
      funext n ω
      simp only [applied,onS_letter,randomField]
    rw [eq]
    exact h.random H (hy i)
  | mul P Q ih jh =>
    rw [applied_mul]
    exact jh (ih h)
  | add P Q ih jh =>
    change RawHigh _ _ _ _ (action H.central Y W (P+Q))
    rw [map_add]
    exact (ih h).add (jh h)

end QINilpotent.PaperI.Estimates
