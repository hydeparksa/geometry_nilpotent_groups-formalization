module

public import QINilpotent.PaperI.AreaAffine.Mass

/-! The translated smoothing kernel differs from its affine expansion by a balanced test. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {ι : Type*} [Fintype ι] (H : Stratified e δ i c) (v : Basis ι ℝ V)
    {w : Family e μ} {φ : Kernel e}

noncomputable def coord (j : ι) (g : G) : ℝ := v.coord j (H.first (e.exp.symm g))

omit [Fintype ι] in
theorem coord_continuous (j : ι) : Continuous (coord H v j) :=
  ((v.coord j).comp H.first).continuous_of_finiteDimensional.comp e.exp.symm.continuous

theorem sum_coord (g : G) (l : Dual ℝ V) :
    (∑ j, coord H v j g • (l (v j) : ℂ)) = generatorCoord H l (e.exp.symm g) := by
  let f : V →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap.comp l
  change (∑ j, v.repr (H.first (e.exp.symm g)) j • f (v j)) = f _
  simpa only [_root_.map_sum,map_smul] using congrArg f (v.sum_repr (H.first (e.exp.symm g)))

noncomputable def correction (φ : Kernel e) (g : G) : Kernel e :=
  translate (stratifiedLaw H) g φ + -φ +
    ∑ j, coord H v j g • testField (stratifiedLaw H) univ (i (v j)) φ

theorem bounded_correction {B : Set G} (hB : IsCompact B) (φ : Kernel e) :
    BoundedTests B (correction H v φ) :=
  ((translated_tests _ hB φ).add (BoundedTests.fixed B φ).neg).add
    (BoundedTests.sum Finset.univ fun j _ =>
      (BoundedTests.fixed B _).smul hB (coord_continuous H v j))

variable [MeasurableSpace L] [BorelSpace L] {ρ : Measure L} [IsAddHaarMeasure ρ]
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsAddHaarMeasure (ν.map e.exp.symm)]

theorem balanced_correction (φ : Kernel e) (g : G) :
    correction H v φ g ∈ balanced H (ν.map e.exp.symm) := by
  rw [mem_balanced,correction]
  constructor
  · change massMap (ν.map e.exp.symm) _ = 0
    simp only [map_add,map_neg,_root_.map_sum,map_smul,field_mass H,translate_mass,
      smul_zero,Finset.sum_const_zero,add_zero,add_neg_cancel]
  intro l
  simp only [map_add,map_neg,_root_.map_sum,map_smul,translate_moment H,
    generatorCoord_integrate H,smul_neg,Finset.sum_neg_distrib,add_neg_cancel_right]
  simp_rw [smul_comm (coord H v _ _),← Finset.smul_sum]
  rw [sum_coord H v]
  exact add_neg_cancel (mass (ν.map e.exp.symm) φ • generatorCoord H l (e.exp.symm g))

end QINilpotent.PaperI.Areas
