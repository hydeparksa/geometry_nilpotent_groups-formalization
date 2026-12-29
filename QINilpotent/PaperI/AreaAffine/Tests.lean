module

public import QINilpotent.PaperI.AreaMoments.Recovery
public import QINilpotent.PaperI.EstimateFlux.Horizontal
public import QINilpotent.PaperI.EstimateFlux.First

/-! The first derivatives control uniform tests of zero mass and first moments. -/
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
variable [MeasurableSpace L] [BorelSpace L] {ρ : Measure L} [IsAddHaarMeasure ρ]

noncomputable def balanced (H : Stratified e δ i c) (ρ : Measure L) [IsAddHaarMeasure ρ] :
    Submodule ℝ (Kernel e) :=
  LinearMap.ker (massMap ρ) ⊓ ⨅ l : Dual ℝ V,
    LinearMap.ker (density ρ (generatorCoord H l).continuous)

theorem mem_balanced : φ ∈ balanced H ρ ↔ mass ρ φ = 0 ∧ FirstZero ρ H φ := by
  rw [balanced,Submodule.mem_inf,Submodule.mem_iInf]
  rfl

def FirstControl (H : Stratified e δ i c) (v : Basis ι ℝ V) (ρ : Measure L)
    (w : Family e μ) : Prop :=
  ∀ j, Tested (Square μ) ρ 1 (D (stratifiedLaw H) (i (v j)) w)

theorem FirstControl.fixed (h : FirstControl H v ρ w) (hφ : φ ∈ balanced H ρ) :
    Squares (fun n => w n φ) := by
  obtain ⟨hm,hz⟩ := (mem_balanced H).mp hφ
  obtain ⟨f,hf,eq⟩ := hz.left H v hm
  have hh (j : ι) := (tested_at (h j) (cancel_one_iff.mpr (hf j))).neg
  have hs := Squares.sum (f := fun j n => -D (stratifiedLaw H) (i (v j)) w n (f j))
    Finset.univ (fun j _ => hh j)
  simp only [D_apply,neg_neg,← _root_.map_sum,eq] at hs
  exact hs

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsAddHaarMeasure (ν.map e.exp.symm)]

theorem FirstControl.uniform (h : FirstControl H v (ν.map e.exp.symm) w) :
    UniformTests (balanced H (ν.map e.exp.symm)) w :=
  UniformTests.of_high (High.of_generators H (squareCosts μ) v (fun j => (h j).high))
    (fun _ hφ => h.fixed H v hφ)

end QINilpotent.PaperI.Areas
