module

public import QINilpotent.PaperI.EstimatePotential.Growth
public import QINilpotent.PaperII.Volume.Haar

/-! Fixed-order realisation on a list, including the choice of grading
and base for a free list whose weights are commensurable. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Potential
open Transfer Areas Mark

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {ι : Type*} [Fintype ι] {w : ι → ℕ} {a : ι → ℝ}
    (H : Stratified e δ i c) (A : GradedScale e) (v : Basis ι ℝ V)
    (eig : ∀ j r, A.act r (i (v j)) = r^w j • i (v j))
    {σ : DyadicLaw G} (l : Transfer.Letters σ e (i ∘ v) a)
    {t : ℝ} (weights : ∀ j, a j = t * w j)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace G] [BorelSpace G] (ρ : Measure G) [IsHaarMeasure ρ]
    [MeasurableSpace L] [BorelSpace L] {f : G → Hilbert μ} (hf : Continuous f)
    {d : ℝ} (h : BoxCost d (sample σ f)) (J : ℝ) (ht : 0 < t)

include H eig l weights h in
theorem of_list :
    ∃ W : Raw L Ω, ExactScale A (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ht)
      ((2:ℝ)^J) W ∧ FixedOrder μ W ∧
      Realised (atHeight J (Areas.paired (e := e) ρ (sample σ f) (sample_cont σ hf))) W := by
  let : IsAddHaarMeasure (ρ.map e.exp.symm) := haar_log e δ ρ H.smooth
  have hq := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ht
  obtain ⟨C,b,bo⟩ := growth A hq (act H A v eig l weights) h
  rw [sample_eq H A v eig l weights ρ hf]
  exact exactProfile ρ A hq J hf bo

open Geometry.Free

theorem free (F : Model V c) [MeasurableSpace F.G] [BorelSpace F.G]
    [MeasurableSpace F.L] [BorelSpace F.L] (ρ : Measure F.G) [IsHaarMeasure ρ]
    (v : Basis ι ℝ V) (w : ι → ℕ) (hw : ∀ j, 0 < w j) (ht : 0 < t)
    {σ : DyadicLaw F.G} (l : Transfer.Letters σ F.e (F.i ∘ v) a)
    (weights : ∀ j, a j = t * w j) {f : F.G → Hilbert μ} (hf : Continuous f)
    (h : BoxCost d (sample σ f)) (J : ℝ) :
    ∃ (A : GradedScale F.e) (W : Raw F.L Ω), (∀ j r, A.act r (F.i (v j)) = r^w j • F.i (v j)) ∧
      ExactScale A (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ht) ((2:ℝ)^J) W ∧
      FixedOrder μ W ∧ Realised (atHeight J (Areas.paired (e := F.e) ρ (sample σ f) (sample_cont σ hf))) W := by
  obtain ⟨A,ha⟩ := free_scale F v w hw
  obtain ⟨W,hs,ho,hr⟩ := of_list F.H A v (fun j r => ha r j) l weights ρ hf h J ht
  exact ⟨A,W,fun j r => ha r j,hs,ho,hr⟩

end Potential

end QINilpotent.PaperI.Estimates
