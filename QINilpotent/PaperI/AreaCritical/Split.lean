module

public import QINilpotent.PaperI.AreaCritical.Reindex

/-! When every derivative splits, the affine term is absorbed in the compact square error. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak
open Estimates Transfer Areas Measure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {Y Z : L} {a s : ℝ} {x : Hilbert μ} {f : G → Hilbert μ}
    {p d : ℕ → Hilbert μ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} (H : Stratified e δ i c)
    {ι : Type*} [Fintype ι] (v : Basis ι ℝ V)

variable {A : ι → ℕ → Hilbert μ} {F : ℕ → G → Hilbert μ}

theorem Approximation.compact (k : Approximation H v σ S F A)
    (b : ∀ j, Squares (A j)) : CompactError σ S F := by
  obtain ⟨x,hx,d⟩ := k.error
  refine ⟨_,hx,fun B hB => ?_⟩
  obtain ⟨M,hM,he⟩ := d B hB
  choose C hC using fun j => hB.exists_bound_of_continuousOn (coord_continuous H v j).continuousOn
  have hh := Squares.sum (f := fun j n => C j • |A j n|) Finset.univ
    (fun j _ => (b j).abs.smul _)
  refine ⟨_,hh.add hM,fun n g hg => ?_⟩
  have hl : |linearPart H v A n g| ≤ ∑ j, C j • |A j n| := by
    classical
    unfold linearPart
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert j u hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj]
      refine (abs_add_le _ _).trans (add_le_add ?_ ih)
      rw [abs_smul_eq]
      exact smul_le_smul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hC j g hg)
        (abs_nonneg _)
  rw [add_assoc]
  have hv := (abs_add_le _ _).trans (add_le_add hl (he n g hg))
  rwa [remainder,add_sub_cancel] at hv

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsInvInvariant ν] [IsProbabilityMeasure μ] [MeasurableSpace L] [BorelSpace L]
    [IsAddHaarMeasure (ν.map e.exp.symm)]
    {C q : ℝ} (P : Spatial S) (h : Shrinks σ e C q)

variable {hs : S.Strong}
include P h in
theorem split_compact (hp : 0 < s) (hf : Continuous f) (ha : Scaling.Additive S f)
    (hB : BoxCost a (sample σ f))
    (hd : ∀ j, SplitDerivative ν σ hs (stratifiedLaw H) (i (v j))
      (paired ν (normalised σ s f) (normalised_cont σ s hf))) :
    CompactError σ S (normalised σ s f) := by
  obtain ⟨A,k,b⟩ := affine_approximation H v P h hp hf ha hB (fun j => Or.inr (hd j))
  exact k.compact H v (fun j => b j (hd j))

end QINilpotent.PaperI.Areas
