module

public import QINilpotent.PaperI.AreaCurl.Estimate

/-! Insertion and recovery of a single derivative. Individual high estimates also suffice for the joint assertion. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G L V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {H : Stratified e δ i c} {σ : DyadicLaw G} [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsFiniteMeasureOnCompacts ν] [MeasurableSpace L]
    {Y Z : L} {s d : ℝ} {F K F' K' : G → Ω → ℝ}


namespace Curl

theorem on_left {f : G → Hilbert μ} (hf : Continuous f) (he : ∀ g, ⇑(f g) =ᵐ[μ] F g)
    (h : High (Square μ) (ν.map e.exp.symm)
      (D (stratifiedLaw H) Z (atHeight s (paired ν (sample σ f) (sample_cont σ hf))))) :
    Curl H ν σ μ Y Z s d F (fun _ _ => 0) := by
  refine ⟨_,fun _ _ => 0,sample_cont σ hf,fun _ => continuous_const,
    fun _ _ => he _,fun _ _ => Lp.coeFn_zero _ _ _,?_⟩
  rw [paired_zero,show atHeight d (0 : Estimates.Family e μ) = 0 from map_zero (heightMap _ _ _),
    map_zero,sub_zero]
  exact h

theorem recover (h : Curl H ν σ μ Y Z s d (fun _ _ => 0) K)
    {f : G → Hilbert μ} (hf : Continuous f) (he : ∀ g, ⇑(f g) =ᵐ[μ] K g) :
    High (Square μ) (ν.map e.exp.symm)
      (D (stratifiedLaw H) Y (atHeight d (paired ν (sample σ f) (sample_cont σ hf)))) := by
  obtain ⟨A,B,hc,hb,u,v,p⟩ := h
  have ea : paired (e := e) ν A hc = 0 :=
    (paired_congr (U := fun _ _ => (0 : Hilbert μ)) (hU := fun _ => continuous_const)
      fun n g => Lp.ext ((u n g).trans (Lp.coeFn_zero _ _ _).symm)).trans paired_zero
  have eb : paired (e := e) ν B hb = paired ν (sample σ f) (sample_cont σ hf) :=
    paired_congr fun n g => Lp.ext ((v n g).trans (he _).symm)
  rw [ea,eb,show atHeight s (0 : Estimates.Family e μ) = 0 from map_zero (heightMap _ _ _),
    map_zero,zero_sub] at p
  simpa only [neg_neg] using p.neg (squareCosts μ)

variable [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure (ν.map e.exp.symm)]

theorem of_paid (h : Paid e ν σ μ s F) (k : Paid e ν σ μ d K) :
    Curl H ν σ μ Y Z s d F K := by
  obtain ⟨A,hc,u,p⟩ := h
  obtain ⟨B,hb,v,q⟩ := k
  exact ⟨A,B,hc,hb,u,v,(p.derivative (squareCosts μ) H Z).sub (squareCosts μ)
    (q.derivative (squareCosts μ) H Y)⟩

theorem sum {ι : Type*} (p : Finset ι) {U W : ι → G → Ω → ℝ}
    (h : ∀ j ∈ p, Curl H ν σ μ Y Z s d (U j) (W j)) :
    Curl H ν σ μ Y Z s d (fun g ω => ∑ j ∈ p, U j g ω) (fun g ω => ∑ j ∈ p, W j g ω) := by
  classical
  induction p using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact of_paid .zero .zero
  | insert j p hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hc => h _ (Finset.mem_insert_of_mem hc))

end Curl

end QINilpotent.PaperI.Areas
