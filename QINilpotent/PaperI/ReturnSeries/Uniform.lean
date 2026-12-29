module

public import QINilpotent.PaperI.ReturnWindow.Power

/-! A uniform summation criterion for the zero endpoint. The moment constants control every finite sum while the Hilbert tails are uniformly small. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : ℕ → ℕ → Hilbert μ} {w : ℕ → Hilbert μ} {q : ℝ}

structure UniformSeries (u : ℕ → ℕ → Hilbert μ) : Prop where
  bounds : ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ j (s : Finset ℕ), Bound K (∑ n ∈ s, u j n)
  tails : ∀ ε : ℝ, 0 < ε → ∃ s : Finset ℕ, ∀ j (t : Finset ℕ), Disjoint t s →
    ‖∑ n ∈ t, u j n‖ ≤ ε

namespace UniformSeries

theorem zero : UniformSeries (fun _ _ => (0 : Hilbert μ)) := by
  refine ⟨⟨_,Allowance.const 0 le_rfl,fun _ _ => ?_⟩,
    fun _ h => ⟨∅,fun _ _ _ => ?_⟩⟩
  · rw [Finset.sum_const_zero]
    exact .zero
  · simpa only [Finset.sum_const_zero,norm_zero] using h.le

theorem add (h : UniformSeries u) (k : UniformSeries v) :
    UniformSeries (fun j n => u j n + v j n) := by
  obtain ⟨K,hK,b⟩ := h.bounds
  obtain ⟨J,hJ,c⟩ := k.bounds
  refine ⟨⟨_,hK.add hJ,fun j s => ?_⟩,fun ε he => ?_⟩
  · rw [Finset.sum_add_distrib]
    exact (b j s).add (c j s)
  · obtain ⟨s,a⟩ := h.tails _ (half_pos he)
    obtain ⟨t,d⟩ := k.tails _ (half_pos he)
    refine ⟨s∪t,fun j r hr => ?_⟩
    rw [Finset.sum_add_distrib]
    exact (norm_add_le _ _).trans ((add_le_add (a j r (hr.mono_right Finset.subset_union_left))
      (d j r (hr.mono_right Finset.subset_union_right))).trans_eq (add_halves ε))

theorem neg (h : UniformSeries u) : UniformSeries (fun j n => -u j n) := by
  obtain ⟨K,hK,b⟩ := h.bounds
  refine ⟨⟨_,hK,fun j s => ?_⟩,fun ε he => ?_⟩
  · simpa only [Finset.sum_neg_distrib,neg_one_smul,abs_neg,abs_one,one_mul] using
      (b j s).smul (-1)
  · simpa only [Finset.sum_neg_distrib,norm_neg] using h.tails ε he

theorem sum {ι : Type*} {f : ι → ℕ → ℕ → Hilbert μ}
    (s : Finset ι) (h : ∀ i ∈ s, UniformSeries (f i)) :
    UniformSeries (fun j n => ∑ i ∈ s, f i j n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (μ := μ))
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun _ b => h _ (Finset.mem_insert_of_mem b))

theorem limit [IsFiniteMeasure μ] (h : UniformSeries u)
    (e : ∀ n, Tendsto (fun j => u j n) atTop (𝓝 (w n))) :
    Summable w ∧ PolyMoments μ (∑' n, w n : Hilbert μ) := by
  have t (s : Finset ℕ) : Tendsto (fun j => ∑ n ∈ s, u j n) atTop (𝓝 (∑ n ∈ s, w n)) :=
    tendsto_finsetSum s fun _ _ => e _
  have sw : Summable w := by
    refine summable_iff_vanishing_norm.mpr fun ε he => ?_
    obtain ⟨s,b⟩ := h.tails _ (half_pos he)
    exact ⟨s,fun r hr => (le_of_tendsto' (t r).norm fun j => b j r hr).trans_lt
      (half_lt_self he)⟩
  obtain ⟨K,hK,b⟩ := h.bounds
  exact ⟨sw,(Bound.limit sw.hasSum (Eventually.of_forall fun s =>
    Bound.limit (t s) (Eventually.of_forall fun j => b j s))).poly hK⟩

end UniformSeries

end QINilpotent.PaperI.Returns
