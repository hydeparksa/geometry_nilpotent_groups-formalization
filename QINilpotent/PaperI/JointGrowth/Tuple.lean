module

public import QINilpotent.PaperI.JointGrowth.Little
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Finite tuples carry the ordinary product norm pointwise. The common dyadic bound gives little-oh in every finite moment, including exponents below two. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] {p : ℝ≥0∞}
    {G : Type*} [Group G] [TopologicalSpace G] {B : Set G}
    {u : ι → G → Hilbert μ}

noncomputable def tuple (u : ι → G → Hilbert μ) (g : G) (ω : Ω) : ι → ℝ :=
  fun i => u i g ω

noncomputable def moment (u : ι → G → Hilbert μ) (g : G) (p : ℝ≥0∞) : ℝ :=
  lpNorm (tuple u g) p μ

omit [Group G] [TopologicalSpace G] in
theorem tuple_norm (all : ∀ i g, All (u i g)) (g : G) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    moment u g p ≤ ∑ i, size p (u i g) := by
  let f (i : ι) (ω : Ω) := ‖u i g ω‖
  have hm : ∀ i ∈ (Finset.univ : Finset ι), MemLp (f i) p μ :=
    fun i _ => (all i g p ht).norm
  have h (ω : Ω) : ‖tuple u g ω‖ ≤ (∑ i, f i) ω := by
    rw [Finset.sum_apply]
    have hn (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ f i ω := norm_nonneg _
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg hn)).mpr
    exact fun i => Finset.single_le_sum hn (Finset.mem_univ i)
  refine (lpNorm_mono_real (memLp_finsetSum' _ hm) h).trans
    ((lpNorm_sum_le hm ((by norm_num : (1:ℝ≥0∞) ≤ 2).trans hp)).trans_eq ?_)
  exact Finset.sum_congr rfl fun i _ => lpNorm_norm (all i g p ht).aestronglyMeasurable p

theorem tuple_growth (all : ∀ i g, All (u i g))
    (h : ∀ i, Growth (fun g p => size p (u i g))) : Growth (moment u) :=
  (Growth.sum (f := fun i g p => size p (u i g)) h).mono
    (fun g _ hp ht => tuple_norm all g hp ht)

theorem tuple_little [IsProbabilityMeasure μ] (all : ∀ i g, All (u i g))
    (h : Growth (moment u)) (hB : IsCompact B) (ht : p ≠ ∞) :
    Little B (fun g => moment u g p) := by
  rcases le_total 2 p with hp|hp
  · exact h.little hB hp ht
  apply (h.little hB le_rfl (by simp : (2:ℝ≥0∞) ≠ ∞)).mono
  exact fun g => Scaling.mono hp (memLp_pi_iff.mpr fun i => all i g 2 (by simp))

end QINilpotent.PaperI.OneThird
