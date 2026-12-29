module

public import QINilpotent.PaperI.AreaProducts.Integral
public import QINilpotent.PaperI.ListPair.Basic

/-! Linear combinations of regular fields and their pairings against compact tests. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


variable {X G : Type*} [TopologicalSpace X] {f g : X → Hilbert μ} {a : X → ℝ}
    [IsProbabilityMeasure μ]

namespace Regular

theorem sub (h : Regular f) (j : Regular g) : Regular (fun t => f t - g t) := by
  intro t
  exact ((h t).sub (j t)).congr (Eventually.of_forall fun _ => (Lp.coeFn_sub _ _).symm)
    (Lp.coeFn_sub _ _).symm

theorem smul (h : Regular f) (ha : Continuous a) : Regular (fun t => a t • f t) := by
  intro t
  exact ((Approaches.deterministic (μ := μ) (ha.tendsto t)).smul (h t)).congr
    (Eventually.of_forall fun s => (Lp.coeFn_smul (a s) (f s)).symm)
    (Lp.coeFn_smul (a t) (f t)).symm

theorem sum {ι : Type*} {F : ι → X → Hilbert μ} (s : Finset ι)
    (h : ∀ i ∈ s, Regular (F i)) : Regular (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .fixed All.zero
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

variable [Group G] [MetricSpace G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {v : G → Hilbert μ}

open Transfer PaperII.Weak

theorem product_pair (h : Areas.Regular v) (x : Hilbert μ) (hx : All x) (φ : Kernel e) :
    Areas.product x (pair ν v h.continuous φ) =
      pair ν (fun g => Areas.product x (v g)) ((fixed hx).product h).continuous φ := by
  have h4 : Integrable (fun g => φ.val g • fourth (v g)) ν :=
    ((test_cont φ).smul h.fourth_cont).integrable_of_hasCompactSupport (test_compact φ).smul_right
  have he := embed.integral_comp_comm h4
  simp only [map_smul,fun g => embed_fourth (h.all g)] at he
  rw [pair_apply,pair_apply,he,Areas.product,fourth_embed,
    ← (times (fourth x)).integral_comp_comm h4]
  simp only [map_smul,Areas.product]

end Regular

end QINilpotent.PaperI.Areas
