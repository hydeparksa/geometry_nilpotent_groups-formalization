module

public import QINilpotent.PaperI.HullAction.Koopman
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! The sections of a measurable set give a strongly measurable map into real L², even when the probability space is not countably generated. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Filter Topology MeasureTheory Metric
open Cuts Mark
open scoped Pointwise ENNReal RealInnerProductSpace

variable {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    (μ : Measure Ω) [IsFiniteMeasure μ] (c : ℝ)
    {s t : Set (G × Ω)}

noncomputable def slice (hs : MeasurableSet s) (g : G) : Hilbert μ :=
  indicatorConstLp 2 (measurable_prodMk_left (x := g) hs) (measure_ne_top μ _) c

theorem slice_union (hs : MeasurableSet s) (ht : MeasurableSet t) (h : Disjoint s t) :
    slice μ c (hs.union ht) = slice μ c hs + slice μ c ht := by
  funext g
  exact indicatorConstLp_disjoint_union (measurable_prodMk_left (x := g) hs)
    (measurable_prodMk_left (x := g) ht) (measure_ne_top μ _) (measure_ne_top μ _) (h.preimage (Prod.mk g)) c

theorem slice_empty : slice (G := G) μ c MeasurableSet.empty = 0 := by
  funext g
  exact indicatorConstLp_empty (p := 2) (μ := μ) (c := c)

theorem slice_mono_limit {f : ℕ → Set (G × Ω)} (h : Monotone f) (hf : ∀ i, MeasurableSet (f i)) :
    Tendsto (fun n => slice μ c (hf n)) atTop (𝓝 (slice μ c (MeasurableSet.iUnion hf))) := by
  apply tendsto_pi_nhds.mpr
  intro g
  let a := fun n => Prod.mk g ⁻¹' f n
  let b := Prod.mk g ⁻¹' ⋃ i, f i
  have ha (n : ℕ) : MeasurableSet (a n) := measurable_prodMk_left (hf n)
  have le (n : ℕ) : a n ⊆ b := preimage_mono (subset_iUnion f n)
  have he : (⋃ n, a n) = b := (preimage_iUnion).symm
  have ht := tendsto_measure_iUnion_atTop (μ := μ)
    (show Monotone a from fun i j hle => preimage_mono (h hle))
  rw [he] at ht
  have lim := ENNReal.Tendsto.sub (tendsto_const_nhds (x := μ b))
    ht (.inl (measure_ne_top _ _))
  rw [tsub_self] at lim
  refine tendsto_indicatorConstLp_set (c := c) (p := 2)
    (hs := measurable_prodMk_left (x := g) (MeasurableSet.iUnion hf)) (hμs := measure_ne_top μ _) (t := a) (s := b) (ht := ha)
    (hμt := fun _ => measure_ne_top _ _) (by simp) ?_
  apply lim.congr'
  exact Eventually.of_forall fun n => by
    dsimp only [Function.comp_apply]
    rw [symmDiff_of_le (le n),measure_sdiff (le n) (ha n).nullMeasurableSet (measure_ne_top _ _)]

end QINilpotent.PaperI.Hull
