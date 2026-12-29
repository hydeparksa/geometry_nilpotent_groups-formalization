module

public import QINilpotent.PaperI.ListWeights.Control

/-! The locality and variation estimates for the action. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G}
variable {D ρ R N : ℝ} {f k : C_c(G, ℝ)}

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsTopologicalGroup G]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} [IsHaarMeasure ν]
    (hS : S.Strong) (P : Spatial S) (H : Control σ e ν R N)

namespace Control

include P H

theorem translate (hf : Regular e R N f) {i j : ℤ} (ij : i ≤ j) {g : G}
    (hg : g ∈ disc e R) (x : Hilbert μ) :
    |S.T (σ.act i g) (σ.kernel ν hS f j x)| ≤ H.C • σ.kernel ν hS H.k (j+H.d) |x| := by
  rw [← σ.kernel_expand ν hS H.haar]
  have t := σ.translated (ν := ν) hS i j g⁻¹ f x
  rw [map_inv (σ.act i),inv_inv] at t
  rw [t]
  exact convolve_dominate ν (σ.strong hS j) (σ.spatial P j)
    (H.dom.fixed hf i j ij _ (disc_inv hg)) _

theorem change (hf : Regular e R N f) {i j : ℤ} (ij : i ≤ j) {g : G}
    (hg : g ∈ disc e R) (x : Hilbert μ) :
    |S.T (σ.act i g)⁻¹ (σ.kernel ν hS f j x) - σ.kernel ν hS f j x| ≤
      (H.W * decay H.ρ i j) • σ.kernel ν hS H.k (j+H.d) |x| := by
  rw [← σ.kernel_expand ν hS H.haar,σ.translated]
  have b := convolve_dominate ν (σ.strong hS j) (σ.spatial P j)
    (f := slide (σ.act (i-j) g) f - f) (k := σ.expand e H.d H.k)
    (H.dom.diff hf i j ij _ hg) x
  rw [map_sub] at b
  exact b

theorem band [IsProbabilityMeasure μ] (hf : Regular e R N f) :
    Band (σ.spatial P) (disc e R) (σ.kernel ν hS f)
      (fun j => σ.kernel ν hS H.k (j+H.d)) H.W H.ρ where
  size := H.dom.variation
  ratio := H.shrinks.ratio
  small := H.shrinks.small
  moments := σ.kernel_moments ν hS P f
  restrict := fun {i _ _} => convolve_restrict (σ.spatial P i) ν (σ.strong hS i) hf.outside
  move := fun {i _} ij g hg x => P.le_shift (σ.act i g) (H.change hS P hf ij hg x)

end Control

end QINilpotent.PaperI.Transfer
