module

public import QINilpotent.PaperI.ListWeights.Bounds

/-! Data for the transfer estimates. All constants are chosen before the
action and before any individual kernel in the family. -/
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

structure Control (σ : DyadicLaw G) (e : ExpChart G L) (ν : Measure G) (R N : ℝ) where
  k : C_c(G, ℝ)
  d : ℤ
  C : ℝ
  W : ℝ
  D : ℝ
  ρ : ℝ
  shrinks : Shrinks σ e D ρ
  haar : IsAddHaarMeasure (ν.map e.exp.symm)
  bubble : Bubble e ν k
  regular : Regular e R N k
  dom : Domination σ e R N k d C W ρ

omit [BorelSpace L] in
theorem Shrinks.control [IsHaarMeasure ν] [T2Space G] (h : Shrinks σ e D ρ)
    (law : smoothLaw e) (hν : IsAddHaarMeasure (ν.map e.exp.symm)) (R N : ℝ) :
    ∃ B M, R ≤ B ∧ N ≤ M ∧ Nonempty (Control σ e ν B M) := by
  obtain ⟨k,b⟩ := exists_bubble e ν
  obtain ⟨J,r⟩ := b.regular
  have B := le_max_right R 1
  have M := le_max_right N J
  obtain ⟨d,C,W,a⟩ := b.domination law h (zero_le_one.trans B) (r.nonneg.trans M)
  exact ⟨_,_,le_max_left _ _,le_max_left _ _,⟨k,d,C,W,D,ρ,h,hν,b,r.mono B M,a⟩⟩

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] [BorelSpace G] in
theorem Bubble.mass (b : Bubble e ν k) : massAbs ν k = 1 := by
  simpa only [massAbs,abs_of_nonneg (b.nonneg _)] using b.unit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} [IsHaarMeasure ν] (hS : S.Strong)

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem DyadicLaw.translated (σ : DyadicLaw G) (i j : ℤ) (g : G) (f : C_c(G, ℝ))
    (x : Hilbert μ) :
    S.T (σ.act i g)⁻¹ (σ.kernel ν hS f j x) =
    σ.kernel ν hS (slide (σ.act (i-j) g) f) j x := by
  have eq := convolve_slide ν (σ.strong hS j) (σ.act (i-j) g) f x
  change S.T (σ.act j ((σ.act (i-j) g)⁻¹)) (σ.kernel ν hS f j x) = _ at eq
  rwa [map_inv,σ.different] at eq

end QINilpotent.PaperI.Transfer
