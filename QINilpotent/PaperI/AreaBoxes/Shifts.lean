module

public import QINilpotent.PaperI.AreaBoxes.Products

/-! Positive transfer controls translated square families and translated fixed fields on boxes. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G : Type*} [MetricSpace G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    {B : Set G} {f g : G → Hilbert μ}
    {F U : ℕ → G → Hilbert μ}
variable [Group G] {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {x : Hilbert μ} {a : ℕ → Hilbert μ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem product_vector (hx : All x) :
    product x x = asVector (show HasMoments μ ⇑x from hx).sq := by
  apply Lp.ext
  exact ((product_ae hx hx).trans (Eventually.of_forall fun _ => (sq _).symm)).trans
    (asVector_ae _).symm

omit [IsProbabilityMeasure μ] [BorelSpace G] in
theorem boxRoot_shifted (P : Spatial S) (hx : All x) (n : ℕ) (ω : Ω) :
    boxRoot ν B (shifted σ S x n) ω =
      Real.sqrt ((∫ g in B, S.T (σ.act n g)
        (asVector (show HasMoments μ ⇑x from hx).sq) ∂ν : Hilbert μ) ω) := by
  simp only [boxRoot,shifted,← spatial_product P hx hx,product_vector hx]

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    [IsHaarMeasure ν] [IsInvInvariant ν] [IsAddHaarMeasure (ν.map e.exp.symm)]
    {C q : ℝ} (P : Spatial S) (hs : S.Strong) (h : Shrinks σ e C q) (law : smoothLaw e)

include P hs h law

theorem maximal_shifted (hx : PolyMoments μ x) : MaximalBoxes ν (shifted σ S x) := by
  intro B hB
  obtain ⟨U,hU,b⟩ := h.max_compact hs P law (ν := ν) inferInstance hB hx
  refine ⟨_,hU,fun n => ?_⟩
  simp only [boxRoot_shifted P (show All x from hx.all)]
  exact b n

theorem square_shifted (ha : Squares a) :
    SquareBoxes ν (fun n => shifted σ S (a n) n) := by
  intro B hB
  refine (h.square_compact hs P law (ν := ν) inferInstance hB Int.ofNat_injective ha.raw).congr
    fun n => Eventually.of_forall fun ω => ?_
  exact (boxRoot_shifted P (ha.all n) n ω).symm

end QINilpotent.PaperI.Areas
