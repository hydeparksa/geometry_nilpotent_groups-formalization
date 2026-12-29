module

public import QINilpotent.PaperI.AreaBoxes.Cauchy

/-! Testing products of square and maximal families in the box norm. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G : Type*} [MetricSpace G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsFiniteMeasureOnCompacts ν] {B : Set G} {f g : G → Hilbert μ}
    {F U : ℕ → G → Hilbert μ}

def SquareBoxes (ν : Measure G) (F : ℕ → G → Hilbert μ) : Prop :=
  ∀ B : Set G, IsCompact B → Square μ fun n => boxRoot ν B (F n)

def MaximalBoxes (ν : Measure G) (F : ℕ → G → Hilbert μ) : Prop :=
  ∀ B : Set G, IsCompact B → ∃ U, PolyMoments μ U ∧ ∀ n : ℕ, ∀ᵐ ω ∂μ, boxRoot ν B (F n) ω ≤ U ω

omit [BorelSpace G] [IsFiniteMeasureOnCompacts ν] in
theorem SquareBoxes.maximal (h : SquareBoxes ν F) : MaximalBoxes ν F := by
  intro B hB
  obtain ⟨U,hU,b⟩ := (h B hB).majorant
  refine ⟨_,hU.abs,fun n => ?_⟩
  filter_upwards [b {n}] with ω hb
  rw [Finset.sum_singleton,sq_le_sq] at hb
  exact (le_abs_self _).trans hb

variable [Group G] {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [MeasurableSpace L] (ρ : Measure L) [IsProbabilityMeasure μ]

theorem MaximalBoxes.product (h : MaximalBoxes ν F) (k : SquareBoxes ν U)
    (hF : ∀ n, Regular (F n)) (hU : ∀ n, Regular (U n)) :
    Tested (e := e) (Square μ) ρ 0 (paired ν (fun n g => Areas.product (F n g) (U n g))
      (fun n => ((hF n).product (hU n)).continuous)) := by
  intro K hK
  obtain ⟨M,hM,b⟩ := h _ (hK.image e.exp.continuous)
  refine ⟨0,_,(k _ (hK.image e.exp.continuous)).mul hM,fun _ hs _ ha n => ?_⟩
  filter_upwards [pair_cauchy (ν := ν) (hF n) (hU n) hK hs ha,b n] with ω hb hm
  exact hb.trans (mul_le_mul_of_nonneg_right hm (boxRoot_nonneg _ _ _ _))

theorem SquareBoxes.product (h : SquareBoxes ν F) (k : MaximalBoxes ν U)
    (hF : ∀ n, Regular (F n)) (hU : ∀ n, Regular (U n)) :
    Tested (e := e) (Square μ) ρ 0 (paired ν (fun n g => Areas.product (F n g) (U n g))
      (fun n => ((hF n).product (hU n)).continuous)) := by
  convert k.product (e := e) ρ h hU hF using 1
  funext n
  apply LinearMap.ext
  intro φ
  simp only [paired,pair_apply,product_comm (F n _)]

end QINilpotent.PaperI.Areas
