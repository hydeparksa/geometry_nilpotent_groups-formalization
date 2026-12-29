module

public import QINilpotent.PaperI.AreaCritical.Split
public import QINilpotent.PaperI.AreaCommute.Curl

/-! In the presence of two commuting translations, a compact error for one action yields square boxes after the other translation. -/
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


variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsInvInvariant ν] [IsProbabilityMeasure μ] [MeasurableSpace L] [BorelSpace L]
    [IsAddHaarMeasure (ν.map e.exp.symm)]
    {C q : ℝ} (P : Spatial S) (h : Shrinks σ e C q)

variable {S₀ S₁ : Action G (Hilbert μ)} {F U : ℕ → G → Hilbert μ}

include P h in
theorem CompactError.shift (law : smoothLaw e) (hs : S.Strong) (P₀ : Spatial S₀)
    (hs₀ : S₀.Strong) (comp : ∀ g x, S₀.T g (S₁.T g x) = S.T g x)
    (hf : CompactError σ S₁ F) (hr : ∀ n, Regular (U n))
    (eq : ∀ n g, U n g = S₀.T (σ.act n g) (F n g)) : SquareBoxes ν U := by
  obtain ⟨x,hx,b⟩ := hf
  intro B hB
  obtain ⟨M,hM,d⟩ := b B hB
  have he := (square_shifted (ν := ν) P₀ hs₀ h law hM B hB).add
    (square_shifted (ν := ν) P hs h law hx B hB)
  refine he.of_le (fun _ => boxRoot_meas _ _ _) fun n => ?_
  have hi := box_triangle (ν := ν) hB (shifted_regular σ P₀ hs₀ (hM.all n) n)
    (shifted_regular σ P hs (hx.all n) n) (hr n) (fun g hg => by
      have hh := P₀.mono (σ.act n g) (d n g hg)
      rw [shifted,map_add,← P₀.abs,← P₀.abs,comp] at hh
      rw [eq]
      exact hh.trans (add_le_add (le_abs_self _) le_rfl))
  filter_upwards [hi] with ω hb
  rw [abs_of_nonneg (boxRoot_nonneg _ _ _ _)]
  exact hb.trans (le_abs_self _)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [IsInvInvariant ν] [BorelSpace L]
    [IsAddHaarMeasure (ν.map e.exp.symm)] in
theorem SquareBoxes.tested (ρ : Measure L) (hf : SquareBoxes ν F) (r : ∀ n, Regular (F n)) :
    Tested (e := e) (Square μ) ρ 0 (paired ν F (fun n => (r n).continuous)) := by
  have hp : PolyMoments μ (ones μ) :=
    (PolyMoments.const _).congr (Lp.coeFn_const 2 μ (1:ℝ)).symm
  have hm := MaximalBoxes.smul (ν := ν) (fun _ => (1:ℝ)) (Maximal.fixed hp)
  simp only [one_smul] at hm
  convert hm.product (e := e) ρ hf (fun _ => Regular.fixed hp.all) r using 1
  apply paired_congr
  exact fun n g => (ones_product ((r n).all g)).symm

end QINilpotent.PaperI.Areas
