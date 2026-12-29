module

public import QINilpotent.PaperI.AreaBoxes.Linear

/-! The square remainder and the maximal bound for the full increment on every compact box. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {ι : Type*} [Fintype ι] (H : Stratified e δ i c) (v : Basis ι ℝ V)
    {w : Family e μ} {φ : Kernel e}
variable {σ : DyadicLaw G} {S : Action G (Hilbert μ)} {f : G → Hilbert μ}
    {s u : ℝ} {a b : ℕ → Hilbert μ} {B : Set G}
variable {A : ι → ℕ → Hilbert μ} {F : ℕ → G → Hilbert μ}
variable [MeasurableSpace L] [BorelSpace L] {ρ : Measure L} [IsAddHaarMeasure ρ]
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsAddHaarMeasure (ν.map e.exp.symm)]
variable [IsInvInvariant ν] [IsProbabilityMeasure μ] (hs : S.Strong)
    {C q : ℝ} (P : Spatial S) (h : Shrinks σ e C q)

omit [MeasurableSpace L] [BorelSpace L] in
theorem Approximation.maximal_linear
    (k : Approximation H v σ S F A) (ν : Measure G) [IsFiniteMeasureOnCompacts ν] :
    MaximalBoxes ν (linearPart H v A) :=
  MaximalBoxes.sum (V := fun j n g => coord H v j g • A j n) Finset.univ
    (fun j _ => MaximalBoxes.smul (coord H v j) (k.maximal j)) (fun j _ n =>
      (Regular.fixed ((k.maximal j).poly n).all).smul (coord_continuous H v j))

include P h hs

theorem CompactError.boxes (law : smoothLaw e) (k : CompactError σ S F)
    (r : ∀ n, Regular (F n)) : SquareBoxes ν F := by
  obtain ⟨x,hx,b⟩ := k
  intro B hB
  obtain ⟨M,hM,d⟩ := b B hB
  let c := Real.sqrt (∫ _ in B, (1:ℝ)^2 ∂ν)
  have he := (hM.raw.abs.scale c).add (square_shifted (ν := ν) P hs h law hx B hB)
  refine he.of_le (fun _ => boxRoot_meas _ _ _) fun n => ?_
  have hi := box_triangle (ν := ν) hB (Regular.fixed (hM.all n))
    (shifted_regular σ P hs (hx.all n) n) (r n) (fun g hg =>
      (d n g hg).trans (add_le_add (le_abs_self _) le_rfl))
  have hm : boxRoot ν B (fun _ => M n) =ᵐ[μ] fun ω => c * |M n ω| := by
    simpa only [one_smul] using boxRoot_smul (ν := ν) (B := B) (fun _ => (1:ℝ)) (hM.all n)
  filter_upwards [hi,hm] with ω hb heq
  rw [heq] at hb
  rw [abs_of_nonneg (boxRoot_nonneg _ _ _ _)]
  exact hb.trans (le_abs_self _)

theorem Approximation.boxes (k : Approximation H v σ S F A) :
    SquareBoxes ν (remainder H v F A) ∧ MaximalBoxes ν F := by
  have he := k.error.boxes (ν := ν) hs P h (stratifiedLaw H) (k.residual H v)
  have hm := he.maximal.add (k.maximal_linear H v ν) (k.residual H v) (k.linear H v)
  simp only [remainder,sub_add_cancel] at hm
  exact ⟨he,hm⟩

end QINilpotent.PaperI.Areas
