module

public import QINilpotent.PaperI.EstimateEnergy.Potentials
public import QINilpotent.PaperI.TraceHeat.Cancel
public import QINilpotent.PaperI.TraceHeat.Rows

/-! We invert the heat operator only on potentials. Subtracting the value at the identity provides the initial order. Pure powers remove the additive constant. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {V κ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype κ]
    {c : ℕ} (F : Geometry.Free.Model V c) (v : Basis (Option κ) ℝ V)
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    {ν : Measure F.G} [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant]
    (hν : IsAddHaarMeasure (ν.map F.e.exp.symm))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {σ : DyadicLaw F.G} (b : Letters σ F.e (fun j => F.i (v j)) weights)

include hν b
set_option maxHeartbeats 600000 in
theorem inversion {d r : ℝ} {f : F.G → Hilbert μ} (hc : Continuous f)
    (bound : BoxCost d (sample σ (anchored f)))
    {u : Family F.e μ} (eq : u = atHeight r (paired ν (sample σ f) (sample_cont σ hc)))
    (heat : High (Square μ) (ν.map F.e.exp.symm)
      (Estimates.D (stratifiedLaw F.H) (F.i (v none)) u +
        ∑ j : κ, Estimates.D (stratifiedLaw F.H) (F.i (v (some j)))
          (Estimates.D (stratifiedLaw F.H) (F.i (v (some j))) u))) :
    High (Square μ) (ν.map F.e.exp.symm) u := by
  let z := atHeight r (paired (e := F.e) ν (sample σ (anchored f)) (sample_cont σ (anchored_cont hc)))
  have he (j) : Estimates.D (stratifiedLaw F.H) (F.i (v j)) z =
      Estimates.D (stratifiedLaw F.H) (F.i (v j)) u := by
    rw [eq]
    exact anchored_derivative ν σ _ hc _ _
  have hw (j : Option κ) : weights j = 1 * ((clock κ).weight j:ℝ) := by
    cases j <;> norm_num [weights,clock]
  have hz : High (Square μ) (ν.map F.e.exp.symm) z := by
    refine Heat.Energy.trace_on_list F (ν.map F.e.exp.symm) ν (clock κ) zero_lt_one hw
      (anchored_cont hc) bound rfl v b (y := none) rfl ?_ ?_
    · simp only [clock,Heat.clockField,Heat.laplaceField,Finset.sum_map,
        Function.Embedding.coeFn_mk,Function.comp_apply,pow_two,mul_apply_eq_comp]
      simp_rw [he]
      exact heat
    rintro (_|j) hj ht
    · exact (ht rfl).elim
    exact (hj (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)).elim
  apply High.of_powers F.H (squareCosts μ) v
  intro j
  refine ⟨1,?_⟩
  rw [pow_one,← he]
  exact hz.derivative (squareCosts μ) F.H _

end QINilpotent.PaperI.Traces
