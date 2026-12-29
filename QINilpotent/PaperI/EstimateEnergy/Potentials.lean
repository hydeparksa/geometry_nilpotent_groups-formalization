module

public import QINilpotent.PaperI.EstimatePotential.Theorem
public import QINilpotent.PaperI.EstimateEnergy.Fixed

/-! The time-letter corollary for potentials on a concrete list.
Only a polynomial box bound is required for the initial order. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Heat.Energy
open Heat.Drift
open Operator Scaling Geometry.Free Areas Mark

variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] {c : ℕ} (F : Geometry.Free.Model V c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace F.L] [BorelSpace F.L] (ν : Measure F.L) [IsAddHaarMeasure ν]
    [MeasurableSpace F.G] [BorelSpace F.G] (ρ : Measure F.G) [IsHaarMeasure ρ]
    {σ : Transfer.DyadicLaw F.G} {d t J : ℝ} {a : ι → ℝ}
    (T : Letters ι) (ht : 0 < t) (weights : ∀ j, a j = t * T.weight j)
    {u : Family F.e μ} {f : F.G → Hilbert μ} (hf : Continuous f)
    (bound : BoxCost d (sample σ f))
    (eq : u = atHeight J (paired ρ (sample σ f) (sample_cont σ hf)))

include ht weights hf bound eq

theorem trace_on_list (v : Basis ι ℝ V) (l : Transfer.Letters σ F.e (F.i ∘ v) a)
    {y : ι} (hy : T.clock = some y)
    (heat : High (Square μ) ν (clockField F.H.central.smooth (F.i ∘ v) u T.clock +
      laplaceField F.H.central.smooth (F.i ∘ v) u T.space))
    (full : ∀ j ∉ T.space, T.clock ≠ some j → False) :
    High (Square μ) ν u := by
  obtain ⟨A,W,eig,scale,ord,real⟩ :=
    Potential.free F ρ v T.weight T.positive ht l weights hf bound J
  rw [← eq] at real
  exact trace_time F A ν _ T v scale ord real heat full
    (fixed_rows F A ν T v eig hy _ (by positivity))

variable [Fintype κ] (R : Geometry.Free.Drift V ι κ)
    {z : Ω → κ → ℝ} {r : Family F.e μ}

theorem drift_on_list (l : Transfer.Letters σ F.e (F.i ∘ R.b) a)
    (ty : T.clock = some R.y)
    (wt : ∀ k, T.weight R.y = T.weight (R.i k) + T.weight (R.j k))
    (hz : ∀ k, PolyMoments μ (fun ω => z ω k))
    (row : Equation R F T z u r) (heat : High (Square μ) ν r)
    (powers : ∀ j ∉ T.space, j ≠ R.y →
      High (Square μ) ν ((D F.H.central.smooth (F.i (R.b j))^2) u)) :
    High (Square μ) ν u := by
  obtain ⟨A,W,eig,scale,ord,real⟩ :=
    Potential.free F ρ R.b T.weight T.positive ht l weights hf bound J
  rw [← eq] at real
  exact drift_time R F A ν _ T eig wt ty hz (by positivity) scale ord real row heat powers
    (fixed_rows F A ν T R.b eig ty _ (by positivity))

end Heat.Energy

end QINilpotent.PaperI.Estimates
