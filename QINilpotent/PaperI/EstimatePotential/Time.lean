module

public import QINilpotent.PaperI.EstimatePotential.Theorem
public import QINilpotent.PaperI.EstimateDrift.Theorem

/-! The time-letter corollary for potentials on a concrete list.
Only a polynomial box bound is required for the initial order. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Heat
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
universe w

include ht weights hf bound eq

theorem time_on_list (v : Basis ι ℝ V) (l : Transfer.Letters σ F.e (F.i ∘ v) a)
    (FR : ∀ A : GradedScale F.e, FischerRuzhansky.{w} A ν F.H.central (F.i ∘ v))
    (heat : High (Square μ) ν (clockField F.H.central.smooth (F.i ∘ v) u T.clock +
      laplaceField F.H.central.smooth (F.i ∘ v) u T.space))
    (powers : ∀ j ∉ T.space, T.clock ≠ some j → ∃ k : ℕ, 0 < k ∧
      High (Square μ) ν ((D F.H.central.smooth (F.i (v j))^k) u)) :
    High (Square μ) ν u := by
  obtain ⟨A,W,eig,scale,ord,real⟩ :=
    Potential.free F ρ v T.weight T.positive ht l weights hf bound J
  rw [← eq] at real
  exact time_letter ν F.H A v T eig _ (FR A) (by positivity) scale ord real heat powers

namespace Drift
variable [Fintype κ] (R : Geometry.Free.Drift V ι κ)
    {z : Ω → κ → ℝ} {r : Family F.e μ}

theorem time_on_list (l : Transfer.Letters σ F.e (F.i ∘ R.b) a)
    (FR : ∀ A : GradedScale F.e, FischerRuzhansky.{w} A ν F.H.central (F.i ∘ R.b))
    (ty : T.clock = some R.y)
    (wt : ∀ k, T.weight R.y = T.weight (R.i k) + T.weight (R.j k))
    (hz : ∀ k, PolyMoments μ (fun ω => z ω k))
    (row : Equation R F T z u r) (heat : High (Square μ) ν r)
    (powers : ∀ j ∉ T.space, j ≠ R.y → ∃ k : ℕ, 0 < k ∧
      High (Square μ) ν ((D F.H.central.smooth (F.i (R.b j))^k) u)) :
    High (Square μ) ν u := by
  obtain ⟨A,W,eig,scale,ord,real⟩ :=
    Potential.free F ρ R.b T.weight T.positive ht l weights hf bound J
  rw [← eq] at real
  exact time_letter R F ν A T eig wt _ (FR A) ty hz (by positivity) scale ord real row heat powers

end Drift
end Heat

end QINilpotent.PaperI.Estimates
