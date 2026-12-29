module

public import QINilpotent.PaperI.EstimateEnergy.Transfer
public import QINilpotent.PaperI.EstimateDrift.Theorem

/-! Reduction to fixed, untwisted rows. The auxiliary directions keep
their own orders. We need neither a common multiple of the orders nor
the heat semigroup of the combined operator for this reduction. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap
open Operator Scaling Geometry.Free

variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype κ] {c : ℕ} (R : Geometry.Free.Drift V ι κ)
    (F : Geometry.Free.Model V c) (A : GradedScale F.e)
    [MeasurableSpace F.L] [BorelSpace F.L] (ν : Measure F.L) [IsAddHaarMeasure ν]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : Ω → κ → ℝ} {W : Raw F.L Ω} {q α : ℝ} (hq : 1 < q)
    (T : Letters ι) (v : Basis ι ℝ V)

/-- The remaining deterministic operator estimate, on raw distributions.
The unknown and the bounds may be random. Every field is fixed. -/
def FixedRows (μ : Measure Ω) (α : ℝ) (p : T.Other → ℕ) : Prop :=
  ∀ W : Raw F.L Ω, ExactScale A hq α W → FixedOrder μ W →
    (∀ j, RawHigh F.e μ (Square μ) ν
      (applied F.H.central (fun _ => F.i ∘ v) (adj (T.rows p j)) W)) →
    RawHigh F.e μ (Square μ) ν W

open Drift
variable (eig : ∀ j r, A.act r (F.i (R.b j)) = r^T.weight j • F.i (R.b j))
    (wt : ∀ k, T.weight R.y = T.weight (R.i k) + T.weight (R.j k))
    [IsProbabilityMeasure μ] {u r : Family F.e μ}

include eig wt in
theorem twisted_rows (p : T.Other → ℕ)
    (fixed : FixedRows F A ν hq T R.b μ α p)
    (ha : 0 < α) (hz : PolyMoments μ z) (scale : ExactScale A hq α W)
    (order : FixedOrder μ W)
    (rows : ∀ j, RawHigh F.e μ (Square μ) ν
      (applied F.H.central (fun ω => twisted R F (z ω)) (adj (T.rows p j)) W)) :
    RawHigh F.e μ (Square μ) ν W := by
  have sc := shear_scale R F A hq T eig wt z scale
  have high := fixed _ sc (shear_order R F z order) (fun j => by
    have hw : Weighted T.weight (T.orders p j) (T.rows p j) := by
      cases j with
      | none => exact T.heat_weight
      | some j => exact (Weighted.letter _ j.val).pow _
    exact shear_row R F A ν hq T eig wt ha hz scale hw.star (rows j))
  simpa only [unshear] using shear_high R F A ν hq ha (z := -z) hz.neg sc high

include eig wt in
theorem drift_time (ty : T.clock = some R.y)
    (hp : ∀ t, PolyMoments μ (fun ω => z ω t))
    (ha : 0 < α) (scale : ExactScale A hq α W) (order : FixedOrder μ W) (hu : Realised u W)
    (eq : Equation R F T z u r) (heat : High (Square μ) ν r)
    (powers : ∀ j ∉ T.space, j ≠ R.y → High (Square μ) ν
      ((D F.H.central.smooth (F.i (R.b j))^2) u))
    (fixed : FixedRows F A ν hq T R.b μ α (fun _ => 2)) :
    High (Square μ) ν u := by
  apply RawHigh.weak _ hu
  refine twisted_rows R F A ν hq T eig wt _ fixed ha (coefficients hp) scale order ?_
  rintro (_|j)
  · exact heat.raw (equation_realised R F T ty hu eq)
  · have ne : j.val ≠ R.y := fun h => j.property.2 (h.symm ▸ ty)
    exact (powers _ j.property.1 ne).raw (power_pair R F T ty hu z j 2)

omit [IsProbabilityMeasure μ] [BorelSpace F.L] [IsAddHaarMeasure ν] in
theorem trace_time (scale : ExactScale A hq α W) (order : FixedOrder μ W) (hu : Realised u W)
    (heat : High (Square μ) ν (clockField F.H.central.smooth (F.i ∘ v) u T.clock +
      laplaceField F.H.central.smooth (F.i ∘ v) u T.space))
    (full : ∀ j ∉ T.space, T.clock ≠ some j → False)
    (fixed : FixedRows F A ν hq T v μ α (fun _ => 2)) :
    High (Square μ) ν u := by
  apply RawHigh.weak _ hu
  refine fixed W scale order ?_
  rintro (_|j)
  · exact heat.raw (T.heat_realised F.H hu)
  · exact (full j.val j.property.1 j.property.2).elim

end QINilpotent.PaperI.Estimates.Heat.Energy
