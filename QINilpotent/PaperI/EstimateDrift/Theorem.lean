module

public import QINilpotent.PaperI.EstimateDrift.Pairing

/-! Paper I §3, the time-letter corollary with random bracket drift.
The two arguments in each bracket only need weights adding to the
time weight. They need not occur in the sum of squares. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Heat
open Operator Scaling Geometry.Free
namespace Drift
variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype κ] {c : ℕ} (R : Geometry.Free.Drift V ι κ)
    (F : Geometry.Free.Model V c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z : Ω → κ → ℝ}
    [MeasurableSpace F.L] [BorelSpace F.L] (ν : Measure F.L) [IsAddHaarMeasure ν]
    (A : GradedScale F.e) (T : Letters ι)
    (eig : ∀ j r, A.act r (F.i (R.b j)) = r^T.weight j • F.i (R.b j))
    (wt : ∀ k, T.weight R.y = T.weight (R.i k) + T.weight (R.j k))
    {u : Family F.e μ} {W : Raw F.L Ω} {q α : ℝ} (hq : 1 < q)
universe w
variable (FR : FischerRuzhansky.{w} A ν F.H.central (F.i ∘ R.b))
    [Finite ι] {r : Family F.e μ}

include FR eig wt in
theorem time_letter (ty : T.clock = some R.y)
    (hz : ∀ t, PolyMoments μ (fun ω => z ω t))
    (hα : 0 < α) (scale : ExactScale A hq α W) (order : FixedOrder μ W) (hu : Realised u W)
    (eq : Equation R F T z u r) (heat : High (Square μ) ν r)
    (powers : ∀ j ∉ T.space, j ≠ R.y → ∃ k : ℕ, 0 < k ∧
      High (Square μ) ν ((D F.H.central.smooth (F.i (R.b j))^k) u)) :
    High (Square μ) ν u := by
  classical
  let := Fintype.ofFinite (Option T.Other)
  choose p hp h using fun j : T.Other =>
    powers j.val j.property.1 (fun he => j.property.2 (he.symm ▸ ty))
  exact invert_twisted R F ν A T eig wt hq FR p hp (coefficients hz)
    hα scale order hu (heat.raw (equation_realised R F T ty hu eq))
    (fun j => (h j).raw (power_pair R F T ty hu z j (p j)))

include FR eig in
theorem time_letter_unit (ty : T.clock = some R.y)
    (wi : ∀ k, T.weight (R.i k) = T.unit) (wj : ∀ k, T.weight (R.j k) = T.unit)
    (hz : ∀ t, PolyMoments μ (fun ω => z ω t))
    (hα : 0 < α) (scale : ExactScale A hq α W) (order : FixedOrder μ W) (hu : Realised u W)
    (eq : Equation R F T z u r) (heat : High (Square μ) ν r)
    (powers : ∀ j ∉ T.space, j ≠ R.y → ∃ k : ℕ, 0 < k ∧
      High (Square μ) ν ((D F.H.central.smooth (F.i (R.b j))^k) u)) :
    High (Square μ) ν u :=
  time_letter R F ν A T eig (fun k => by rw [T.temporal _ ty,wi,wj,mul_two])
    hq FR ty hz hα scale order hu eq heat powers

end Drift
end Heat

end QINilpotent.PaperI.Estimates
