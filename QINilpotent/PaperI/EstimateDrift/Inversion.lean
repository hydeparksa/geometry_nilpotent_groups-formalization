module

public import QINilpotent.PaperI.EstimateDrift.Moments

/-! With random drift, use the same summation estimate and the
conjugated time primitive. No uniformity of a null set over drift
parameters is needed. -/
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

include FR eig wt in
theorem invert_twisted [Fintype (Option T.Other)] (p : T.Other → ℕ) (hp : ∀ j, 0 < p j)
    (hz : PolyMoments μ z)
    (hα : 0 < α) (scale : ExactScale A hq α W) (order : FixedOrder μ W) (hu : Realised u W)
    (heat : RawHigh F.e μ (Square μ) ν
      (applied F.H.central (fun ω => twisted R F (z ω)) (adj T.heat) W))
    (powers : ∀ j : T.Other, RawHigh F.e μ (Square μ) ν
      (applied F.H.central (fun ω => twisted R F (z ω))
        (adj ((FreeAlgebra.ι ℝ j.val)^p j)) W)) :
    High (Square μ) ν u := by
  obtain ⟨O⟩ := T.heat_octave ν F.H A R.b eig p hp FR hq
  let Y := fun ω => twisted R F (z ω)
  let U := fun ω => octave R F (z ω) A T eig wt O
  let S := T.system p hp
  have res := T.high F.H p hp (Y := Y) (fields R F hz) heat powers
  exact invert A ν hq F.H R.b T.positive eig S.order_pos (Y := Y) (P := S.combined) U
    (fun ω => S.weight.homogeneous F.H.central (Y ω) A
      (twisted_weight R F (z ω) A T eig wt))
    (norm_moments hz) (rapid_pull R F z O.primitive) hα scale order hu res

end Drift
end Heat

end QINilpotent.PaperI.Estimates
