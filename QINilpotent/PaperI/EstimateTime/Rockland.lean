module

public import QINilpotent.PaperI.EstimateTime.Kernel
public import QINilpotent.PaperI.EstimateFR.Inversion

/-! Verification of the positive Rockland hypotheses for the sum of
powered squares of the time system. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

namespace Heat
open Operator
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {ι : Type*} (H : Stratified e δ i c)
    (A : GradedScale e) (v : Basis ι ℝ V)
    (T : Letters ι) (hv : ∀ j r, A.act r (i (v j)) = r^T.weight j • i (v j))
    [Fintype (Option T.Other)] (p : T.Other → ℕ) (hp : ∀ j, 0 < p j)

namespace Letters
universe w

omit [MeasurableSpace L] [BorelSpace L] in
theorem rockland : Rockland.{w} (i ∘ v) H.central.smooth (T.system p hp).combined := by
  intro E _ _ _ π hi hn x hx
  exact π.joint H v hi hn x
    (T.joint_kernel (π.skew H.central.smooth (i ∘ v)) π.definite p hp hx)

include hv in
theorem positive_rockland :
    PositiveRockland.{w} A ν H.central (i ∘ v) (T.system p hp).combined
      (T.system p hp).orderAll where
  degree := (T.system p hp).order_pos
  invariant := invariant _ _ _
  homogeneous := (T.system p hp).weight.homogeneous H.central (i ∘ v) A hv
  self := (T.system p hp).self
  positive := positive_of_real ν H (i ∘ v) (T.system p hp).self
    ((T.system p hp).nonnegative (regular_skew ν H (i ∘ v)))
  injective := T.rockland H v p hp

include hv in
theorem heat_octave (FR : FischerRuzhansky.{w} A ν H.central (i ∘ v))
    {q : ℝ} (hq : 1 < q) :
    Nonempty (Octave A ν (onS H.central (i ∘ v) (T.system p hp).combined) hq) := by
  obtain ⟨S⟩ := solution ν H (i ∘ v) A FR (T.positive_rockland ν H A v hv p hp)
  exact S.octave H.central hq

end Letters
end Heat

end QINilpotent.PaperI.Estimates
