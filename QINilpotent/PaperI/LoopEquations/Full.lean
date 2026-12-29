module

public import QINilpotent.PaperI.LoopEquations.Area

/-! The full first-layer area uses directional powers in its second slot and box powers in its first slot. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
variable {σ : DyadicLaw G} {a b d u v s : ℝ} (I : Letter e σ S X a)
    (h : Equations R e X A) {y : Dual ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}
    (j : SplitLinear μ T A y τ)
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

variable (hf : Boxes μ σ s R.f) (ha : 0 < a) (hv : v ≤ s)
    (r : ∀ l, RayPower e (fun g p => size p (R.row l g)) X (v/a))
    (le : a ≤ d) (lt : s+v < d)
include I h t law hν hf ha hv r le lt

theorem paid_full (l : U →ₗ[ℝ] Dual ℝ U) :
    Paid e ν σ μ (d-a) (fun g ω => l (R.f g ω) (A.v (R.P.shift g ω))) := by
  let b := finBasis ℝ U
  have hr (m : Dual ℝ U) : RowBound R e σ X a m s :=
    ⟨(hf.map m).cost (R.first.map m),
      (r m).raise (div_le_div_of_nonneg_right hv ha.le)⟩
  have hi (j) := paid_area I h t law hν (hr (b.coord j)) (r (l (b j))) ha le lt
  refine (Paid.all hi).congr ?_
  intro g ω
  let y := A.v (R.P.shift g ω)
  simpa only [_root_.map_sum,map_smul,LinearMap.smul_apply,smul_eq_mul,Basis.coord_apply,
    LinearMap.flip_apply,y] using congrArg (l.flip y) (b.sum_repr (R.f g ω))

end QINilpotent.PaperI.Loops
