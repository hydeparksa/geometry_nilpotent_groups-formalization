module

public import QINilpotent.PaperI.TraceTime.Depth
public import QINilpotent.PaperI.TraceTime.Span

/-! On the derived arm there is no first marking. The first derivative of the second increment is paid by the incoming pair and the fresh second increment. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}

variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {f : Flag.Frame T ι}
    (m : Measured σ R (Coordinates.frame f) (fee f 1))
    (I : Letter e σ S Z 2) (h : Equations R e Z A) (hi : A.i = 0)
    (ray : RayPower e (fun g p => size p ((R.second x).field g)) Z (u/2))

omit [FiniteDimensional ℝ U] in
theorem ordinary_pair (f : Flag.Frame T ι) (x : U) (i j : ι)
    (he : T.T x ((Coordinates.frame f).e i) ((Coordinates.frame f).e j) ≠ 0) :
    fee f 1 i + fee f 1 j ≤ 3/2 := by
  simpa only [show (2:ℝ)*(3/2)/3 = 1 by norm_num] using fee_pair f
    (by norm_num : (0:ℝ) ≤ 3/2) x i j he

include m I hi ray

theorem based_line (hu : 3/2 ≤ u) :
    LineCost e Z (u-2) (sample σ (unmarked_varies h x).field) := by
  have inc := (unmarked_incoming h I m x (ordinary_pair f x)).raise hu
  have arm : ArmCost (u/2) (K₀ h x) := by
    rw [show K₀ h x = fun t : ℝ => (R.second x).field (e.exp (t • Z)) from funext (zero_mark h x hi)]
    exact ray_arm (R.second x).regular ray
  refine LineCost.of_profile (A := fun n g => Areas.along e Z (unmarked_varies h x).field (σ.act n g))
    (fun n g t => ?_) (fun B hB => ?_)
  · rw [sample,map_mul,I.dilation,Areas.along]
  have hb := (arm.fresh I.nonneg I.spatial B
    (fun n g => σ.act n g)).raise (d := u) (by linarith)
  exact ((inc B hB).add hb).congr fun _ _ _ => sub_add_cancel _ _

variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] [SFinite ν] [ν.IsMulRightInvariant]
    [MeasurableSpace L] (ρ : Measure L) (law : smoothLaw e)

include h law
theorem based_high (hu : 3/2 ≤ u) (hd : u < d) :
    High (Square μ) ρ (Estimates.D law Z (observe ν σ e d (R.second x))) := by
  have he : Estimates.D law Z (observe ν σ e d (R.second x)) =
      observe ν σ e (d-2) (unmarked_varies h x) := by
    refine observe_derivative ν σ law I (R.second x) (unmarked_varies h x) ?_ d
    intro g
    refine (h.dk x g).congr (fun _ => ae_eq_refl _) (ae_eq_refl _) ?_
    exact Eventually.of_forall fun _ => by
      simp only [Potential.kVelocity,unmarked,hi,map_add,map_zero]
      ring
  rw [he]
  exact ((based_line m I h hi ray hu).strict ν law
    (sample_cont σ (unmarked_varies h x).continuous) (sub_lt_sub_right hd 2) ρ).high

end QINilpotent.PaperI.Traces
