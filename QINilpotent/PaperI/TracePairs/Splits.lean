module

public import QINilpotent.PaperI.TracePairs.Defect

/-! Two projections onto a subspace containing the radical, for spatial second increments and the undamped time estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
open Transport
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {B : Submodule ℝ U} {x y : U}
    {X Y : Submodule ℝ (Dual ℝ U)} {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Z Z' : L} {S : Action G (Hilbert μ)}
    {R : Powers.Potential S T} {A A' : Coefficients Ω U}
    {σ : DyadicLaw G} {a b d u v s t : ℝ} {l k : Dual ℝ U}

theorem adjusted_common (le : radical T ≤ B) (hl : l ∈ T.common.dualAnnihilator) :
    l.comp (inward B) ∈ T.common.dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro x hx
  have hh := le (first_le_radical T (T.common_le_first hx))
  change l (x - outside B x) = 0
  rw [outside_kill hh,sub_zero]
  exact (Submodule.mem_dualAnnihilator _).mp hl _ hx

variable [FiniteDimensional ℝ U]

theorem last_projection (le : radical T ≤ B) (hx : x ∈ B)
    (inner : Pairs C (mixed T B) T.common.dualAnnihilator)
    (strip : Pairs C T.common.dualAnnihilator (radical T).dualAnnihilator) :
    T.T x ∈ C := by
  have eq : T.T x = (T.T x).compl₁₂ LinearMap.id (inward B) +
      (T.T x).compl₁₂ LinearMap.id (outside B) := by
    ext y z
    change T.T x y z = T.T x y (z - outside B z) + T.T x y (outside B z)
    rw [map_sub,sub_add_cancel]
  rw [eq]
  refine C.add_mem (inner.factor ?_ ?_) (strip.factor ?_ ?_)
  · intro y
    exact mixed_row T B hx (inward_mem B y)
  · intro y
    exact adjusted_common le ((Submodule.mem_dualAnnihilator _).mpr
      (fun z hz => T.mem_common.mp hz x y))
  · intro y
    exact common_middle T x _
  intro y
  exact off_regular le (T.T x y)

theorem spatial_pairs (le : radical T ≤ B) (hx : x ∈ B)
    (r : OnBox σ R (radical T).dualAnnihilator s) (h : OnBox σ R (mixed T B) t)
    (j : OnBox σ R (second T B) u) (hs : s ≤ t) (hu : s ≤ u)
    (hh : t+t ≤ d) (hj : s+u ≤ d) :
    T.T x ∈ products σ R d := by
  have h' := h.sup (r.raise hs)
  exact split_pairs le (fun _ hy => mixed_row T B hx hy) (fun y => second_row T B hx y)
    (h'.product h' hh) (r.product j hj)
    ((j.sup (r.raise hu)).product r ((add_comm _ _).le.trans hj))

theorem time_pairs (le : radical T ≤ B) (hx : x ∈ B)
    (r : OnBox σ R (radical T).dualAnnihilator s) (h : OnBox σ R (mixed T B) t)
    (j : OnBox σ R T.common.dualAnnihilator u)
    (hh : t+u ≤ d) (hj : u+s ≤ d) :
    T.T x ∈ products σ R d :=
  last_projection le hx (h.product j hh) (j.product r hj)

end QINilpotent.PaperI.Traces
