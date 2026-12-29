module

public import QINilpotent.Common.Directions
public import QINilpotent.Common.Congruence

/-! Closed subgroups contain the exponential of every direction.
For a normal subgroup the span of its one-parameter subgroups is
an ideal, even without closedness. -/
@[expose] public section
namespace QINilpotent.ExpChart
open Filter Topology
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Subgroup G}

theorem directions_line (hc : IsClosed (S : Set G)) {x : L} (h : x ∈ e.directions S) (t : ℝ) :
    e.exp (t • x) ∈ S := by
  unfold directions at h
  induction h using Submodule.span_induction generalizing t with
  | mem y hy => exact hy t
  | zero => simp [e.zero]
  | add y z _ _ a b =>
    rw [smul_add]
    apply hc.mem_of_tendsto (e.trotter _ _)
    apply Eventually.of_forall
    intro n
    rw [smul_smul,smul_smul]
    exact S.pow_mem (S.mul_mem (a _) (b _)) _
  | smul r y _ a => rw [smul_smul]; exact a _

theorem directions_exp (hc : IsClosed (S : Set G)) {x : L} (h : x ∈ e.directions S) :
    e.exp x ∈ S := by simpa only [one_smul] using directions_line hc h 1

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]

theorem directions_ideal (law : ContDiff ℝ ∞ e.product) [S.Normal] :
    e.ideal (e.directions S) := by
  intro x y hy
  have stay (t : ℝ) : e.Ad (e.exp (t • x)) y ∈ e.directions S := by
    unfold directions at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      apply mem_directions
      intro r
      rw [← map_smul,e.exp_Ad]
      exact Subgroup.Normal.conj_mem _ (hz r) _
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  apply (e.directions S).isClosed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.mp (ad_deriv_apply law x y))
  apply Eventually.of_forall
  intro t
  rw [zero_add,zero_smul,e.zero,e.Ad_one]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (stay t) hy)

end QINilpotent.ExpChart
