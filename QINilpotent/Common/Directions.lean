module

public import QINilpotent.Common.LieChart
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The span of the one-parameter subgroups contained in a subgroup
is closed under brackets, even when the subgroup is not closed. -/
@[expose] public section
namespace QINilpotent.ExpChart
open Filter Topology
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (e : ExpChart G L) (S : Subgroup G)

def directions : Submodule ℝ L :=
  Submodule.span ℝ {x | ∀ t : ℝ, e.exp (t • x) ∈ S}

theorem mem_directions {x : L} (h : ∀ t : ℝ, e.exp (t • x) ∈ S) : x ∈ e.directions S :=
  Submodule.subset_span h

variable {e S} [IsTopologicalGroup G]

theorem Ad_directions {g : G} (hg : g ∈ S) {x : L} (hx : x ∈ e.directions S) :
    e.Ad g x ∈ e.directions S := by
  unfold directions at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    apply mem_directions
    intro t
    rw [← map_smul,e.exp_Ad]
    exact S.mul_mem (S.mul_mem hg (hy t)) (S.inv_mem hg)
  | zero => simp
  | add y z _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul r y _ a => rw [map_smul]; exact Submodule.smul_mem _ r a

variable [FiniteDimensional ℝ L] (law : ContDiff ℝ ∞ e.product)

include law in
theorem ad_directions {x y : L} (hx : x ∈ e.directions S) (hy : y ∈ e.directions S) :
    e.ad x y ∈ e.directions S := by
  unfold directions at hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    apply (e.directions S).isClosed_of_finiteDimensional.mem_of_tendsto
      (hasDerivAt_iff_tendsto_slope_zero.mp (ad_deriv_apply law a y))
    apply Eventually.of_forall
    intro s
    rw [zero_add,zero_smul,e.zero,e.Ad_one]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Ad_directions (ha s) hy) hy)
  | zero => simp
  | add a b _ _ h g => rw [map_add,add_apply]; exact Submodule.add_mem _ h g
  | smul r a _ h => rw [map_smul,smul_apply]; exact Submodule.smul_mem _ r h

end QINilpotent.ExpChart
