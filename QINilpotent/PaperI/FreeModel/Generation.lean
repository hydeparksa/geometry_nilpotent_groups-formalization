module

public import QINilpotent.PaperI.FreeModel.Lift

/-! The generators are independent, as one sees by mapping to the
additive group. They determine homomorphisms even without continuity. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}

namespace Generator
variable (F : Generator e i c)
include F

theorem injective [FiniteDimensional ℝ V] (hc : 0 < c) : Function.Injective i := by
  intro u v huv
  have eq := congrArg (F.hom (abelian V hc) le_rfl LinearMap.id) (congrArg e.exp huv)
  rw [F.hom_lift,F.hom_lift] at eq
  exact (additive V).exp.injective eq

omit [FiniteDimensional ℝ L] in
theorem generate (N : Submodule ℝ L) (first : ∀ v, i v ∈ N)
    (step : ∀ v y, y ∈ N → e.ad (i v) y ∈ N) : N = ⊤ := by
  apply top_unique
  rw [← F.total]
  exact iSup_le (stratum_le first step)

theorem ext {K : Type*} [Monoid K] {f g : G →* K}
    (h : ∀ v, f (e.exp (i v)) = g (e.exp (i v))) : f = g := by
  let S := f.eqLocus g
  have first (v : V) : i v ∈ e.directions S := by
    apply ExpChart.mem_directions
    intro t
    rw [← map_smul]
    exact h _
  have full : S = ⊤ := ExpChart.top_of_directions F.central.smooth
    (F.generate _ first (fun v _ hy => ExpChart.ad_directions F.central.smooth (first v) hy))
  exact MonoidHom.ext ((S.eq_top_iff').mp full)

end Generator

end QINilpotent.PaperI.Geometry.Free
