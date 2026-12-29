module

public import QINilpotent.PaperI.Extension.Compare

/-! The canonical based lift of the increments of a first path. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {u : ℝ → V} (hu : LipschitzWith K u)

noncomputable def arc (u : ℝ → V) : ℝ → G :=
  Classical.epsilon (fun g : ℝ → G => g 0 = 1 ∧ (∃ J, LipschitzWith J g) ∧
    ∀ t, H.horizontal.p (g t) = u t - u 0)

include hu
theorem arc_spec :
    arc H u 0 = 1 ∧ (∃ J, LipschitzWith J (arc H u)) ∧
      ∀ t, H.horizontal.p (arc H u t) = u t - u 0 := by
  obtain ⟨_,hC⟩ := lift_bound H.horizontal
  have hh : LipschitzWith K (fun t => u t - u 0) := LipschitzWith.of_dist_le_mul fun s t => by
    simpa only [dist_sub_right] using hu.dist_le_mul s t
  obtain ⟨g,one,hg,hp⟩ := based_lift _ hC hh (sub_self _)
  exact Classical.epsilon_spec (p := fun g : ℝ → G => g 0 = 1 ∧ (∃ J, LipschitzWith J g) ∧
    ∀ t, H.horizontal.p (g t) = u t - u 0) ⟨g,one,⟨_,hg⟩,hp⟩

theorem arc_bound {C : ℝ≥0} (hC : ∀ v, dist 1 (H.horizontal.lift v) ≤ C * ‖v‖) :
    LipschitzWith (C*K) (arc H u) := by
  obtain ⟨_,⟨_,hl⟩,hp⟩ := arc_spec H hu
  refine curve_bound H hC hl (LipschitzWith.of_dist_le_mul fun s t => ?_)
  rw [Function.comp_apply,Function.comp_apply,hp,hp,dist_sub_right]
  exact hu.dist_le_mul s t

end QINilpotent.PaperI.Geometry
