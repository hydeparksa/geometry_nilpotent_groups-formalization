module

public import QINilpotent.PaperI.WordLift.Arc

/-! Reparametrisation and continuity of the lift at fixed times. -/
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

include hu

theorem arc_change {v : ℝ → ℝ} (hv : LipschitzWith J v) (s : ℝ) :
    arc H (u ∘ v) s = (arc H u (v 0))⁻¹ * arc H u (v s) := by
  obtain ⟨one,⟨_,hl⟩,hp⟩ := arc_spec H (hu.comp hv)
  obtain ⟨_,⟨_,hg⟩,hq⟩ := arc_spec H hu
  refine congrFun (lifts_eq H hl
    ((isometry_mul_left (arc H u (v 0))⁻¹).lipschitzWith.comp (hg.comp hv))
    (by simp [one]) (fun t => ?_)) s
  simp only [hp,Function.comp_apply,H.horizontal.add,H.horizontal.inv,hq]
  abel

theorem arc_speed (r s : ℝ) : arc H (fun t => u (r*t)) s = arc H u (r*s) := by
  have hr : LipschitzWith ‖r‖₊ (fun t : ℝ => r*t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,coe_nnNorm]
  simpa only [Function.comp_def,mul_zero,(arc_spec H hu).1,inv_one,one_mul] using
    arc_change H hu hr s

theorem arc_tendsto {I : Type*} {l : Filter I} {w : I → ℝ → V}
    (hw : ∀ᶠ j in l, LipschitzWith J (w j))
    (ht : ∀ s, Tendsto (fun j => w j s) l (𝓝 (u s))) (s : ℝ) :
    Tendsto (fun j => arc H (w j) s) l (𝓝 (arc H u s)) := by
  obtain ⟨C,hC⟩ := lift_bound H.horizontal
  refine lifts_tendsto H (u := fun j => arc H (w j))
    (hw.mono fun _ h => (arc_spec H h).1) (hw.mono fun _ h => arc_bound H h hC)
    (arc_bound H hu hC) (arc_spec H hu).1 (fun t => ?_) s
  rw [(arc_spec H hu).2.2]
  apply ((ht t).sub (ht 0)).congr'
  filter_upwards [hw] with j hj
  exact ((arc_spec H hj).2.2 t).symm

end QINilpotent.PaperI.Geometry
