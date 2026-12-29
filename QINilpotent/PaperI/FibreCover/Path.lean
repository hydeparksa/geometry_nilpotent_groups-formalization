module

public import QINilpotent.PaperI.HorizontalControl.Graded

/-! Lifting a Lipschitz path through a graded projection which is the identity on the first stratum. -/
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
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N] [IsIsometricSMul N N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {π : G →* N} (h : Flow.Graded d j e i π LinearMap.id)

include H T h

theorem over_lift {f : ℝ → N} (hf : LipschitzWith K f) {x : G} (base : π x = f 0) :
    ∃ (g : ℝ → G) (J : ℝ≥0), LipschitzWith J g ∧ g 0 = x ∧ π ∘ g = f := by
  have : LocallyCompactSpace N := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨_,hp⟩ := T.horizontal.proj_lip
  obtain ⟨_,hπ⟩ := graded_lip H T h
  let u (t : ℝ) := (π x)⁻¹ * f t
  have hu : LipschitzWith _ u := (isometry_mul_left _).lipschitzWith.comp hf
  have ho : u 0 = 1 := by rw [show u 0 = (π x)⁻¹ * f 0 from rfl,base,inv_mul_cancel]
  obtain ⟨_,hb⟩ := lift_bound H.horizontal
  obtain ⟨k,hk,hl,hp'⟩ := based_lift _ hb (hp.comp hu) (by
    simp only [Function.comp_apply,ho,T.horizontal.one])
  have he : π ∘ k = u := by
    refine lifts_eq T (hπ.comp hl) hu (by simp [hk,ho]) (fun t => ?_)
    exact (h.horizontal T H (k t)).trans (hp' t)
  refine ⟨fun t => x * k t,_,(isometry_mul_left x).lipschitzWith.comp hl,by simp [hk],?_⟩
  funext t
  change π (x * k t) = f t
  rw [map_mul,show π (k t) = (π x)⁻¹ * f t from congrFun he t,mul_inv_cancel_left]

end QINilpotent.PaperI.Geometry
