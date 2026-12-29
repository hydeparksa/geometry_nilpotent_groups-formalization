module

public import QINilpotent.PaperI.CurveLift.Stability

/-! A curve whose first projection lies in a fixed subspace stays in one coset. -/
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
    [FiniteDimensional ℝ V] (E : Submodule ℝ V)

include H

theorem curve_in_leaf {f : ℝ → G} (hf : LipschitzWith K f) (one : f 0 = 1)
    (hp : ∀ t, H.horizontal.p (f t) ∈ E) (t : ℝ) : f t ∈ H.horizontal.H E := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨_,ha⟩ := H.horizontal.proj_lip
  let u (s : ℝ) : E := ⟨H.horizontal.p (f s),hp s⟩
  have hu : LipschitzWith _ u := LipschitzWith.of_dist_le_mul fun s r =>
    (ha.comp hf).dist_le_mul s r
  have h₀ : u 0 = 0 := Subtype.ext (by
    change H.horizontal.p (f 0) = 0
    rw [one,H.horizontal.one])
  obtain ⟨C,hC⟩ := lift_bound (H.leaf E).horizontal
  obtain ⟨g,ho,hg,hq⟩ := based_lift _ hC hu h₀
  let k (s : ℝ) := (g s).val
  have kl : LipschitzWith _ k := LipschitzWith.of_dist_le_mul fun s r => hg.dist_le_mul s r
  have eq : f = k := by
    refine lifts_eq H hf kl (one.trans (congrArg Subtype.val ho).symm) (fun s => ?_)
    have h := hq s
    rw [H.leaf_projection] at h
    exact congrArg Subtype.val h.symm
  rw [eq]
  exact (g t).property

theorem curve_in_coset {f : ℝ → G} (hf : LipschitzWith K f)
    (hp : ∀ t, H.horizontal.p (f t) ∈ E) (t : ℝ) :
    (f 0)⁻¹ * f t ∈ H.horizontal.H E := by
  refine curve_in_leaf H E (f := fun s => (f 0)⁻¹ * f s)
    ((isometry_mul_left _).lipschitzWith.comp hf) (inv_mul_cancel _) ?_ t
  intro s
  rw [H.horizontal.add,H.horizontal.inv]
  exact E.add_mem (E.neg_mem (hp 0)) (hp s)

end QINilpotent.PaperI.Geometry
