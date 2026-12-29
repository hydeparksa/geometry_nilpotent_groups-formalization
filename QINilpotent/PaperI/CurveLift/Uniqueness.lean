module

public import QINilpotent.PaperI.CurveLift.Existence

/-! A common first projection determines every increment of a Lipschitz curve. -/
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
    {f g : ℝ → G}

include H

theorem lifts_eq (hf : LipschitzWith K f) (hg : LipschitzWith J g) (eq : f 0 = g 0)
    (hp : ∀ t, H.horizontal.p (f t) = H.horizontal.p (g t)) : f = g := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  funext t
  exact mul_inv_eq_one.mp ((H.curve_quotient hf hg hp t).trans (by rw [eq,mul_inv_cancel]))

theorem curve_bound {C : ℝ≥0} (hC : ∀ v, dist 1 (H.horizontal.lift v) ≤ C * ‖v‖)
    (hf : LipschitzWith J f) (hp : LipschitzWith K (H.horizontal.p ∘ f)) :
    LipschitzWith (C*K) f := by
  let g (t : ℝ) := (f 0)⁻¹ * f t
  have hg : LipschitzWith J g := LipschitzWith.of_dist_le_mul fun s t => by
    simpa only [g,dist_mul_left] using hf.dist_le_mul s t
  have ho : g 0 = 1 := inv_mul_cancel _
  have hx : LipschitzWith K (H.horizontal.p ∘ g) := LipschitzWith.of_dist_le_mul fun s t => by
    simpa only [Function.comp_apply,g,H.horizontal.add,dist_add_left] using hp.dist_le_mul s t
  obtain ⟨k,hk,hL,hp'⟩ := based_lift H.horizontal hC hx (by
    simp only [Function.comp_apply,ho,H.horizontal.one])
  have he := lifts_eq H hL hg (hk.trans ho.symm) hp'
  rw [he] at hL
  exact LipschitzWith.of_dist_le_mul fun s t => by
    simpa only [g,dist_mul_left] using hL.dist_le_mul s t

end QINilpotent.PaperI.Geometry
