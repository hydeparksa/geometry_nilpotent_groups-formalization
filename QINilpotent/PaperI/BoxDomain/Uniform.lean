module

public import QINilpotent.PaperI.BoxSamples.Theorem

/-! The Lipschitz bound for a substitution is linear in an upper bound on the generator map. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {H} (U : Substitution H) [IsIsometricSMul G G]

theorem Substitution.uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : V →ₗ[ℝ] V) (b : ℝ), 0 < b → (∀ v, ‖A v‖ ≤ b * ‖v‖) →
      ∀ x y, dist (U.act A x) (U.act A y) ≤ C * b * dist x y := by
  obtain ⟨K,hK⟩ := lift_bound H.horizontal
  obtain ⟨B,hB⟩ := line_control (Z := G) H K
  refine ⟨B,B.coe_nonneg,?_⟩
  intro A b hb h x y
  let L := (b⁻¹ • LinearMap.id : V →ₗ[ℝ] V)
  have he (v : V) : ‖(L.comp A) v‖ ≤ ‖v‖ := by
    change ‖b⁻¹ • A v‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hb]
    exact h v
  have t := hB (U.act (L.comp A)) (fun w v => by
    have t := dist_mul_left (U.act (L.comp A) w) 1 (H.horizontal.lift ((L.comp A) v))
    rw [mul_one] at t
    rw [map_mul,U.lift,t]
    exact (hK _).trans (mul_le_mul_of_nonneg_left (he v) K.coe_nonneg))
  have g := t.dist_le_mul x y
  rw [U.comp,MonoidHom.comp_apply,MonoidHom.comp_apply,U.scale (inv_pos.mpr hb)] at g
  change dist (D.δ b⁻¹ (U.act A x)) (D.δ b⁻¹ (U.act A y)) ≤ _ at g
  rwa [D.scale (inv_pos.mpr hb),inv_mul_le_iff₀ hb,← mul_assoc,mul_comm b] at g

end QINilpotent.PaperI.Geometry
