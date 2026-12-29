module

public import QINilpotent.PaperI.BoxRecords.Limits

/-! All earlier aspect ratios enjoy the same bound after division by the selected error, uniformly in the new centre and radius. -/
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
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
namespace Record
variable (z : Record f M U Q κ σ C n)

omit [FiniteDimensional ℝ V]

theorem prior_estimate (hj : 0 < j) (h : j ≤ z.m)
    {b : G} {r : ℝ} (ok : BoxRange κ z.R (z.t * (aspectAt j)⁻¹) r (dist 1 b)) :
    ∀ w ∈ Q, ‖M.error f U z.ω b r (z.t * (aspectAt j)⁻¹) w‖ ≤ z.ε * aspectAt j ^ σ := by
  have he : z.t * (aspectAt j)⁻¹ = aspectAt (z.m-j) := (aspect_sub h).symm
  have m := z.prior (z.m-j) (by omega)
  intro w hw
  have hp := aspect_pos j
  have ht := z.tpos
  have bnd := m b r (he ▸ ok) w hw
  rw [← he] at bnd
  rw [Real.mul_rpow ht.le (inv_pos.mpr hp).le,Real.inv_rpow hp.le,
    Real.rpow_neg hp.le,inv_inv,← mul_assoc] at bnd
  exact bnd

theorem half_bound {b : G} {r : ℝ} (ok : BoxRange κ z.R (z.t/2) r (dist 1 b)) :
    ∀ w ∈ Q, ‖M.error f U z.ω b r (z.t/2) w‖ ≤ z.ε * (2:ℝ)^σ := by
  have late := z.late
  have h : 1 ≤ z.m := by omega
  simpa only [aspectAt,pow_one,← div_eq_mul_inv] using
    z.prior_estimate (by decide : 0 < 1) h (b := b) (r := r)
      (by simpa only [aspectAt,pow_one,← div_eq_mul_inv] using ok)

end Record

end QINilpotent.PaperI.Geometry
