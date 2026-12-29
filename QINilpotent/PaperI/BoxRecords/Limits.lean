module

public import QINilpotent.PaperI.BoxRecords.Data

/-! At the chosen scales the errors vanish, whilst division by the desired rate tends to infinity. -/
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
variable (z : ∀ n : ℕ, Record f M U Q κ σ C n)

omit [FiniteDimensional ℝ V]

theorem height_large : Tendsto (fun n => (z n).R) atTop atTop :=
  tendsto_atTop_mono (fun n => (z n).large) tendsto_natCast_atTop_atTop

theorem radius_large : Tendsto (fun n => (z n).r) atTop atTop :=
  tendsto_atTop_mono (fun n => (z n).range.lo) (height_large z)

theorem index_large : Tendsto (fun n => (z n).m) atTop atTop :=
  tendsto_atTop_mono (fun n => (z n).late.le) tendsto_id

theorem ratio_large : Tendsto (fun n => (z n).t) atTop atTop :=
  aspect_large.comp (index_large z)

theorem error_small : Tendsto (fun n => (z n).ε) atTop (𝓝 0) := by
  have t := ((tendsto_rpow_neg_atTop (half_pos (z 0).hs)).comp aspect_large).const_mul C
  rw [mul_zero] at t
  exact squeeze_zero' (Eventually.of_forall fun n => (z n).epos.le)
    (Eventually.of_forall fun n => bar_small (z n).hc.le (z n).hs (z n).late.le) t

theorem relative_large : Tendsto (fun n => (z n).t^σ * (z n).ε) atTop atTop := by
  apply (bar_large (z 0).hc (z 0).hs).congr
  intro n
  rw [ε,mul_left_comm,← Real.rpow_add (z n).tpos,add_neg_cancel,Real.rpow_zero,mul_one]

theorem inv_bound : ∀ᶠ n in atTop, (z n).ε⁻¹ ≤ (z n).t^σ := by
  filter_upwards [(relative_large z).eventually (eventually_ge_atTop (1:ℝ))] with n hn
  rwa [← one_div,div_le_iff₀ (z n).epos]

end Record

end QINilpotent.PaperI.Geometry
