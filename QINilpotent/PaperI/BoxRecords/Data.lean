module

public import QINilpotent.PaperI.BoxRecords.First

/-! The error scale, the distinguished block and the divided displacement of a first crossing. -/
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

noncomputable def t := aspectAt z.m

noncomputable def ε := bar C σ n * z.t^(-σ)

noncomputable def X := M.box f U z.ω z.b z.r z.t

noncomputable def A := M.slope f U z.ω z.b z.r z.t

noncomputable def u (w : G) := z.ε⁻¹ • (z.X w - z.A (H.horizontal.p w))

theorem tpos : 0 < z.t := z.range.tpos

theorem two : 2 ≤ z.t := by
  have p := aspect_mono (show 1 ≤ z.m by have := z.late; omega)
  simpa only [t,aspectAt,pow_one] using p

theorem epos : 0 < z.ε := by
  have ht := z.tpos
  exact mul_pos (z.hc.trans_le (bar_ge z.hc.le z.hs n)) (by positivity)

theorem block : IsBlock f z.A := M.slope_block _ _ _ _ _ _

theorem error (w : G) : z.ε • z.u w = M.error f U z.ω z.b z.r z.t w :=
  smul_inv_smul₀ z.epos.ne' _

theorem witness : 1 < ‖z.u z.w‖ := by
  rw [← mul_lt_mul_iff_right₀ z.epos,mul_one,← Real.norm_of_nonneg z.epos.le,
    ← norm_smul,z.error,Real.norm_of_nonneg z.epos.le]
  exact z.bad

theorem matching (j : ι) : piece f (f.w j) (z.u (H.horizontal.lift (f.e j))) = 0 := by
  rw [u,map_smul]
  change z.ε⁻¹ • piece f (f.w j) (remainderMap f H.horizontal z.X _) = _
  rw [remainder_zero,smul_zero]

end Record

end QINilpotent.PaperI.Geometry
