module

public import QINilpotent.PaperI.VariationContinuity.System

/-! The maps in a first crossing are linear changes on the two sides of an ordinary rebased map. Their word lifts transform accordingly. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise
open Variation

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
variable {ρ : ℝ}

variable [IsIsometricSMul G G]
namespace Record
variable (z : Record f M U Q κ σ C n)

noncomputable def back := (stretch f z.r⁻¹ z.t⁻¹).comp (clean f)

omit [FiniteDimensional ℝ V] [IsIsometricSMul G G] in
theorem compose :
    z.X = z.back ∘ (M.move z.ω z.b ∘ U.act (stretch f z.r z.t)) := by
  funext x
  exact M.box_eq f U _ _ z.range.rpos _ _

omit [FiniteDimensional ℝ V] [IsIsometricSMul G G] in
theorem X_one : z.X 1 = 0 := by
  simp [z.compose,Family.move]

theorem X_lip : ∃ J, LipschitzWith J z.X := by
  rw [z.compose]
  obtain ⟨_,hl⟩ := act_lip U (stretch f z.r z.t)
  exact ⟨_,z.back.toContinuousLinearMap.lipschitzWith.comp ((M.move_lip _ _).comp hl)⟩

theorem X_travel (w : List V) :
    travel H z.X w = U.act z.back (travel H (M.move z.ω z.b) (w.map (stretch f z.r z.t))) := by
  obtain ⟨_,hl⟩ := act_lip U (stretch f z.r z.t)
  rw [z.compose,travel_post U z.back ((M.move_lip _ _).comp hl),travel_pre]

end Record

end QINilpotent.PaperI.Geometry
