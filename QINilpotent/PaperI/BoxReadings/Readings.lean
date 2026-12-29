module

public import QINilpotent.PaperI.BoxReadings.Undo

/-! The quantities tested in the contradiction are exactly the scaled readings of the original path, including the moving test direction. -/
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
variable {q : L →ₗ[ℝ] Z} (hq : Realises H τ q)

noncomputable def letters (w : List V) := w.map (stretch f z.r z.t)

noncomputable def endpt (w : List V) := travel H (M.move z.ω z.b) (z.letters w)

noncomputable def divisor := z.ε⁻¹ * (Variation.factor z.r z.t)⁻¹

include hq

theorem measure₂_eq (w v : List V) (x : V) :
    measure₂ U f q z.r z.t z.ε z.X w v x =
      z.divisor • q (H.truncation.w (z.endpt w) (stretch f z.r z.t x) -
        H.truncation.w (z.endpt v) (stretch f z.r z.t x)) := by
  rw [measure₂,z.X_travel,z.X_travel,map_smul,map_sub,z.undo_w hq,z.undo_w hq,← smul_sub,
    ← map_sub,smul_smul]
  rfl

theorem measure₃_eq (w : List V) :
    measure₃ U f q z.r z.t z.ε z.X w =
      z.divisor • q (H.truncation.z (z.endpt w)) := by
  rw [measure₃,z.X_travel,map_smul,z.undo_z hq,smul_smul]
  rfl

theorem measure₃_sub (w v : List V) :
    measure₃ U f q z.r z.t z.ε z.X w - measure₃ U f q z.r z.t z.ε z.X v =
      z.divisor • q (H.truncation.z (z.endpt w) - H.truncation.z (z.endpt v)) := by
  rw [z.measure₃_eq hq,z.measure₃_eq hq,← smul_sub,← map_sub]

end Record

end QINilpotent.PaperI.Geometry
