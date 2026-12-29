module

public import QINilpotent.PaperI.BoxFamily.Free

/-! Families of first-coordinate maps on the free group, with an additional centre in that group. -/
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

structure Family (G V Ω : Type*) [MetricSpace G] [NormedAddCommGroup V] where
  good : ℝ → Ω → Prop
  p : Ω → G → V
  K : ℝ≥0
  lip : ∀ ω, LipschitzWith K (p ω)

variable (M : Family G V Ω)

def Family.move (ω : Ω) (b x : G) : V := M.p ω (b*x) - M.p ω b

noncomputable def Family.ordinary (D : Dilations G) (ω : Ω) (b : G) (r : ℝ) :=
  normalFirst D r⁻¹ (M.move ω b)

def Family.range (R : ℝ) (ω : Ω) (b : G) (r : ℝ) :=
  M.good R ω ∧ R ≤ r ∧ r ≤ R^2 ∧ dist 1 b ≤ R^4

variable [IsIsometricSMul G G]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ V]

omit [NormedSpace ℝ V] in
theorem Family.move_lip (ω : Ω) (b : G) : LipschitzWith M.K (M.move ω b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [move,move,dist_sub_right]
  simpa only [dist_mul_left] using (M.lip ω).dist_le_mul (b*x) (b*y)

theorem Family.ordinary_lip (D : Dilations G) (ω : Ω) (b : G) {r : ℝ} (hr : 0 < r) :
    LipschitzWith M.K (M.ordinary D ω b r) :=
  normal_lip (M.move_lip ω b) (inv_pos.mpr hr) D

omit [IsIsometricSMul G G] in
theorem Family.ordinary_one (D : Dilations G) (ω : Ω) (b : G) (r : ℝ) :
    M.ordinary D ω b r 1 = 0 := by simp [ordinary,normalFirst,move]

end QINilpotent.PaperI.Geometry
