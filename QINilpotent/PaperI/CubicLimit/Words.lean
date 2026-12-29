module

public import QINilpotent.PaperI.CubicLimit.Savings

/-! Dilation of a word multiplies its length exactly. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [IsProbabilityMeasure μ] [FiniteDimensional ℝ Z]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ε : ℝ} {f : List V → Ω → Z}

theorem cost_scale (w : List V) {r : ℝ} (hr : 0 ≤ r) :
    wordCost (w.map (fun v => r • v)) = r * wordCost w := by
  induction w with
  | nil => simp [wordCost]
  | cons v w ih =>
    rw [List.map_cons,wordCost,wordCost,ih,norm_smul,Real.norm_of_nonneg hr,mul_add]

theorem cubic_saving (hε : 0 < ε) (h : Growth μ wordCost (3-ε) f) (w : List V) :
    Tendsto (fun z : ℕ × Ω => dy z.1 ^ 3 • f (w.map (fun v => radius z.1 • v)) z.2)
      (samples μ) (𝓝 0) := by
  have hw (n : ℕ) :
      wordCost (w.map (fun v => radius n • v)) ≤ max 1 (wordCost w) * radius n := by
    rw [cost_scale w (radius_pos n).le,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (radius_pos n).le
  apply MomentLimit.samples (f := fun n ω => dy n ^ 3 • f (w.map (fun v => radius n • v)) ω)
  apply MomentLimit.coordinates
  intro l
  simp only [map_zero,map_smul]
  exact scalar_saving hε (le_max_left 1 _) hw (h l)

end QINilpotent.PaperI.Geometry
