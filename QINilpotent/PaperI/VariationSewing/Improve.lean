module

public import QINilpotent.PaperI.VariationSewing.Half

/-! A uniform estimate on the midpoint defect improves any preliminary bound by a fixed contraction. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {s t a b d : ℝ}
variable {S : Set ℝ}
variable {E : Type*} [NormedAddCommGroup E] {g : ℝ → ℝ → E} {C K : ℝ}

def Controlled (S : Set ℝ) (g : ℝ → ℝ → E) (C : ℝ) :=
  ∀ {s t : ℝ}, Short S s t → ‖g s t‖ ≤ C * scale s t ^ 2

def DefectBound (S : Set ℝ) (g : ℝ → ℝ → E) (C : ℝ) :=
  ∀ {s t : ℝ}, Short S s t →
    ‖g s t - (g s (midpoint ℝ s t) + g (midpoint ℝ s t) t)‖ ≤ C * scale s t ^ 2

theorem Controlled.improve (h : Controlled S g K) (cv : Convex ℝ S) (bd : DefectBound S g C) :
    Controlled S g (ratio * K + C) := by
  intro s t st
  obtain ⟨hl,hr⟩ := st.halves cv
  have a := (norm_add_le _ _).trans (add_le_add (h hl) (h hr))
  rw [scale_half (left_dist s t),scale_half (right_dist s t)] at a
  have d := bd st
  rw [norm_sub_rev] at d
  refine (norm_le_norm_add_norm_sub _ _).trans ((add_le_add a d).trans_eq ?_)
  unfold ratio
  ring

theorem Controlled.of_quadratic (hk : 0 ≤ K)
    (bd : ∀ {s t : ℝ}, Short S s t → ‖g s t‖ ≤ K * dist s t ^ 2) :
    Controlled S g K :=
  fun {_ _} st => (bd st).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg (dist_le_scale st.small) _) hk)

end QINilpotent.PaperI.Geometry.Variation
