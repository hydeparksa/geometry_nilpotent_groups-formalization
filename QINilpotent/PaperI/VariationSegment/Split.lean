module

public import QINilpotent.PaperI.VariationSegment.Crude

/-! Factor the linear motion out of each segment. Concatenation then transports the earlier error by the later linear motion. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
variable {γ : ℝ → G} {a : V} {s m t : ℝ} {S : Set ℝ} {u : ℝ → V} {ε K : ℝ}

def step (P : Horizontal e D V) (a : V) (s t : ℝ) : G := P.lift ((t-s) • a)

def segment (P : Horizontal e D V) (a : V) (γ : ℝ → G) (s t : ℝ) : G :=
  (step P a s t)⁻¹ * (γ s)⁻¹ * γ t

theorem step_mul (P : Horizontal e D V) (a : V) (s m t : ℝ) :
    step P a s m * step P a m t = step P a s t := by
  simp only [step,Horizontal.lift,map_smul,← e.line,show m-s+(t-m) = t-s by ring]

theorem segment_mul (P : Horizontal e D V) (a : V) (γ : ℝ → G) (s m t : ℝ) :
    segment P a γ s t = transport P ((t-m) • a) (segment P a γ s m) * segment P a γ m t := by
  change _ = (step P a m t)⁻¹ * segment P a γ s m * step P a m t * segment P a γ m t
  unfold segment
  rw [← step_mul P a s m t,mul_inv_rev]
  group

theorem relative_update (P : Horizontal e D V) (a : V) (γ : ℝ → G) (s t : ℝ) (g : G) :
    (g * step P a s t)⁻¹ * γ t =
      transport P ((t-s) • a) (g⁻¹ * γ s) * segment P a γ s t := by
  change _ = (step P a s t)⁻¹ * (g⁻¹ * γ s) * step P a s t * segment P a γ s t
  unfold segment
  group

end QINilpotent.PaperI.Geometry.Variation
