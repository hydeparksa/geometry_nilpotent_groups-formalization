module

public import QINilpotent.PaperI.Gauges.Directions

/-! The logarithmic rate is unique up to null sets. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [IsProbabilityMeasure μ]
    {f : ℝ → Ω → E} {a v w : Ω → E}

theorem Rate.unique (h : Rate μ f a v) (k : Rate μ f a w) : v =ᵐ[μ] w := by
  have hs := h.quot.sub k.quot
  have z : lpNorm (fun ω => v ω - w ω) 1 μ = 0 := by
    have hh := hs.norm (p := 1) le_rfl (by simp)
    simp only [sub_self] at hh
    exact tendsto_nhds_unique hh (show Tendsto (fun _ : ℝ => lpNorm (0 : Ω → E) 1 μ)
      (𝓝[≠] 0) (𝓝 0) by simp)
  have he := (ENNReal.toReal_eq_zero_iff _).mp z
  have h0 := (eLpNorm_eq_zero_iff (p := 1) (by simp)).mp
    (he.resolve_right (hs.target 1 (by simp)).eLpNorm_ne_top)
  exact h0.mono fun _ hw => sub_eq_zero.mp hw

end QINilpotent.PaperI.Scaling
