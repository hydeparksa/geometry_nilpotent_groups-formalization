module

public import QINilpotent.PaperI.NetCurve.Compare

/-! A polynomial bound and an inverse polynomial modulus, uniform in an auxiliary parameter. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {Ω E F U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup U]
    {f : Ω → E → F} {g : Ω → E → U} {h : Ω → F → U}

structure Controlled (f : Ω → E → F) : Prop where
  size : ∃ k : ℕ, 0 < k ∧ ∀ᶠ R : ℝ in atTop, ∀ ω x, ‖x‖ ≤ R → ‖f ω x‖ ≤ R^k
  change : ∀ k : ℕ, ∃ d : ℕ, ∀ᶠ R : ℝ in atTop, ∀ ω x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
    dist x y ≤ (R^d)⁻¹ → dist (f ω x) (f ω y) ≤ (R^k)⁻¹

namespace Controlled

theorem pull {I : Type*} (p : Controlled f) (s : I → Ω) :
    Controlled (fun i => f (s i)) := by
  obtain ⟨k,hk,h⟩ := p.size
  refine ⟨⟨k,hk,h.mono fun _ m i => m (s i)⟩,fun j => ?_⟩
  obtain ⟨d,t⟩ := p.change j
  exact ⟨d,t.mono fun _ m i => m (s i)⟩

theorem pair (p : Controlled f) (q : Controlled g) :
    Controlled (fun ω x => (f ω x,g ω x)) := by
  obtain ⟨k,hk,a⟩ := p.size
  obtain ⟨m,hm,b⟩ := q.size
  refine ⟨⟨max k m,lt_max_of_lt_left hk,?_⟩,fun j => ?_⟩
  · filter_upwards [a,b,eventually_ge_atTop (1:ℝ)] with R ha hb hR ω x hx
    rw [Prod.norm_def]
    exact max_le ((ha ω x hx).trans (pow_le_pow_right₀ hR (le_max_left _ _)))
      ((hb ω x hx).trans (pow_le_pow_right₀ hR (le_max_right _ _)))
  · obtain ⟨u,hu⟩ := p.change j
    obtain ⟨v,hv⟩ := q.change j
    refine ⟨max u v,?_⟩
    filter_upwards [hu,hv,eventually_ge_atTop (1:ℝ)] with R a b hR ω x y hx hy hd
    have hr := zero_lt_one.trans_le hR
    rw [← one_div] at hd
    rw [Prod.dist_eq]
    exact max_le (a ω x y hx hy (by rw [← one_div]; exact hd.trans (one_div_le_one_div_of_le
      (by positivity) (pow_le_pow_right₀ hR (le_max_left u v)))))
      (b ω x y hx hy (by rw [← one_div]; exact hd.trans (one_div_le_one_div_of_le
        (by positivity) (pow_le_pow_right₀ hR (le_max_right u v)))))

end Controlled

end QINilpotent.PaperI.Geometry
