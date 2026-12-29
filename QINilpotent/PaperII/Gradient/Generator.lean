module

public import QINilpotent.PaperII.Average.Dyadic

/-! Generators of the one-parameter actions. Uniform bounds for
derivatives of approximants pass to the limit by taking difference
quotients. No convergence of the derivatives is needed. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace OrthogonalAction

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : OrthogonalAction G E)
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {v : L} {u w : E}

def OrbitDeriv (e : ExpChart G L) (v : L) (u w : E) : Prop :=
  HasDerivAt (fun s : ℝ => ρ.act (e.exp (s • v)) u) w 0

variable {ρ}

theorem OrbitDeriv.at_time (h : ρ.OrbitDeriv e v u w) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ρ.act (e.exp (s • v)) u) (ρ.act (e.exp (t • v)) w) t := by
  have d := (ρ.act (e.exp (t • v))).hasFDerivAt.comp_hasDerivAt 0 h
  rw [hasDerivAt_iff_tendsto_slope_zero] at d ⊢
  simpa only [Function.comp_apply,← ρ.mul,← e.line,zero_add,add_zero] using d

theorem OrbitDeriv.unique {z : E} (h : ρ.OrbitDeriv e v u w) (k : ρ.OrbitDeriv e v u z) : w = z :=
  HasDerivAt.unique h k

theorem OrbitDeriv.sub {a b : E} (h : ρ.OrbitDeriv e v u w) (k : ρ.OrbitDeriv e v a b) :
    ρ.OrbitDeriv e v (u-a) (w-b) := by
  simpa only [OrbitDeriv,map_sub] using HasDerivAt.fun_sub h k

theorem OrbitDeriv.sum {τ : Type*} {a b : τ → E} {s : Finset τ}
    (h : ∀ j ∈ s, ρ.OrbitDeriv e v (a j) (b j)) :
    ρ.OrbitDeriv e v (∑ j ∈ s, a j) (∑ j ∈ s, b j) := by
  simp only [OrbitDeriv,_root_.map_sum]
  exact HasDerivAt.fun_sum h

theorem OrbitDeriv.smul (h : ρ.OrbitDeriv e v u w) (r : ℝ) :
    ρ.OrbitDeriv e v (r • u) (r • w) := by
  simp only [OrbitDeriv,map_smul]
  exact HasDerivAt.const_smul r h

theorem OrbitDeriv.change_time (h : ρ.OrbitDeriv e v u w) (r : ℝ) :
    HasDerivAt (fun s : ℝ => ρ.act (e.exp ((r*s) • v)) u) (r • w) 0 := by
  have d : HasDerivAt (fun t => r*t) r (0 : ℝ) := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul r
  exact HasDerivAt.scomp_of_eq 0 h d (mul_zero r).symm

theorem OrbitDeriv.displacement (h : ρ.OrbitDeriv e v u w) (t : ℝ) :
    ‖ρ.act (e.exp (t • v)) u - u‖ ≤ ‖w‖ * ‖t‖ := by
  simpa only [zero_smul,e.zero,ρ.one,sub_zero] using
    (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (h.at_time s).hasDerivWithinAt) (C := ‖w‖)
      (fun s _ => (ρ.norm _ _).le) (mem_univ 0) (mem_univ t)

theorem OrbitDeriv.closed_bound (h : ρ.OrbitDeriv e v u w) {a b : ℕ → E}
    (lim : Tendsto a atTop (𝓝 u)) (der : ∀ n, ρ.OrbitDeriv e v (a n) (b n))
    {C : ℝ} (bd : ∀ n, ‖b n‖ ≤ C) : ‖w‖ ≤ C := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp h).norm
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ne : t ≠ 0 := ht
  simp only [zero_add,zero_smul,e.zero,ρ.one,norm_smul,norm_inv]
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr ne),mul_comm]
  apply le_of_tendsto ((((ρ.act (e.exp (t • v))).continuous.tendsto _).comp lim).sub lim).norm
  exact Eventually.of_forall fun n => ((der n).displacement t).trans
    (mul_le_mul_of_nonneg_right (bd n) (norm_nonneg _))

variable [IsTopologicalGroup G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Dilations G} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    {x : V} {r : ℝ}

include H in
theorem OrbitDeriv.scale (hr : 0 < r) (h : ρ.OrbitDeriv e (i x) u w) :
    (ρ.scale D hr).OrbitDeriv e (i x) u (r • w) := by
  have eq (s : ℝ) : D.δ r (e.exp (s • i x)) = e.exp ((r*s) • i x) := by
    rw [← map_smul,H.scale hr,map_smul i,map_smul i,smul_smul]
  simp only [OrbitDeriv,scale_act,eq]
  exact h.change_time r

include H in
theorem OrbitDeriv.unscale (hr : 0 < r) (h : (ρ.scale D hr).OrbitDeriv e (i x) u w) :
    ρ.OrbitDeriv e (i x) u (r⁻¹ • w) := by
  have eq (s : ℝ) : D.δ r (e.exp ((r⁻¹*s) • i x)) = e.exp (s • i x) := by
    rw [← map_smul,H.scale hr,map_smul i,map_smul i,smul_smul,mul_inv_cancel_left₀ hr.ne']
  simpa only [OrbitDeriv,scale_act,eq] using h.change_time r⁻¹

end OrthogonalAction
end QINilpotent.PaperII
