module

public import QINilpotent.PaperII.Crossing.Speed

/-! The inverse-line estimate gives an ordinary derivative on
each injective piece, and the same orientation for all nearby
preimages on either side of a transverse crossing. -/
@[expose] public section
namespace QINilpotent.PaperII.Crossing
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Swept

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {P : Horizontal e D V} {F : G → G} {f : G → ℝ} {S U W : Set G}
    {v : V} {x y : G} {r s t d ε : ℝ} {k l C : ℝ≥0}
    {T : Set ℝ} {a : ℝ → G}

def Trace (P : Horizontal e D V) (v : V) (F : G → G) (f : G → ℝ) (U : Set G)
    (x : G) (d : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ r in 𝓝[≠] (0:ℝ), ∀ z ∈ U, F z = path P (F x) v r →
    dist (r⁻¹ * (f z - f x)) d < ε

omit [IsTopologicalGroup G] in
theorem Trace.deriv (h : Trace P v F f U (a t) d) (m : MapsTo a T U)
    (p : ∀ s ∈ T, F (a s) = path P x v s) (ht : t ∈ T) :
    HasDerivWithinAt (f ∘ a) d T t := by
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have q : Tendsto (fun s => s-t) (𝓝[T \ {t}] t) (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_sub_nhds_zero_iff.mpr
      (tendsto_id.mono_left nhdsWithin_le_nhds),?_⟩
    filter_upwards [self_mem_nhdsWithin] with s h using sub_ne_zero.mpr h.2
  filter_upwards [q.eventually (h ε he),self_mem_nhdsWithin] with s u k
  rw [slope_def_field,div_eq_inv_mul]
  exact u _ (m k.1) (by rw [p s k.1,p t ht,line_add,add_sub_cancel])

def Turn (P : Horizontal e D V) (v : V) (F : G → G) (f : G → ℝ) (U : Set G)
    (x : G) (d : ℝ) (δ : ℝ) : Prop :=
  ∀ r : ℝ, r ≠ 0 → |r| < δ → ∀ z ∈ U, F z = path P (F x) v r →
    0 < (f z - f x) * (d*r)

omit [IsTopologicalGroup G] in
theorem Trace.turn (h : Trace P v F f U x d) (n : d ≠ 0) : ∃ δ > 0, Turn P v F f U x d δ := by
  obtain ⟨δ,p,b⟩ := Metric.mem_nhdsWithin_iff.mp (h |d| (abs_pos.mpr n))
  refine ⟨δ,p,fun r hr s z m w => ?_⟩
  have t := b (show r ∈ ball (0:ℝ) δ ∩ {0}ᶜ from
    ⟨by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using s,hr⟩) z m w
  rw [Real.dist_eq,abs_lt] at t
  have q : 0 < r⁻¹ * (f z - f x) * d := by
    rcases lt_or_gt_of_ne n with u|u
    · rw [abs_of_neg u] at t
      exact mul_pos_of_neg_of_neg (by linarith) u
    rw [abs_of_pos u] at t
    exact mul_pos (by linarith) u
  convert mul_pos q (sq_pos_of_ne_zero hr) using 1
  field_simp

end QINilpotent.PaperII.Crossing
