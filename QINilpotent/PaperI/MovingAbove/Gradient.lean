module

public import QINilpotent.PaperI.MovingAbove.Test
public import QINilpotent.PaperI.MovingSmooth.Character

/-! At a fixed fraction of the outer scale, the smoothed derivative reads the limiting character. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n)
    [MeasurableSpace W.G] [BorelSpace W.G] (μ : Measure W.G)
    [IsHaarMeasure μ] [IsInvInvariant μ] [IsMulRightInvariant μ]

variable [FiniteDimensional ℝ V]
    {R : ℕ → ℝ} (pos : ∀ i, 0 < R i)

variable {f : ℕ → W.G → ℝ} {K : ℝ≥0}
    {p : Dual ℝ V} (lip : ∀ i, LipschitzWith K (f i))
    (lim : ∀ x, Tendsto (fun i => (R i)⁻¹ * f i (W.D.δ (R i) x)) atTop (𝓝 (character W p x)))

include pos lim

omit [MeasurableSpace W.G] [BorelSpace W.G] [FiniteDimensional ℝ V] in
theorem increment_limit {r : ℝ} (hr : 0 < r) (z y : W.G) :
    Tendsto (fun i => (R i * r)⁻¹ *
      (f i (W.D.δ (R i) z * W.D.δ (R i * r) y) - f i (W.D.δ (R i) z)))
      atTop (𝓝 (character W p y)) := by
  have t := ((lim (z * W.D.δ r y)).sub (lim z)).const_mul r⁻¹
  have he : r⁻¹ * (character W p (z * W.D.δ r y) - character W p z) = character W p y := by
    rw [character,character,character,W.H.horizontal.add,W.H.horizontal.scale hr,
      map_add,map_smul,smul_eq_mul,add_sub_cancel_left,inv_mul_cancel_left₀ hr.ne']
  rw [he] at t
  refine t.congr' (.of_forall fun i => ?_)
  simp only [map_mul,W.H.generates.multiply (pos i) hr,mul_inv_rev]
  ring

include lip in
theorem grad_limit (φ : Mollifier W.e μ) {r : ℝ} (hr : 0 < r) (u : V) (z : W.G) :
    Tendsto (fun i => grad W μ φ.test (R i * r) u (f i) (W.D.δ (R i) z)) atTop (𝓝 (p u)) := by
  have hp (i : ℕ) := mul_pos (pos i) hr
  have he := cut_character W μ φ.test u p
  rw [φ.mass,one_mul] at he
  rw [← he]
  simp_rw [grad_increment W μ φ.test u (hp _) (lip _).continuous]
  apply test_tendsto μ _ (b := fun y => K * dist 1 y) _
    (continuous_const.mul (continuous_const.dist continuous_id'))
    (fun i => normal_increment W (lip i) (hp i) _) (increment_limit W pos lim hr z)
  intro i
  exact continuous_const.mul
    (((lip i).continuous.comp (continuous_const.mul (W.D.continuous (hp i)))).sub continuous_const)

end QINilpotent.PaperI.Moving
