module

public import QINilpotent.PaperI.ConeIncrements.Scaling

/-! Additivity on a homogeneous line forces the corresponding coordinate to vanish. The growth estimate identifies its degree and the normalisation kills its coefficient. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII Filter Topology NNReal Metric

variable {G W : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {D : Dilations G} {B : G → G}
    {p : G → W} {k : ℕ}
    [IsIsometricSMul G G] [LocallyCompactSpace G]

theorem line_zero (b : Centred D B) (c : Continuous p) (e : p 1 = 0)
    (scale : ∀ r : ℝ, 0 < r → ∀ y, p (D.δ r y) = (r^k) • p y)
    {j : ℕ} {a : ℝ → G} (h : Homogeneous D j a)
    (add : ∀ s t, relativeCoord B p (a (s+t)) =
      relativeCoord B p (a s) + relativeCoord B p (a t))
    (t : ℝ) : relativeCoord B p (a t) = 0 := by
  obtain ⟨_,m⟩ := b.lip
  have cf : Continuous (relativeCoord B p) := c.comp (continuous_id.inv.mul m.continuous)
  have f := real_parameter (cf.comp h.cont) add
  let v := relativeCoord B p (a 1)
  have law (r : ℝ) (hr : 0 < r) : (r^j) • v =
      (r^k) • p ((a 1)⁻¹ * rescale D B 1 r (a 1)) := by
    have q := scale_relativeCoord b scale (a 1) hr
    rw [h.scale r hr,mul_one] at q
    exact (f (r^j)).symm.trans q
  suffices v = 0 by
    change relativeCoord B p (a 1) = 0 at this
    exact (f t).trans (by rw [Function.comp_apply,this,smul_zero])
  by_contra n
  obtain ⟨C,u⟩ := bound_relativeCoord b c (a 1)
  have d : j = k := by
    apply weight_bound (C := C) (norm_pos_iff.mpr n)
    intro r hr
    have q := congrArg norm (law r hr)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at q
    exact q.le.trans (mul_le_mul_of_nonneg_left (u r hr) (by positivity))
  apply n
  apply tendsto_nhds_unique tendsto_const_nhds ((limit_relativeCoord b c e (a 1)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have pos : 0 < r := hr
  have q := law r pos
  rw [d] at q
  exact smul_right_injective W (pow_ne_zero _ pos.ne') q.symm

end QINilpotent.PaperI.Cones
