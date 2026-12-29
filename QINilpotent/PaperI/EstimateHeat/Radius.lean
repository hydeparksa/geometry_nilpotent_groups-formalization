module

public import QINilpotent.PaperI.EstimateOperator.Marginal

/-! A smooth time parametrisation with globally smooth inverse dilations.
On the interval [0,√(q−1)] the radius 1+t² runs from 1 to q. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

theorem temperate_pair {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : E → F} {g : E → W}
    (h : Function.HasTemperateGrowth f) (k : Function.HasTemperateGrowth g) :
    Function.HasTemperateGrowth (fun x => (f x,g x)) := by
  have a := (ContinuousLinearMap.inl ℝ F W).hasTemperateGrowth.comp h
  have b := (ContinuousLinearMap.inr ℝ F W).hasTemperateGrowth.comp k
  convert a.add b using 1
  funext x
  simp

namespace Heat

noncomputable def radius (t : ℝ) : ℝ := 1+t^2

theorem radius_pos (t : ℝ) : 0 < radius t := by unfold radius; positivity

theorem radius_end {q : ℝ} (h : 1 < q) : radius (Real.sqrt (q-1)) = q := by
  rw [radius, Real.sq_sqrt (sub_nonneg.mpr h.le)]
  ring

theorem radius_growth : Function.HasTemperateGrowth radius :=
  (Function.HasTemperateGrowth.const 1).add (Function.HasTemperateGrowth.id.pow 2)

theorem inv_growth : Function.HasTemperateGrowth (fun t => (radius t)⁻¹) := by
  simpa only [Real.norm_eq_abs,sq_abs,Real.rpow_neg_one,radius] using
    Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-1)

noncomputable def speed (d : ℕ) (t : ℝ) := d * radius t ^ (d-1) * (2*t)

theorem time_change (d : ℕ) (t : ℝ) :
    HasDerivAt (fun u => radius u ^ d) (speed d t) t := by
  have s : HasDerivAt radius (2*t) t := by
    unfold radius
    simpa using ((hasDerivAt_id' t).pow 2).const_add (1:ℝ)
  exact s.pow d

theorem speed_growth (d : ℕ) : Function.HasTemperateGrowth (speed d) :=
  ((Function.HasTemperateGrowth.const (d:ℝ)).mul
    (radius_growth.pow (d-1))).mul
    ((Function.HasTemperateGrowth.const 2).mul Function.HasTemperateGrowth.id)

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L]
    (A : GradedScale e)

theorem stretch (s : ℝ → ℝ) (hs : Function.HasTemperateGrowth s) :
    Function.HasTemperateGrowth (fun p : L × ℝ => (A.act (s p.2) p.1,p.2)) := by
  have t := (ContinuousLinearMap.snd ℝ L ℝ).hasTemperateGrowth
  exact temperate_pair ((polynomial_temperate A.polynomial).comp
    (temperate_pair (hs.comp t) (ContinuousLinearMap.fst ℝ L ℝ).hasTemperateGrowth)) t

theorem joint_density {b : ℝ → ℝ} (hb : HasCompactSupport b) (hs : ContDiff ℝ ∞ b)
    (f : 𝓢(L, ℝ)) :
    ∃ G : 𝓢(L × ℝ, ℝ), ∀ t x, G (x,t) = b t * A.push (radius_pos t) f x := by
  let c (t : ℝ) := b t * ((radius t)⁻¹)^A.dim
  have hc : HasCompactSupport c := hb.mul_right
  have sc : ContDiff ℝ ∞ c := hs.mul (inv_growth.1.pow _)
  have g := ((Rapid.unit f).tensor (Rapid.compact _ hc sc)).change
    (stretch A _ inv_growth) (stretch A _ radius_growth)
    (fun p => Prod.ext (A.inverse (radius_pos p.2).ne' p.1) rfl)
  refine ⟨g.schwartz (), fun t x => ?_⟩
  rw [A.push_apply]
  change f _ * (b t * ((radius t)⁻¹)^A.dim) = _
  rw [inv_pow]
  ring

end Heat

end QINilpotent.PaperI.Estimates
