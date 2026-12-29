module

public import QINilpotent.PaperI.EstimateDrift.Octave
public import QINilpotent.PaperI.PolynomialMoments.Coordinates

/-! The substituted fields have polynomial moments. Uniform bounds
on both linear substitutions control every Schwartz seminorm of the
conjugated time primitive. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Heat
open Operator Scaling Geometry.Free
namespace Drift
variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype κ] {c : ℕ} (R : Geometry.Free.Drift V ι κ)
    (F : Geometry.Free.Model V c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z : Ω → κ → ℝ}

theorem coefficients (hz : ∀ t, PolyMoments μ (fun ω => z ω t)) : PolyMoments μ z := by
  let b := Pi.basisFun ℝ κ
  let x (t : κ) (ω : Ω) := b.repr (z ω) t • b t
  have h (t) : PolyMoments μ (x t) := (hz t).smul (.const _)
  have he (ω : Ω) : ∑ t, x t ω = z ω := b.sum_repr _
  simpa only [he] using PolyMoments.sum Finset.univ (fun t _ => h t)

omit [IsProbabilityMeasure μ] in
theorem norm_moments (hz : PolyMoments μ z) : PolyMoments μ (fun ω => ‖z ω‖) :=
  ⟨fun p hp => (hz.all p hp).norm,hz.cost.mono fun p _ _ =>
    (lpNorm_norm hz.all.meas p).le⟩

theorem fields (hz : PolyMoments μ z) (j : ι) :
    PolyMoments μ (fun ω => twisted R F (z ω) j) :=
  (hz.neg.poly (R.polynomial F)).clm (ContinuousLinearMap.apply ℝ F.L (F.i (R.b j)))

omit [MeasurableSpace Ω] in
theorem rapid_pull (z : Ω → κ → ℝ) (g : 𝓢(F.L, ℝ)) :
    Rapid (fun ω => ‖z ω‖) (fun ω => (pull R F (z ω) g : F.L → ℝ)) := by
  obtain ⟨C,d,_,b⟩ := R.bound_both F
  obtain ⟨m,hm⟩ := absorb_power C
  apply (Rapid.constant (fun ω => ‖z ω‖) g).linear (g := fun ω => R.equiv F (z ω))
  refine ⟨m+d,fun ω => ?_⟩
  have h : C * (1+‖z ω‖)^d ≤ (2+|‖z ω‖|)^(m+d) := by
    rw [pow_add]
    apply mul_le_mul (hm _) _ (by positivity) (by positivity)
    rw [abs_of_nonneg (norm_nonneg _)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  exact ⟨(b (z ω)).1.trans h,(b (z ω)).2.trans h⟩

end Drift
end Heat

end QINilpotent.PaperI.Estimates
