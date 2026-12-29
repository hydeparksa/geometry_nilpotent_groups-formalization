module

public import QINilpotent.PaperI.CutIntegral.Weak

/-! Integration along an exponential line, with arbitrary positive or negative endpoint. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E}
namespace Scalar
variable {α : L →ₗ[ℝ] E}

noncomputable def segment (e : ExpChart G L) (S : Action G E) (α : L →ₗ[ℝ] E) (a : L) (t : ℝ) :=
  S.T (e.exp (t • a)) (α a)

noncomputable def integral (e : ExpChart G L) (S : Action G E) (α : L →ₗ[ℝ] E) (g : G) :=
  ∫ t : ℝ in 0..1, segment e S α (e.exp.symm g) t

theorem segment_cont (hS : S.Strong) (a : L) : Continuous (segment e S α a) :=
  (hS _).comp (e.exp.continuous.comp (continuous_id.smul continuous_const))

theorem line (a : L) (t : ℝ) :
    integral e S α (e.exp (t • a)) = ∫ s : ℝ in 0..t, segment e S α a s := by
  rw [integral,e.exp.symm_apply_apply]
  have he (s : ℝ) : segment e S α (t • a) s = t • segment e S α a (s*t) := by
    rw [segment,segment,smul_smul,map_smul α,map_smul (S.T _)]
  simp only [he]
  rw [intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_right (segment e S α a),zero_mul,one_mul]

theorem derivative [CompleteSpace E] (hS : S.Strong) (a : L) :
    HasDerivAt (fun t : ℝ => integral e S α (e.exp (t • a))) (α a) 0 := by
  have hc : Continuous (segment e S α a) := segment_cont hS a
  simpa only [line,show segment e S α a 0 = α a by rw [segment,zero_smul,e.zero,S.one]]
    using intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable (0:ℝ) 0) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

end Scalar

end QINilpotent.PaperI.Cuts
