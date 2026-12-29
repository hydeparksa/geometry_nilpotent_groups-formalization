module

public import QINilpotent.PaperI.VelocityLimits.Linear

/-! Hölder's inequality and polynomial substitution at random points. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω E F I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : I → Ω → E} {h : I → Ω → F}
    {l : Filter I} {m : Filter J} {a b : Ω → E} {d : Ω → F} {p : ℝ≥0∞}
variable [IsProbabilityMeasure μ]
namespace Approaches
variable [NormedSpace ℝ E] [NormedSpace ℝ F]

variable {r : I → Ω → ℝ} {c : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem left_small (t : MomentLimit μ l r 0) (s : Approaches μ l f a) :
    MomentLimit μ l (fun i ω => r i ω • f i ω) 0 := by
  refine MomentLimit.zero_iff.mpr ⟨(t.mem.and s.mem).mono (fun _ h => h.1.smul h.2),
    fun p hp ht => ?_⟩
  have hh : 1 ≤ 2*p := hp.trans (le_mul_of_one_le_left' (by norm_num))
  have h := ((MomentLimit.zero_iff.mp t).2 _ hh (finite_twice ht)).mul (s.norm hh (finite_twice ht))
  rw [zero_mul] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) _ h
  filter_upwards [t.mem,s.mem] with i ti si
  exact lp_smul ti si ht

omit [IsProbabilityMeasure μ] in
theorem right_small (t : HasMoments μ c) (s : MomentLimit μ l f 0) :
    MomentLimit μ l (fun i ω => c ω • f i ω) 0 := by
  refine MomentLimit.zero_iff.mpr ⟨s.mem.mono (fun _ h => t.smul h),fun p hp ht => ?_⟩
  have hh : 1 ≤ 2*p := hp.trans (le_mul_of_one_le_left' (by norm_num))
  have h := ((MomentLimit.zero_iff.mp s).2 _ hh (finite_twice ht)).const_mul (lpNorm c (2*p) μ)
  rw [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) _ h
  filter_upwards [s.mem] with i si
  exact lp_smul t si ht

theorem smul (t : Approaches μ l r c) (s : Approaches μ l f a) :
    Approaches μ l (fun i ω => r i ω • f i ω) (fun ω => c ω • a ω) := by
  refine ⟨t.target.smul s.target,?_⟩
  have h := (left_small t.error s).add (right_small t.target s.error)
  rw [add_zero] at h
  apply h.congr
  exact Eventually.of_forall fun i => Eventually.of_forall fun ω => by
    simp only [sub_smul,smul_sub]
    abel

theorem poly [FiniteDimensional ℝ E] (s : Approaches μ l f a)
    {A : E → F} (hA : PolynomialMap A) :
    Approaches μ l (fun i ω => A (f i ω)) (fun ω => A (a ω)) := by
  induction hA with
  | const v => exact fixed (.const _)
  | add _ _ h k => exact h.add k
  | factor v _ h => exact (s.linear v).smul h

end Approaches

end QINilpotent.PaperI.Scaling
