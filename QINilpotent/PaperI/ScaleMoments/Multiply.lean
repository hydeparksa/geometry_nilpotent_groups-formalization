module

public import QINilpotent.PaperI.ScaleMoments.Linear

/-! Hölder controls products of convergent fields, including unbounded factors. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω E F I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : I → Ω → E} {h : I → Ω → F}
    {l : Filter I} {m : Filter J} {a b : E} {d : F} {p : ℝ≥0∞}
variable [IsProbabilityMeasure μ]

namespace MomentLimit
variable [NormedSpace ℝ E] {r : I → Ω → ℝ} {c : ℝ}

theorem small_smul (t : MomentLimit μ l r 0) (s : MomentLimit μ l f a) :
    MomentLimit μ l (fun i ω => r i ω • f i ω) 0 := by
  refine zero_iff.mpr ⟨(t.mem.and s.mem).mono (fun _ h => h.1.smul h.2),fun p hp ht => ?_⟩
  have hh : 1 ≤ 2*p := hp.trans (le_mul_of_one_le_left' (by norm_num))
  have h := ((zero_iff.mp t).2 _ hh (finite_twice ht)).mul (s.norm hh (finite_twice ht))
  rw [zero_mul] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) _ h
  filter_upwards [t.mem,s.mem] with i ti si
  exact lp_smul ti si ht

theorem smul (t : MomentLimit μ l r c) (s : MomentLimit μ l f a) :
    MomentLimit μ l (fun i ω => r i ω • f i ω) (c • a) := by
  have h := t.sub (.const c)
  rw [sub_self] at h
  have k := (h.small_smul s).add (s.clm (c • ContinuousLinearMap.id ℝ E))
  simpa only [smul_apply,ContinuousLinearMap.id_apply,sub_smul,sub_add_cancel,zero_add] using k

theorem scalar (s : MomentLimit μ l f a) (c : ℝ) :
    MomentLimit μ l (fun i ω => c • f i ω) (c • a) := (.const c : MomentLimit μ l _ _).smul s

theorem neg (s : MomentLimit μ l f a) : MomentLimit μ l (fun i ω => -f i ω) (-a) := by
  simpa only [neg_one_smul] using s.scalar (-1)

end MomentLimit

end QINilpotent.PaperI.Scaling
