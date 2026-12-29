module

public import QINilpotent.PaperI.HeatHaar.Scale

/-! In dimension zero every operator homogeneous of strictly positive degree vanishes. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology
open scoped NNReal ContDiff SchwartzMap
open Operator

namespace Heat
universe w

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {d : ℕ}
    {A : GradedScale e}

variable [Subsingleton L]

theorem trivial_dim (A : GradedScale e) : A.dim = 0 := by
  have : IsEmpty (Fin (finrank ℝ L)) := by rw [finrank_zero_of_subsingleton]; infer_instance
  exact Finset.sum_of_isEmpty _

theorem trivial_push (A : GradedScale e) {r : ℝ} (p : 0 < r) (f : 𝓢(L,ℝ)) :
    A.push p f = f := by
  ext x
  rw [A.push_apply,trivial_dim,pow_zero,inv_one,one_mul,Subsingleton.elim (A.act r⁻¹ x) x]

theorem homogeneous_zero {T : 𝓢(L,ℝ) →L[ℝ] 𝓢(L,ℝ)} (k : HomogeneousS A d T)
    (p : 0 < d) (f : 𝓢(L,ℝ)) : T f = 0 := by
  have h := k (show (0:ℝ) < 2 by norm_num) f
  rw [trivial_push,trivial_push] at h
  have m : (2:ℝ)^d ≠ 0 := by positivity
  have e : ((2:ℝ)^d-1) • T f = 0 := by
    rw [sub_smul,one_smul,sub_eq_zero]
    conv_lhs => rhs; rw [h]
    rw [smul_inv_smul₀ m]
  exact (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (one_lt_pow₀ one_lt_two p.ne').ne')

end Heat

end QINilpotent.PaperI.Estimates
