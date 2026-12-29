module

public import QINilpotent.Common.ManifoldVelocity.Product
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Extension of a germ satisfying the squaring identity. Once a scaled point is inside the local ball, all subsequent powers give exactly the same value. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Module Set Filter Topology Metric
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] {f : E → G}

namespace Dyadic

noncomputable def shrink (n : ℕ) (x : E) := ((1/2:ℝ)^n) • x

theorem shrink_zero (x : E) : shrink 0 x = x := by rw [shrink,pow_zero,one_smul]

theorem twice (n : ℕ) (x : E) : (2:ℝ) • shrink (n+1) x = shrink n x := by
  rw [shrink,shrink,pow_succ',smul_smul,← mul_assoc]
  norm_num

theorem shrink_twice (n : ℕ) (x : E) : shrink (n+1) ((2:ℝ) • x) = shrink n x := by
  rw [shrink,shrink,pow_succ,smul_smul,mul_assoc]
  norm_num

theorem tends (x : E) : Tendsto (fun n => shrink n x) atTop (𝓝 0) := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simpa only [zero_smul,shrink] using t.smul_const x

theorem stays {n m : ℕ} {x : E} {r : ℝ} (h : shrink n x ∈ ball 0 r) (le : n ≤ m) :
    shrink m x ∈ ball 0 r := by
  rw [mem_ball_zero_iff,shrink,norm_smul,Real.norm_of_nonneg (by positivity)] at h ⊢
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) le) (norm_nonneg _)) h

noncomputable def stage (f : E → G) (n : ℕ) (x : E) := f (shrink n x) ^ (2^n : ℕ)

variable {r : ℝ} (sq : ∀ z ∈ ball (0:E) r, f ((2:ℝ) • z) = f z * f z)
include sq

theorem stable {n m : ℕ} {x : E} (h : shrink n x ∈ ball 0 r) (le : n ≤ m) :
    stage f m x = stage f n x := by
  induction m,le using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have e := sq _ (stays h (hm.trans (Nat.le_succ m)))
    rw [twice] at e
    rw [← ih,stage,stage,e,pow_succ',pow_mul,pow_two]

theorem continuation (pos : 0 < r) :
    ∃ F : E → G, ∀ n x, shrink n x ∈ ball 0 r → F x = stage f n x := by
  have hx (x : E) : ∃ n, shrink n x ∈ ball 0 r :=
    ((tends x).eventually (ball_mem_nhds _ pos)).exists
  choose k hk using hx
  refine ⟨fun x => stage f (k x) x, fun n x h => ?_⟩
  rcases le_total n (k x) with t|t
  · exact stable sq h t
  exact (stable sq (hk x) t).symm

end Dyadic

end QINilpotent.SmoothExp
