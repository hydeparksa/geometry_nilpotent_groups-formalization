module

public import QINilpotent.Common.LocalOneParameter.Uniqueness

/-! Integer powers follow from uniqueness under doubling and the addition rule for velocities at the identity. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Module Set Filter Topology Metric
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    {f : E → G}
    {o : Origin E G}
    (a : o.Based f 0 (ContinuousLinearMap.id ℝ E))
    (sq : ∀ z, f ((2:ℝ) • z) = f z * f z)

namespace Origin.Based

include a
theorem power (n : ℕ) :
    o.Based (fun z => f z ^ n) 0 ((n:ℝ) • ContinuousLinearMap.id ℝ E) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_smul]
    exact ⟨rfl,contMDiffAt_const,hasFDerivAt_const _ _⟩
  | succ n ih =>
    simp only [pow_succ,Nat.cast_succ,add_smul,one_smul]
    exact ih.mul a

variable [FiniteDimensional ℝ E]
include sq

theorem nat_smul (x : E) (n : ℕ) : f ((n:ℝ) • x) = f x ^ n := by
  apply a.compare (a.power n) sq _ x
  intro z
  rw [sq,← pow_two,pow_right_comm,pow_two]

theorem neg (x : E) : f (-x) = (f x)⁻¹ := by
  apply a.compare a.inv sq _ x
  intro z
  rw [sq,mul_inv_rev]

theorem int_smul (x : E) (n : ℤ) : f ((n:ℝ) • x) = f x ^ n := by
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast,Int.cast_natCast,zpow_natCast,a.nat_smul sq]
  | negSucc m => rw [Int.cast_negSucc,zpow_negSucc,neg_smul,a.neg sq,a.nat_smul sq]

end Origin.Based

end QINilpotent.SmoothExp
