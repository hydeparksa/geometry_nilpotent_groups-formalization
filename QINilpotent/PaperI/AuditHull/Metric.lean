module

public import QINilpotent.PaperI.HullEndpoint.Metric

/-! Uniform quasi-isometry constants for a family controlled on powers of the closed unit balls. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric Geometry
open scoped ContDiff
universe u
variable {G H : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G] [Group H] [MetricSpace H] [IsIsometricSMul H H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}


theorem unit_steps (u : Subdivision G) (x y : G) :
    ∃ n : ℕ, x⁻¹*y ∈ (unitBall G)^n ∧ (n : ℝ) ≤ dist x y + 1 := by
  refine ⟨⌊dist x y⌋₊+1,u.unit ?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (Nat.floor_le dist_nonneg) _

theorem metric_of_word {K : ℕ} {f : G → H} (u : Subdivision G) (v : Subdivision H)
    (q : WordQI (unitBall G) (unitBall H) K f) :
    QuasiIsometry (K+1) (2*(K+1)) f := by
  have p : 0 < (K:ℝ) + 1 := by positivity
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) K],by positivity,?_,?_,?_⟩
  · intro x y
    obtain ⟨n,m,k⟩ := unit_steps u x y
    have a := unit_dist (q.upper x y n m)
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at a
    nlinarith [dist_nonneg (x := x) (y := y),Nat.cast_nonneg (α := ℝ) K]
  · intro x y
    obtain ⟨n,m,k⟩ := unit_steps v (f x) (f y)
    have a := unit_dist (q.lower x y n m)
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at a
    rw [sub_le_iff_le_add,inv_mul_le_iff₀ p]
    nlinarith [dist_nonneg (x := f x) (y := f y),Nat.cast_nonneg (α := ℝ) K]
  intro y
  obtain ⟨x,h⟩ := q.onto y
  exact ⟨x,(unit_dist h).trans (by linarith [Nat.cast_nonneg (α := ℝ) K])⟩

end QINilpotent.PaperI.Hull
