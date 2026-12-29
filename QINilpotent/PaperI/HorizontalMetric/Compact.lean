module

public import QINilpotent.PaperI.HorizontalMetric.Length
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-! The powers of a compact set of short horizontal segments cover the group. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L}
    {x y : G} {r s : ℝ}
variable {c : ℕ} [FiniteDimensional ℝ L] [IsTopologicalGroup G]
namespace Presentation
variable (P : Presentation e i c)
variable [FiniteDimensional ℝ V]
open Metric

def segments (_P : Presentation e i c) : Set G := (fun v => e.exp (i v)) '' closedBall (0 : V) 1

omit [FiniteDimensional ℝ L] in
theorem compact (n : ℕ) : IsCompact (P.segments ^ n : Set G) := by
  have hh : IsCompact P.segments := (isCompact_closedBall _ _).image
    (e.exp.continuous.comp i.continuous_of_finiteDimensional)
  induction n with
  | zero => rw [pow_zero]; exact isCompact_singleton
  | succ n ih => rw [pow_succ]; exact ih.mul hh

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem many (v : V) : ∃ n : ℕ, e.exp (i v) ∈ (P.segments ^ n : Set G) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ‖v‖
  have hp := (norm_nonneg v).trans_lt hn
  have hh : e.exp (i ((n : ℝ)⁻¹ • v)) ∈ P.segments := by
    refine ⟨_,mem_closedBall_zero_iff.mpr ?_,rfl⟩
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp,mul_one]
    exact hn.le
  have he := Set.pow_mem_pow (n := n) hh
  rw [e.nat_pow,map_smul i,smul_inv_smul₀ hp.ne'] at he
  exact ⟨n,he⟩

omit [FiniteDimensional ℝ V] in
theorem cover : ⋃ n : ℕ, (P.segments ^ n : Set G) = univ := by
  apply eq_univ_of_forall
  intro x
  rw [mem_iUnion]
  obtain ⟨r,w⟩ := P.reach x
  induction w with
  | start => exact ⟨0,by simp⟩
  | step _ v ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := P.many v
    exact ⟨n+m,by rw [pow_add]; exact Set.mul_mem_mul hn hm⟩

omit [FiniteDimensional ℝ V] in
theorem bound (n : ℕ) (hx : x ∈ (P.segments ^ n : Set G)) : P.length x ≤ n := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    rw [show x = 1 from hx,P.length_one,Nat.cast_zero]
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨y,hy,_,⟨v,hv,rfl⟩,rfl⟩ := hx
    rw [Nat.cast_succ]
    exact (P.length_mul _ _).trans (add_le_add (ih hy)
      ((P.length_le (.single _ _ v)).trans (mem_closedBall_zero_iff.mp hv)))

end Presentation

end QINilpotent.PaperI.Geometry
