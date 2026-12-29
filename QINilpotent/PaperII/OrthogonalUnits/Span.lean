module

public import QINilpotent.PaperII.OrthogonalUnits.Units

/-! Spanning by rotations, and by off-diagonal symmetric units and diagonal differences, via the two projections associated to reflection. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K] [DecidableEq I]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
variable [Fintype I]

theorem by_units {p : Matrix I I K → Prop}
    (unit : ∀ i j, p (E K i j)) (zero : p 0) (add : ∀ X Y, p X → p Y → p (X+Y))
    (scalar : ∀ c : K, ∀ X, p X → p (c • X)) (X) : p X := by
  refine Matrix.induction_on' X zero add ?_
  intro i j c
  simpa only [E,Matrix.smul_single,smul_eq_mul,mul_one] using scalar c _ (unit i j)

namespace Signs
variable (s : Signs K I) [CharZero K] (N : Submodule K (Matrix I I K))

theorem rot_span (h : ∀ i j, s.rot i j ∈ N) : s.skews ≤ N := by
  have t (X : Matrix I I K) : X - s.reflect X ∈ N := by
    refine by_units (p := fun Y => Y - s.reflect Y ∈ N) ?_ ?_ ?_ ?_ X
    · intro i j
      rw [s.reflect_E]
      exact h i j
    · simp
    · intro Y Z a b
      rw [map_add,add_sub_add_comm]
      exact N.add_mem a b
    intro c Y m
    rw [map_smul,← smul_sub]
    exact N.smul_mem c m
  intro X m
  apply (N.smul_mem_iff (two_ne_zero (α := K))).mp
  have u := t X
  rwa [s.mem_skews.mp m,sub_neg_eq_add,← two_smul K] at u

theorem sym_span (r : I) (h : ∀ i j, i ≠ j → s.sym i j ∈ N)
    (g : ∀ i j, diagDiff K i j ∈ N) : s.traceless ≤ N := by
  have t (X : Matrix I I K) : X + s.reflect X - X.trace • ((2:K) • E K r r) ∈ N := by
    refine by_units (p := fun Y => Y + s.reflect Y - Y.trace • ((2:K) • E K r r) ∈ N)
      ?_ ?_ ?_ ?_ X
    · intro i j
      rw [s.reflect_E]
      change s.sym i j - _ ∈ N
      by_cases a : i = j
      · subst j
        rw [s.sym_self,E,E,Matrix.trace_single_eq_same,one_smul,← smul_sub]
        exact N.smul_mem _ (g i r)
      rw [E,Matrix.trace_single_eq_of_ne _ _ _ a,zero_smul,sub_zero]
      exact h i j a
    · simp
    · intro Y Z a b
      rw [map_add,Matrix.trace_add,add_smul,add_add_add_comm,add_sub_add_comm]
      exact N.add_mem a b
    intro c Y m
    rw [map_smul,Matrix.trace_smul,smul_assoc,← smul_add,← smul_sub]
    exact N.smul_mem c m
  intro X m
  apply (N.smul_mem_iff (two_ne_zero (α := K))).mp
  obtain ⟨q,f⟩ := s.mem_traceless.mp m
  have u := t X
  rwa [q,f,zero_smul,sub_zero,← two_smul K] at u

end Signs

end QINilpotent.PaperII.OrthogonalModel
