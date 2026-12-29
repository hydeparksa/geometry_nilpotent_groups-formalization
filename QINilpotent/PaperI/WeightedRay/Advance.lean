module

public import QINilpotent.PaperI.WeightedRay.Compare

/-! Vanishing at the outer scale forces membership in the next intrinsic term. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

universe u
variable {G : Type*} {L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) {j : ℕ} {x : L}
variable {Ω : Type u} {R M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart R M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    [FiniteDimensional ℝ L] {F : Cocycle μ G d} {Φ : L → M}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {P Q} {φ : L →L[ℝ] M} {A : L →ₗ[ℝ] M} {q : M →ₗ[ℝ] Z}

structure Detects (C : CentralFiltration e c) (j : ℕ) {Z : Type*}
    [AddCommGroup Z] [Module ℝ Z] (q : L →ₗ[ℝ] Z) : Prop where
  kill : ∀ x ∈ series C (j+1), q x = 0
  faithful : ∀ x ∈ series C j, q x = 0 → x ∈ series C (j+1)

theorem advance (s : F.GradedLimit P Q A φ) (inj : Function.Injective φ)
    (test : Detects D j q) (h : x ∈ series C j)
    (van : RayReading μ 3 (fun t ω => q (F.b (e.exp (t • x)) ω)) 0) :
    x ∈ series C (j+1) := by
  have t : RayReading μ (j+1) (fun u ω => q (F.b (e.exp (u • x)) ω))
      (q (Q.pr j (φ (P.pr j x)))) := projected_ray s.limit h q test.kill
  have hz := t.unique van (by omega) (by decide)
  have he := Q.kill (Nat.lt_succ_self j) (test.faithful _ (Q.pr_mem j _) hz)
  rw [Q.pr_pr,s.blocks,P.pr_pr] at he
  rw [P.mem_iff]
  intro k hk
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hl
  · exact inj (he.trans (map_zero φ).symm)
  exact P.kill hl h

end QINilpotent.PaperI.Geometry
