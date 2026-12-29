module

public import QINilpotent.PaperI.ScaleGraded.Homogeneous

/-! The symbol of the bracket of a first and a second lift already
detects the actual bracket if the target has class at most three and
the graded homomorphism is injective. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Kernels
open Scaling

variable {G L H M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {e : ExpChart G L}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {c m : ℕ} {C : CentralFiltration e c} {D : CentralFiltration d m}
    (P : Split C) (Q : Split D) (Φ : L →L[ℝ] M) (inj : Function.Injective Φ)
    (blocks : ∀ i x, Q.pr i (Φ x) = Φ (P.pr i x))
    (bracket : ∀ x y, Φ (P.br 0 x y) = Q.br 0 (Φ x) (Φ y))

include inj blocks bracket

theorem compare_bracket (stop : series D 3 ≤ ⊥)
    {x : L} {a : M} (first : Φ (P.pr 0 x) = Q.pr 0 a)
    (zero : ∀ z ∈ series D 1, d.ad a z = 0)
    {y : L} (hy : y ∈ series C 1) : e.ad x y = 0 := by
  have iy : Φ y ∈ series D 1 := by
    rw [Q.mem_iff]
    intro j hj
    rw [blocks,P.kill hj hy,map_zero]
  have z : Φ (P.pr 2 (e.ad x y)) = 0 := by
    rw [← P.ad_symbol (i := 0) Submodule.mem_top hy,P.chart_ad,bracket,first,
      ← blocks,← Q.chart_ad,Q.ad_symbol (i := 0) Submodule.mem_top iy,zero _ iy,map_zero]
  apply P.ext
  intro j _
  rw [map_zero]
  rcases lt_trichotomy j 2 with hj|rfl|hj
  · exact P.kill hj ((intrinsic C).lower x hy)
  · exact inj (z.trans (map_zero Φ).symm)
  apply inj
  rw [map_zero,← blocks]
  exact (Submodule.mem_bot ℝ).mp
    (stop ((intrinsic D).nested (by omega : 3 ≤ j) (Q.pr_mem j _)))

end Kernels

end QINilpotent.PaperI
