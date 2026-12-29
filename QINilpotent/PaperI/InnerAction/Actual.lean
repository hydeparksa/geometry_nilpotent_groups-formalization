module

public import QINilpotent.PaperI.InnerAction.Parallel

/-! Existence of transport for the actual first fluctuation of an attained ideal. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

variable {G L K H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {l : ExpChart K H}
    {N : Submodule ℝ H}
    {A : L →ₗ[ℝ] H} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {c d : ℕ} (C : CentralFiltration e c) (D : CentralFiltration l d)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ H] in
theorem exists_outer (A : L →ₗ[ℝ] H) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ H) (V : Piece I (second I) U),
      (∀ a b, A (e.ad a b) - ⁅A a,A b⁆ ∈ second I) →
      ∃ P : Outer e l A I.toSubmodule U, P.p = V.p ∧ P.s = V.s := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hc
  refine ⟨{
    ideal := fun _ _ hy => I.lie_mem hy
    curv := fun a b => second_le I (hc a b)
    p := V.p
    s := V.s
    mem := V.mem
    inv := V.inv
    kill := fun _ hx _ hy => V.kill _ (LieSubmodule.lie_mem_lie hx hy)
    stable := fun _ y hy he => V.kill _ ((second I).lie_mem ((V.zero y hy).mp he))
  },rfl,rfl⟩

include C in
theorem parallel_exists [FiniteDimensional ℝ U] (A : L →ₗ[ℝ] H) (R : Coeff e U) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ H) (V : Piece I (second I) U),
      (∀ a b, A (e.ad a b) - ⁅A a,A b⁆ ∈ second I) →
      R.r = V.act A → Nonempty (Parallel e R.rows) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hc he
  obtain ⟨P,hp,hs⟩ := exists_outer (e := e) D A I V hc
  refine ⟨P.parallel C D R (fun a v => ?_)⟩
  rw [hp,hs,he]
  rfl

end QINilpotent.PaperI.Mark
