module

public import QINilpotent.PaperI.InnerFixed.Outer

/-! The descended adjoint map and its restriction to the fixed space. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} (D : CentralFiltration d m)
namespace Cocycle
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} (A : L →ₗ[ℝ] M)
    {U : Type*} [AddCommGroup U] [Module ℝ U]

theorem induced (g : H) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U),
      FirstMap e A I → ∃ R : U →ₗ[ℝ] U,
        (∀ x ∈ I, R (V.p x) = V.p (d.Ad g x)) ∧ ∀ u ∈ fixedLayer A V, R u = u := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V b
  let p := V.p.comp (d.Ad g).toLinearMap
  have hh (x : M) (hx : x ∈ second I) : p x = 0 :=
    V.kill _ (Ad_ideal D (N := (second I).toSubmodule) (fun _ _ hz => (second I).lie_mem hz) g hx)
  exact ⟨p.comp V.s,V.descend p hh,fixes_layer D A I V b g⟩

end Cocycle

end QINilpotent.PaperI.Scaling
