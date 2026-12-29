module

public import QINilpotent.PaperI.InnerIdeal.Mean

/-! The inner ideal is the kernel on the outer quotient. Its dimension equals that of the attained ideal. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {A : L →ₗ[ℝ] H} {U : Type*} [AddCommGroup U] [Module ℝ U]

namespace FirstMap
variable (h : FirstMap e A N) (V : Piece N (second N) U)

def inner (A : L →ₗ[ℝ] H) (N : LieIdeal ℝ H) := N.toSubmodule.comap A

theorem mem_inner (a : L) : a ∈ inner A N ↔ A a ∈ N := Iff.rfl

theorem ker_inner : LinearMap.ker (N.toSubmodule.mkQ.comp A) = inner A N := by
  ext a
  exact Submodule.Quotient.mk_eq_zero _

include h

theorem ideal : e.ideal (inner A N) := by
  intro x y hy
  have hh := N.add_mem (second_le N (h.curv x y)) (N.lie_mem (x := A x) (show A y ∈ N from hy))
  rw [sub_add_cancel] at hh
  exact hh

variable [LieModule.IsNilpotent H H]

theorem quotient_onto {I : LieIdeal ℝ H} (hi : second N ≤ I) :
    Function.Surjective (I.toSubmodule.mkQ.comp A) := by
  intro u
  obtain ⟨y,rfl⟩ := I.toSubmodule.mkQ_surjective u
  obtain ⟨x,hx⟩ := h.onto y
  exact ⟨x,((Submodule.Quotient.eq _).mpr (hi hx)).symm⟩

theorem dimensions [FiniteDimensional ℝ L] [FiniteDimensional ℝ H]
    (hd : finrank ℝ L = finrank ℝ H) : finrank ℝ (inner A N) = finrank ℝ N := by
  have he := (N.toSubmodule.mkQ.comp A).finrank_range_add_finrank_ker
  rw [ker_inner,LinearMap.range_eq_top.mpr (h.quotient_onto (second_le N)),
    finrank_top,hd] at he
  exact Nat.add_left_cancel (he.trans N.toSubmodule.finrank_quotient_add_finrank.symm)

theorem second_map (law : smoothLaw e) :
    let _ := ExpChart.lieRing law
    let _ := ExpChart.lieAlgebra law
    ∃ B : L →ₗ⁅ℝ⁆ H ⧸ second N, Function.Surjective B ∧
      ∀ a, B a = (second N).mkQ (A a) := by
  let _ := ExpChart.lieRing law
  let _ := ExpChart.lieAlgebra law
  refine ⟨⟨(second N).mkQ.toLinearMap.comp A,?_⟩,h.quotient_onto le_rfl,fun _ => rfl⟩
  intro a b
  change (second N).mkQ (A (e.ad a b)) = ⁅(second N).mkQ (A a),(second N).mkQ (A b)⁆
  rw [← LieHom.map_lie]
  exact (Submodule.Quotient.eq _).mpr (h.curv a b)

end FirstMap

end QINilpotent.PaperI.Mark
