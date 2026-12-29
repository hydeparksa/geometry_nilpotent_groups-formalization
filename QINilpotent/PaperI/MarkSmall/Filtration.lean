module

public import QINilpotent.PaperI.MarkPiece.Second

/-! The lower central series lies in every central filtration of the exponential chart. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)

theorem lower_le :
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∀ n : ℕ, (layer L n).toSubmodule ≤ C.stage n := by
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  intro _ _ n
  induction n with
  | zero => rw [C.start]; exact le_top
  | succ n ih =>
    rw [layer,LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span',Submodule.span_le]
    rintro _ ⟨x,_,y,hy,rfl⟩
    exact C.lower x (ih hy)

theorem nilpotence :
    let _ := ExpChart.lieRing C.smooth
    LieModule.IsNilpotent L L := by
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  refine (LieModule.isNilpotent_iff ℝ L L).mpr ⟨c,eq_bot_iff.mpr ?_⟩
  have hh := lower_le C c
  rw [C.stop] at hh
  exact fun _ hx => (LieSubmodule.mem_bot _).mpr ((Submodule.mem_bot ℝ).mp (hh hx))

end QINilpotent.PaperI.Mark
