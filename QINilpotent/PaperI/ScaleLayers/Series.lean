module

public import QINilpotent.PaperI.ScaleSmall.Inner
public import QINilpotent.Common.InverseDexp
public import QINilpotent.Common.Polynomial.Primitive

/-! The intrinsic filtration in logarithmic coordinates. The index is the weight minus one. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)

noncomputable def series (i : ℕ) : Submodule ℝ L :=
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  (layer L i).toSubmodule

theorem series_succ (i : ℕ) :
    series C (i+1) = Submodule.span ℝ {z | ∃ x y, y ∈ series C i ∧ e.ad x y = z} := by
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  change (layer L (i+1)).toSubmodule = _
  rw [layer,LieModule.lowerCentralSeries_succ,LieSubmodule.lieIdeal_oper_eq_linear_span']
  congr 1
  ext z
  exact ⟨fun ⟨x,_,y,hy,h⟩ => ⟨x,y,hy,h⟩,
    fun ⟨x,y,hy,h⟩ => ⟨x,LieSubmodule.mem_top x,y,hy,h⟩⟩

noncomputable def intrinsic : CentralFiltration e c where
  smooth := C.smooth
  stage := series C
  start := rfl
  stop := eq_bot_iff.mpr (le_trans (lower_le C c) C.stop.le)
  nested := by
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    exact fun _ _ h _ hx => LieModule.antitone_lowerCentralSeries ℝ L L h hx
  lower := by
    intro x p y hy
    rw [series_succ]
    exact Submodule.subset_span ⟨x,y,hy,rfl⟩

theorem ad_series {i j : ℕ} {x y : L} (hx : x ∈ series C i) (hy : y ∈ series C j) :
    e.ad x y ∈ series C (i+j+1) := by
  induction i generalizing x y j with
  | zero =>
    rw [zero_add]
    exact (intrinsic C).lower x hy
  | succ i ih =>
    rw [series_succ] at hx
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u,v,hv,rfl⟩ := ha
      rw [show i+1+j+1 = i+j+1+1 by omega,
        eq_sub_iff_add_eq.mpr (ExpChart.ad_leibniz C.smooth u v y).symm]
      exact Submodule.sub_mem _ ((intrinsic C).lower _ (ih hv hy))
        (ih hv ((intrinsic C).lower _ hy))
    | zero => simp
    | add a b _ _ ha hb => rw [map_add,add_apply]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ a hb

end QINilpotent.PaperI.Scaling
