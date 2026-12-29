module

public import QINilpotent.PaperI.AreaSquare.Basic

/-! Pointwise products of a maximal sequence and a square sequence are square. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {x y : ℕ → Hilbert μ}

namespace Maximal

theorem poly (h : Maximal x) (n : ℕ) : PolyMoments μ (x n) := by
  obtain ⟨U,hU,b⟩ := h
  exact hU.of_le (Lp.memLp _).aestronglyMeasurable ((b n).mono fun _ hb => hb.trans (le_abs_self _))

theorem fixed {X : Hilbert μ} (h : PolyMoments μ X) : Maximal (fun _ => X) :=
  ⟨_,h.abs,fun _ => Eventually.of_forall fun _ => le_rfl⟩

theorem add (h : Maximal x) (j : Maximal y) : Maximal (fun n => x n + y n) := by
  obtain ⟨U,hU,b⟩ := h
  obtain ⟨V,hV,c⟩ := j
  refine ⟨_,hU.add hV,fun n => ?_⟩
  filter_upwards [b n,c n,Lp.coeFn_add (x n) (y n)] with ω hb hc eq
  rw [eq,Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add hb hc)

theorem product (h : Maximal x) (j : Squares y) : Squares (fun n => product (x n) (y n)) := by
  obtain ⟨U,hU,b⟩ := h
  refine (j.raw.mul hU).of_le (fun _ => (Lp.memLp _).aestronglyMeasurable) fun n => ?_
  have hx : PolyMoments μ (x n) :=
    hU.of_le (Lp.memLp _).aestronglyMeasurable ((b n).mono fun _ hb => hb.trans (le_abs_self _))
  filter_upwards [b n,product_ae hx.all (j.all n)] with ω hb eq
  rw [eq,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb.trans (le_abs_self _)) (abs_nonneg _)

end Maximal

theorem Squares.product (h : Squares x) (j : Squares y) : Squares (fun n => product (x n) (y n)) :=
  h.maximal.product j

theorem Squares.fixed (h : Squares x) {Y : Hilbert μ} (j : PolyMoments μ Y) :
    Squares (fun n => Areas.product (x n) Y) := by
  simp_rw [product_comm _ Y]
  exact (Maximal.fixed j).product h

end QINilpotent.PaperI.Areas
