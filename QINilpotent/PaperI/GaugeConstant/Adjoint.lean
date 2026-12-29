module

public import QINilpotent.PaperI.GaugeConstant.Centred

/-! A shift in the second layer acts by the first bracket modulo the third. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Geometry

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} (D : CentralFiltration d m)
    {N : Submodule ℝ M} (hN : d.ideal N)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
namespace Cocycle
include D

theorem ad_shift {x : M} (hx : x ∈ N) (y : M) (t : ℝ) (hi : d.ideal N) :
    d.Ad (d.exp (t • x)) y - y ∈ N := by
  have he := derivative_mem_submodule (ExpChart.Ad_deriv D.smooth x y) (N := N)
    (fun s => by rw [ExpChart.ad_skew D.smooth]; exact N.neg_mem (hi _ hx)) t
  rwa [zero_smul,d.zero,d.Ad_one] at he

theorem adjust_second :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (T : Piece (second I) (third I) W) (w : M), w ∈ second I →
      d.exp (-w) ∈ commutator H ∧ ∀ x y, x-y ∈ second I →
      d.Ad (d.exp (-w)) x - x ∈ second I ∧
        T.p (d.Ad (d.exp (-w)) x - x) = T.p ⁅y,w⁆ := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I T w hw
  have hn := (second I).neg_mem hw
  have hi : d.ideal (second I).toSubmodule := fun _ _ h => (second I).lie_mem h
  refine ⟨Abelian.mem D (N := I.toSubmodule) (by rw [derived_eq D]; exact hn),?_⟩
  intro x y he
  have shift := ad_shift D (N := (second I).toSubmodule) hn x
  refine ⟨by simpa only [one_smul] using! shift 1 hi,?_⟩
  have ha := ad_affine D T.p (-w) x (fun t =>
    T.kill _ (LieSubmodule.lie_mem_lie (I := I) (second_le I hn) (shift t hi))) 1
  have hb : d.ad (-w) x = ⁅x,w⁆ := by
    rw [ExpChart.ad_skew D.smooth,map_neg,neg_neg]
    rfl
  have hc := T.kill _ (LieSubmodule.lie_mem_lie (I := I) (second_le I he) hw)
  rw [sub_lie,map_sub,sub_eq_zero] at hc
  rw [one_smul,one_smul,hb,hc] at ha
  rw [map_sub,ha,add_sub_cancel_left]

end Cocycle

end QINilpotent.PaperI.Scaling
