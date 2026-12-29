module

public import QINilpotent.PaperI.SmoothWord.Matrix

/-! Localise the inverse matrix by a compact smooth density of mass one. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)

namespace Frame
variable {n : ℕ} (F : Frame e n)

structure Kernel (F : Frame e n) where
  φ : Params n → ℝ
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  mass : (∫ z, φ z) = 1
  regular : ∀ z ∈ tsupport φ, (F.mat z).IsInvertible

include C in
theorem kernel : Nonempty F.Kernel := by
  obtain ⟨f,sub,comp,sm,rng,hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) (F.invertible C)
  have nn : 0 ≤ f := fun z => (rng (mem_range_self z)).1
  have pos : 0 < ∫ z, f z :=
    sm.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) comp nn
      (by rw [hx]; norm_num)
  refine ⟨fun z => (∫ x, f x)⁻¹ * f z,contDiff_const.mul sm,comp.mul_left,?_,?_⟩
  · rw [integral_const_mul,inv_mul_cancel₀ pos.ne']
  · intro z hz
    refine sub (show z ∈ tsupport f from ?_)
    by_contra h
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with w hw
    simp only [hw,Pi.zero_apply,mul_zero]

end Frame

end QINilpotent.PaperI.Window
