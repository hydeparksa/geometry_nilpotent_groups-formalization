module

public import QINilpotent.PaperI.PowerContinuation.Split

/-! A first positive interpolation parameter follows from the strict gain modulo the first slow subspace. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {U Z ι κ : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} {x : ι → U} {w : ι → ℚ} [Fintype κ] {f : Flag.Frame t κ}
    {B : Submodule ℝ U} {θ φ γ ε : ℝ}
variable (h : Marks f x w) (hθ : 0 < θ) (hg : γ ∈ Ico (0:ℝ) 1)
    (margin : (2+γ)*cap θ < 3) (off : TwoSlow t B)

include hg in
theorem initial_parameter : ∃ θ ∈ Ioc (0:ℝ) 1, (2+γ)*cap θ < 3 := by
  refine ⟨(1-γ)/2,⟨by linarith [hg.2],by linarith [hg.1]⟩,?_⟩
  unfold cap
  nlinarith [hg.2]

noncomputable def initialExpansion : Expansion t x (fun j => travel θ (w j)) (κ ⊕ κ) where
  vector := initialVector f B
  read := initialRead f B
  price := initialCost γ θ
  recover y := by rw [initial_sum,sub_self]; exact t.common.zero_mem
  length k j := by
    have hp : 0 < cap θ := by unfold cap; positivity
    linarith [initial_le hθ hg.2 k,travel_le hθ.le (h.bounds j).2,
      mul_nonneg hg.1 hp.le]
  area k n j ne := by
    linarith [initial_pair hθ hg.2 off f k n ne,travel_le hθ.le (h.bounds j).2]
  cubic k n r ne := by
    linarith [initial_pair hθ hg.2 off f k n ne,initial_le hθ hg.2 r]

end QINilpotent.PaperI.Powers
