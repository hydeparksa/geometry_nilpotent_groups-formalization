module

public import QINilpotent.PaperI.PowerContinuation.Initial

/-! The strict weighted inequalities are uniform up to and including the endpoint. The loss is measured in box exponents. -/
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
variable (h : Marks f x w) (hφ : φ ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (small : 4*ε < φ)

omit [Fintype κ] in
theorem travel_three (hθ : θ ∈ Ioc (0:ℝ) 1) {s : ℚ} (hs : s ≤ 1) :
    travel θ s ≤ 3/2 := by
  apply (travel_le hθ.1.le hs).trans
  unfold cap
  linarith [hθ.2]

noncomputable def laterExpansion : Expansion t x (fun j => travel φ (w j)) κ where
  vector := f.e
  read := reading f
  price k := cost φ (f.w k) + ε
  recover y := by
    rw [reconstruct]
    simpa [kept] using dismissed_mem f y
  length k j := by
    linarith [hφ.2,cost_le hφ.1.le (f.bounds k).2,travel_three hφ (h.bounds j).2]
  area k n j ne := by
    have H : f.w k + f.w n + w j ≤ 2 := by
      by_contra! h'
      exact ne (f.above_two (f.in_layer rfl) (f.in_layer rfl) (h.layer j) h')
    have E : (f.w k:ℝ) + (f.w n:ℝ) + (w j:ℝ) ≤ 2 := by exact_mod_cast H
    unfold travel cost
    linarith [mul_le_mul_of_nonneg_left E hφ.1.le]
  cubic k n r ne := by
    have E : (f.w k:ℝ) + (f.w n:ℝ) + (f.w r:ℝ) ≤ 2 := by exact_mod_cast f.upper ne
    unfold cost
    linarith [mul_le_mul_of_nonneg_left E hφ.1.le,hφ.1]

end QINilpotent.PaperI.Powers
