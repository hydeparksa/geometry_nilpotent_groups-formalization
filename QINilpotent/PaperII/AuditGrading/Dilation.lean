module

public import QINilpotent.PaperII.AuditGrading.Integration

/-! The action of the positive reals on the group uses its prescribed chart topology. No compatible homogeneous distance is needed here. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Layers
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {W : ℕ → Submodule ℝ L} {c : ℕ}
    (h : Layers e i W c)

noncomputable def dil (r : ℝ) (g : G) : G := e.exp (h.linear r (e.exp.symm g))

theorem dil_exp (r : ℝ) (x : L) : h.dil r (e.exp x) = e.exp (h.linear r x) := by
  rw [dil,e.exp.symm_apply_apply]

theorem dil_hor (r : ℝ) (v : V) : h.dil r (e.exp (i v)) = e.exp (i (r • v)) := by
  rw [h.dil_exp,h.on_horizontal]

theorem dil_mul (r s : ℝ) (g : G) : h.dil r (h.dil s g) = h.dil (r*s) g := by
  simp only [dil,e.exp.symm_apply_apply,h.multiply]

theorem dil_unit (g : G) : h.dil 1 g = g := by rw [dil,h.unit,e.exp.apply_symm_apply]

variable [FiniteDimensional ℝ L]

theorem preserve (r : ℝ) (g k : G) : h.dil r (g*k) = h.dil r g * h.dil r k := by
  obtain ⟨x,rfl⟩ := e.exp.surjective g
  obtain ⟨y,rfl⟩ := e.exp.surjective k
  rw [h.dil_exp,h.dil_exp]
  change e.exp (h.linear r (e.product (x,y))) = _
  rw [h.product,ExpChart.product,e.exp.apply_symm_apply]

noncomputable def action (r : ℝ) (p : 0 < r) : G ≃* G where
  toFun := h.dil r
  invFun := h.dil r⁻¹
  left_inv g := by rw [h.dil_mul,inv_mul_cancel₀ p.ne',h.dil_unit]
  right_inv g := by rw [h.dil_mul,mul_inv_cancel₀ p.ne',h.dil_unit]
  map_mul' := h.preserve r

omit [FiniteDimensional ℝ L] in
theorem dil_one (r : ℝ) : h.dil r 1 = 1 := by
  simpa only [e.zero,map_zero] using h.dil_exp r 0

theorem dil_cont (r : ℝ) : Continuous (h.dil r) :=
  e.exp.continuous.comp ((h.linear r).continuous_of_finiteDimensional.comp e.exp.symm.continuous)

end QINilpotent.PaperII.Audit.Layers
