module

public import QINilpotent.PaperII.Weak.Regular

/-! Translate the test in the direction opposite to the flow.
This gives a derivative formula involving only the smooth factor. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : smoothLaw e)

omit [IsTopologicalGroup G] in
theorem undo (e : ExpChart G L) (y : G) (v : L) (t : ℝ) :
    y * e.exp (t • v) * e.exp ((-t) • v) = y := by
  rw [mul_assoc,← e.line,add_neg_cancel,zero_smul,e.zero,mul_one]

noncomputable def shift (v : L) (t : ℝ) (φ : Test e Set.univ) : Test e Set.univ :=
  ⟨_,law.right (test_smooth φ) (e.exp ((-t) • v)),
    (test_compact φ).comp_homeomorph (Homeomorph.mulRight _),Set.subset_univ _⟩

theorem shift_val (v : L) (t : ℝ) (φ : Test e Set.univ) (y : G) :
    (shift law v t φ).val y = φ.val (y * e.exp ((-t) • v)) := rfl

theorem shift_zero (v : L) (φ : Test e Set.univ) : shift law v 0 φ = φ := by
  apply Subtype.ext
  funext y
  simp [shift_val,e.zero]

theorem shift_commute (v : L) (t : ℝ) (φ : Test e Set.univ) :
    testField law Set.univ v (shift law v t φ) =
    shift law v t (testField law Set.univ v φ) := by
  apply Subtype.ext
  funext y
  apply (field_zero law (test_smooth (shift law v t φ)) y v).unique
  have eq (s : ℝ) : (shift law v t φ).val (y * e.exp (s • v)) =
      φ.val (y * e.exp ((-t) • v) * e.exp (s • v)) := by
    rw [shift_val,mul_assoc,mul_assoc,← e.line,← e.line,add_comm]
  simp only [eq]
  exact field_zero law (test_smooth φ) _ _

theorem shift_deriv (v : L) (t : ℝ) (φ : Test e Set.univ) (y : G) :
    HasDerivAt (fun s => (shift law v s φ).val y)
      (-(shift law v t (testField law Set.univ v φ)).val y) t := by
  have deriv := field_line law (test_smooth φ) y (-v) t
  simpa only [shift_val,testField_val,smul_neg,neg_smul,field,map_neg] using! deriv

variable [MeasurableSpace G] [BorelSpace G] (ρ : Measure G) [IsMulRightInvariant ρ]
    [IsFiniteMeasureOnCompacts ρ]

omit [IsFiniteMeasureOnCompacts ρ] in
theorem shift_change (v : L) (t : ℝ) (φ : Test e Set.univ) (f : C(G, ℝ)) :
    (∫ y, (shift law v t φ).val y * f y ∂ρ) =
      ∫ y, φ.val y * f (y * e.exp (t • v)) ∂ρ := by
  simpa only [shift_val,undo] using
    (integral_mul_right_eq_self (μ := ρ) (fun y => (shift law v t φ).val y * f y)
      (e.exp (t • v))).symm

theorem regular_shift (v : L) (t : ℝ) (φ : Test e Set.univ) (f : C(G, ℝ)) :
    regular ρ e Set.univ f (shift law v t φ) =
      ((∫ y, φ.val y * f (y * e.exp (t • v)) ∂ρ : ℝ) : ℂ) := by
  rw [regular_apply,shift_change]

end QINilpotent.PaperII.Weak
