module

public import QINilpotent.PaperII.AuditExamples.Kernels

/-! An Engel shear fixes the hyperplane of elements with zero first coordinate pointwise. It may therefore be joined continuously to the identity across that hyperplane. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff



noncomputable def skew (a : ℝ) (v : Plane) : Plane := (v.1,v.2+a*v.1)

theorem skew_norm (a : ℝ) (v : Plane) : ‖skew a v‖ ≤ (1+|a|)*‖v‖ := by
  have x : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_left _ _
  have y : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]; exact le_max_right _ _
  rw [Prod.norm_def,skew,add_mul,one_mul]
  change max ‖v.1‖ ‖v.2+a*v.1‖ ≤ _
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (x.trans (le_add_of_nonneg_right (by positivity)))
    ((abs_add_le _ _).trans (add_le_add y (by rw [abs_mul]; gcongr)))

abbrev Engel := G single

noncomputable def axis (g : Engel) : ℝ := g.coord.1.1

noncomputable def skewMap (a : ℝ) (g : Engel) : Engel := ⟨skew a g.coord.1,g.coord.2⟩

noncomputable def hor (v : Plane) : Engel := (e single).exp (incl ℝ v)

theorem axis_hor (g : Engel) (v : Plane) : axis (g * hor v) = axis g + v.1 := rfl

theorem skew_mul (a : ℝ) (g k : Engel) :
    skewMap a (g*k) = skewMap a g * skewMap a k := by
  apply G.ext
  change (skew a (mul single g.coord k.coord).1,(mul single g.coord k.coord).2) =
    mul single (skew a g.coord.1,g.coord.2) (skew a k.coord.1,k.coord.2)
  ext <;> simp [mul,area,correction,single,skew] <;> ring_nf
  exact Or.inl trivial

theorem skew_hor (a : ℝ) (v : Plane) : skewMap a (hor v) = hor (skew a v) := rfl

theorem skew_fixed (a : ℝ) {g : Engel} (p : axis g = 0) : skewMap a g = g := by
  apply G.ext
  change (skew a g.coord.1,g.coord.2) = g.coord
  change g.coord.1.1 = 0 at p
  ext <;> simp [skew,p]

noncomputable def shear (a : ℝ) (g : Engel) := if axis g ≤ 0 then g else skewMap a g

theorem shear_continuous (a : ℝ) : Continuous (shear a) := by
  have ax : Continuous axis := (chart single).symm.continuous.fst.fst
  have sm : Continuous (fun x : L ℝ => (skew a x.1,x.2)) := by unfold skew; fun_prop
  have sk : Continuous (skewMap a) := (chart single).continuous.comp
    (sm.comp (chart single).symm.continuous)
  exact continuous_id.if_le sk ax continuous_const (fun _ z => (skew_fixed a z).symm)

theorem shear_inverse (a : ℝ) (g : Engel) : shear (-a) (shear a g) = g := by
  have ax : axis (skewMap a g) = axis g := rfl
  by_cases z : axis g ≤ 0
  · simp [shear,z]
  simp only [shear,z,ite_false,ax]
  apply G.ext
  change (skew (-a) (skew a g.coord.1),g.coord.2) = g.coord
  simp [skew]

end QINilpotent.PaperII.Audit.Examples
