module

public import QINilpotent.PaperII.Euler.Plane

/-! An invariant scalar product. Inverting the integration variable
keeps the proof entirely in terms of left invariance. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ}
    {C : Type*} [Group C] [TopologicalSpace C]
    [MeasurableSpace C] [BorelSpace C] [IsTopologicalGroup C] [CompactSpace C]
    (μ : Measure C) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

namespace LinearAction

variable (U : LinearAction C V)

omit [FiniteDimensional ℝ V] [MeasurableSpace C] [BorelSpace C] [CompactSpace C] in
theorem inner_cont (x y : V) :
    Continuous (fun k : C => ⟪U.act k⁻¹ x,U.act k⁻¹ y⟫) :=
  ((U.cont.comp continuous_inv).clm_apply continuous_const).inner
    ((U.cont.comp continuous_inv).clm_apply continuous_const)

@[instance_reducible] noncomputable def metric : InnerProductSpace.Core ℝ V where
  inner x y := ∫ k, ⟪U.act k⁻¹ x,U.act k⁻¹ y⟫ ∂μ
  conj_inner_symm x y := by simp [real_inner_comm]
  re_inner_nonneg x := by
    exact integral_nonneg (fun _ => real_inner_self_nonneg)
  add_left x y z := by
    simp only [map_add,inner_add_left]
    exact integral_add
      ((U.inner_cont x z).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((U.inner_cont y z).integrable_of_hasCompactSupport (.of_compactSpace _))
  smul_left x y r := by
    simp [real_inner_smul_left,integral_const_mul]
  definite x h := by
    by_contra hx
    apply ne_of_gt _ h
    apply (U.inner_cont x x).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (.of_compactSpace _) (fun _ => real_inner_self_nonneg) (x:=1)
    rw [inv_one,map_one]
    exact (real_inner_self_pos.mpr hx).ne'

omit [FiniteDimensional ℝ V] [IsProbabilityMeasure μ] in
theorem isometry (s : C) (x y : V) :
    (U.metric μ).inner (U.act s x) (U.act s y) = (U.metric μ).inner x y := by
  change (∫ k, ⟪U.act k⁻¹ (U.act s x),U.act k⁻¹ (U.act s y)⟫ ∂μ) =
    ∫ k, ⟪U.act k⁻¹ x,U.act k⁻¹ y⟫ ∂μ
  simpa only [mul_inv_rev,inv_inv,map_mul,mul_apply_eq_comp] using
    integral_mul_left_eq_self (μ:=μ) (fun k => ⟪U.act k⁻¹ x,U.act k⁻¹ y⟫) s⁻¹

end LinearAction

end QINilpotent.PaperII.Euler
