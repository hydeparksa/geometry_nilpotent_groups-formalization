module

public import QINilpotent.PaperI.CommutatorPower.Untwisted

/-! Lengths of integrals of scalar velocities and their linear ray estimates. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {α : L →ₗ[ℝ] Hilbert μ} (T : Spatial S) (strong : S.Strong) (mom : ∀ a, PolyMoments μ (α a))
    (add : ∀ x y, Scalar.integral e S α (x*y) =
      Scalar.integral e S α x + S.T x (Scalar.integral e S α y))

include T strong mom

include add in
theorem scalar_length (D : Subgroup G) :
    Length D (fun g p => size p (Scalar.integral e S α g)) := by
  have he : Scalar.integral e S α 1 = 0 := by
    simp [Scalar.integral,Scalar.segment,e.exp.symm_apply_eq.mpr e.zero.symm]
  refine ⟨fun p _ _ => ?_,fun g _ p _ _ => ?_,fun g _ k _ p hp ht => ?_⟩
  · rw [he,zero]
  · have hh := add g g⁻¹
    rw [mul_inv_cancel,he,add_comm,eq_comm,add_eq_zero_iff_eq_neg] at hh
    rw [← T.size_eq g (Scalar.integral _ _ _ g⁻¹),hh,size_neg]
  · rw [add]
    refine (size_add (integral_all T strong (fun a => (mom a).all) _) (le_trans
      (by norm_num) hp) ht _).trans ?_
    rw [T.size_eq]

omit [IsProbabilityMeasure μ] in
theorem scalar_ray (X : L) : RayPower e (fun g p => size p (Scalar.integral e S α g)) X 1 := by
  refine ⟨_,(mom X).allowance,fun r _ t ht p hp he => ?_⟩
  rw [Real.rpow_one,mul_comm _ r]
  refine (integral_bound T strong (fun a => (mom a).all) _ (le_trans (by norm_num) hp) he).trans ?_
  rw [e.exp.symm_apply_apply,map_smul,size_smul]
  exact mul_le_mul_of_nonneg_right ht (positive _ _)

end QINilpotent.PaperI.Scaling
