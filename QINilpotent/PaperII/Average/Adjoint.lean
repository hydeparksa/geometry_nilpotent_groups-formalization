module

public import QINilpotent.PaperII.Average.Action

/-! Taking the adjoint of an average reflects the kernel. A signed
right invariant derivative is a left derivative between reflections. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace OrthogonalAction

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ρ : OrthogonalAction G E)
variable [IsTopologicalGroup G] {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L}

noncomputable def reflect : Kernel e →ₗ[ℝ] Kernel e where
  toFun φ := ⟨fun y => φ.val y⁻¹,by
    have d := (value_smooth φ).comp (contDiff_id (𝕜 := ℝ) (E := L)).neg
    simpa only [smooth,Function.comp_def,value,id_eq,exp_neg] using d,
    (test_compact φ).comp_homeomorph (Homeomorph.inv G),subset_univ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reflect_val (φ : Kernel e) (x : G) : (reflect φ).val x = φ.val x⁻¹ := rfl

theorem reflect_twice (φ : Kernel e) : reflect (reflect φ) = φ := by
  apply Subtype.ext
  funext x
  rw [reflect_val,reflect_val,inv_inv]

noncomputable def diff (law : smoothLaw e) (v : L) : Kernel e →ₗ[ℝ] Kernel e :=
  reflect.comp ((testField law univ v).comp reflect)

theorem diff_val (law : smoothLaw e) (v : L) (φ : Kernel e) (x : G) :
    (diff law v φ).val x = field e v (reflect φ).val x⁻¹ := rfl

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsInvInvariant μ]

omit [BorelSpace G] in
theorem integral_reflect [MeasurableInv G] (φ : Kernel e) :
    (∫ x, (reflect φ).val x ∂μ) = ∫ x, φ.val x ∂μ :=
  integral_inv_eq_self _ _

theorem star_average [IsFiniteMeasureOnCompacts μ] (φ : Kernel e) :
    star (ρ.average μ φ) = ρ.average μ (reflect φ) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right,real_inner_comm,ρ.inner_avg,ρ.inner_avg,
    ← integral_inv_eq_self (fun y => (reflect φ).val y * ⟪z,ρ.act y u⟫) μ]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [reflect_val,inv_inv,ρ.inner_inv x z u]
    rw [real_inner_comm])

end OrthogonalAction
end QINilpotent.PaperII
