module

public import QINilpotent.Common.ManifoldOrigin.Nilpotent
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Algebra.Lie.Nilpotent

/-! The tangent identification for a centred local chart. It is valid before there is any global exponential map. -/
@[expose] public section
namespace QINilpotent.SmoothExp.Origin
open Module Filter Topology VectorField Set Metric
open scoped ContDiff Manifold

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (o : Origin E G)

theorem tangent_left : ∀ᶠ x in 𝓝 (0:E),
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) o.coord (o.point x)).comp
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) o.point x) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ,E) x) := by
  filter_upwards [o.right.eventually_nhds,o.backward,o.tendsto_point.eventually o.forward]
    with x h a b
  rw [← mfderiv_comp _ (b.mdifferentiableAt (by simp)) (a.mdifferentiableAt (by simp))]
  have e : o.coord ∘ o.point =ᶠ[𝓝 x] id := h
  rw [e.mfderiv_eq,mfderiv_id]
  rfl

theorem tangent_right : ∀ᶠ g in 𝓝 (1:G),
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) o.point (o.coord g)).comp
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) o.coord g) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ,E) g) := by
  filter_upwards [o.left.eventually_nhds,o.forward,o.tendsto_coord.eventually o.backward]
    with g h a b
  rw [← mfderiv_comp _ (b.mdifferentiableAt (by simp)) (a.mdifferentiableAt (by simp))]
  have e : o.point ∘ o.coord =ᶠ[𝓝 g] id := h
  rw [e.mfderiv_eq,mfderiv_id]
  rfl

theorem tangent_inverse : ∀ᶠ x in 𝓝 (0:E),
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) o.point x).inverse =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) o.coord (o.point x) := by
  filter_upwards [o.tangent_left,o.right,o.tendsto_point.eventually o.tangent_right] with x a eq b
  rw [eq] at b
  exact ContinuousLinearMap.inverse_eq b a

noncomputable def identification : GroupLieAlgebra 𝓘(ℝ,E) G ≃ₗ[ℝ] E where
  toFun := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) o.coord 1
  invFun := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) o.point 0
  left_inv v := by
    have q := o.tangent_right.self_of_nhds
    rw [o.unit] at q
    exact DFunLike.congr_fun q v
  right_inv v := by
    have q := o.tangent_left.self_of_nhds
    rw [o.zero] at q
    exact DFunLike.congr_fun q v
  map_add' v w := map_add _ _ _
  map_smul' t v := map_smul _ _ _

end QINilpotent.SmoothExp.Origin
