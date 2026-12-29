module

public import QINilpotent.Common.ManifoldNilpotent.Partial

/-! The group bracket in the local coordinates is computed using the two invariant vector fields of the local product. No global chart is used. -/
@[expose] public section
namespace QINilpotent.SmoothExp.Origin
open Module Filter Topology VectorField Set Metric
open scoped ContDiff Manifold

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    (o : Origin E G)

set_option backward.isDefEq.respectTransparency false in
theorem pull_v (v : E) :
    mpullback 𝓘(ℝ,E) 𝓘(ℝ,E) o.point (mulInvariantVectorField (o.identification.symm v))
      =ᶠ[𝓝 0] fun x => o.Lfield x v := by
  filter_upwards [o.Lfield_has,o.tangent_inverse,o.tendsto_point.eventually o.forward]
    with x h inv d
  rw [mpullback,inv]
  let m := (o.point x * ·)
  have f : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) m :=
    (contMDiff_mul_left (I := 𝓘(ℝ,E)) (n := ∞)).mdifferentiable (by simp)
  have b : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) o.coord (m (o.point 0)) := by
    change MDifferentiableAt _ _ _ (o.point x * o.point 0)
    rw [o.zero,mul_one]
    exact d.mdifferentiableAt (by simp)
  have a := o.at_zero.mdifferentiableAt (by simp)
  have q := mfderiv_comp 0 b ((f (o.point 0)).comp 0 a)
  rw [mfderiv_eq_fderiv,mfderiv_comp (I' := 𝓘(ℝ,E)) _ (f (o.point 0)) a] at q
  let R (g : G) : E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) o.coord (m g)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) m g (tangentSpaceCast 𝓘(ℝ,E) (o.point 0) g
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) o.point 0 v)))
  have eq : R (o.point 0) = o.Lfield x v :=
    (DFunLike.congr_fun q.symm v).trans (DFunLike.congr_fun h.fderiv v)
  rw [o.zero] at eq
  have t : m 1 = o.point x := mul_one _
  unfold R at eq
  rw [t] at eq
  exact eq

variable [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false in
theorem bracket_origin (v w : E) :
    o.identification ⁅o.identification.symm v,o.identification.symm w⁆ =
      fderiv ℝ (fun x => o.Lfield x w) 0 v - fderiv ℝ (fun x => o.Lfield x v) 0 w := by
  have : LieGroup 𝓘(ℝ,E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have : LieGroup 𝓘(ℝ,E) (minSmoothness ℝ 2) G := LieGroup.of_le (n := ∞) (by simp)
  have q := mpullback_mlieBracket (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E)) (f := o.point) (x₀ := 0)
    (V := mulInvariantVectorField (o.identification.symm v))
    (W := mulInvariantVectorField (o.identification.symm w))
    (mdifferentiableAt_mulInvariantVectorField _) (mdifferentiableAt_mulInvariantVectorField _)
    o.at_zero (by simp)
  have e := (o.pull_v v).mlieBracket_vectorField_eq (o.pull_v w)
  rw [mpullback,o.tangent_inverse.self_of_nhds,o.zero] at q
  rw [← mlieBracketWithin_univ (V := fun x => o.Lfield x v),
    mlieBracketWithin_eq_lieBracketWithin,lieBracketWithin_univ,lieBracket] at e
  rw [o.left_unit,o.left_unit] at e
  exact q.trans e

end QINilpotent.SmoothExp.Origin
