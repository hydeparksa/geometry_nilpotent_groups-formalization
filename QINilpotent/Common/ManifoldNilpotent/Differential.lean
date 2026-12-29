module

public import QINilpotent.Common.ManifoldNilpotent.Bracket
public import QINilpotent.Common.ManifoldVelocity.Smooth

/-! The right invariant field is obtained from the left invariant field using right conjugation. Differentiating this identity at the origin identifies the infinitesimal adjoint action, with its sign. -/
@[expose] public section
namespace QINilpotent.SmoothExp.Origin
open Module Filter Topology VectorField Set Metric
open scoped ContDiff Manifold

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    (o : Origin E G)

theorem right_from_left : ∀ᶠ x in 𝓝 (0:E),
    o.Rfield x = (o.Lfield x).comp (o.adj (o.point x)) := by
  filter_upwards [o.Lfield_has,o.Rfield_has] with x l r
  let g := o.point x
  have a := o.adj_has g
  have k : HasFDerivAt (fun z => o.coord (o.point x * o.point z)) (o.Lfield x)
      (o.coord (g⁻¹ * o.point 0 * g)) := by
    rw [a.one,o.unit]
    exact l
  apply r.unique
  apply (k.comp 0 a.has).congr_of_eventuallyEq
  filter_upwards [a.back] with z t
  simp only [Function.comp_apply,t,show o.point x = g from rfl,← mul_assoc,mul_inv_cancel,one_mul]

noncomputable def infinitesimal (v : E) :=
  fderiv ℝ (fun x => o.adj (o.point x) v) 0

theorem infinitesimal_has (v : E) :
    HasFDerivAt (fun x => o.adj (o.point x) v) (o.infinitesimal v) 0 :=
  (((o.adj_smooth o.at_zero).differentiableAt (by simp)).clm_apply
    (differentiableAt_const v)).hasFDerivAt

theorem exchange (u v : E) :
    fderiv ℝ (fun x => o.Lfield x u) 0 v =
    o.infinitesimal v u + fderiv ℝ (fun x => o.Lfield x v) 0 u := by
  have d := o.Lfield_smooth.hasFDerivAt
  have a := d.clm_apply (o.infinitesimal_has v)
  have b := d.clm_apply (hasFDerivAt_const v _)
  have r : HasFDerivAt (fun x => o.Rfield x v) _ 0 :=
    a.congr_of_eventuallyEq (o.right_from_left.mono fun _ h => DFunLike.congr_fun h v)
  rw [← o.mixed,r.fderiv,b.fderiv]
  simp [o.left_unit,o.zero,o.adj_one]

theorem infinitesimal_apply [FiniteDimensional ℝ E] (u v : E) :
    o.infinitesimal v u =
      -o.identification ⁅o.identification.symm u,o.identification.symm v⁆ := by
  rw [o.bracket_origin,o.exchange u v]
  abel

end QINilpotent.SmoothExp.Origin
