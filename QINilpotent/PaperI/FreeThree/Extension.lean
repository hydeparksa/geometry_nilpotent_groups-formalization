module

public import QINilpotent.PaperI.FreeThree.Restriction
public import QINilpotent.PaperI.FreeModel.Graded
public import QINilpotent.PaperI.Extension.Reading

/-! The auxiliary extension of Paper I §7. Ordinary cubic evaluation
must factor through the tensor. This is the only compatibility needed. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

namespace Model
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℕ} (F : Model V c)
variable [FiniteDimensional ℝ V] (hc : 3 ≤ c)
variable {H M : Type*} [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M}
variable {n : ℕ} {D : Dilations H} {j : V →ₗ[ℝ] M} (T : Stratified d D j n)
    (le : n ≤ c) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (τ : Triple V Z) (p : Z →ₗ[ℝ] M)
    (factor : ∀ u v w, p (τ.T u v w) = T.tensor.T u v w)

include factor in
theorem ordinary_third {x : F.L} (hx : x ∈ stratum F.e F.i 2) :
    F.linear T.central le j x = p (F.third hc τ x) := by
  refine F.eq_on_third (q := (F.linear T.central le j).toLinearMap)
    (r := p.comp (F.third hc τ)) ?_ hx
  intro u v w
  rw [LinearMap.comp_apply,F.third_tensor,factor,ContinuousLinearMap.coe_coe,
    F.H.tensor_eval,F.linear_triple,T.tensor_eval]

noncomputable def extension : Extension F.H T Z where
  π := F.hom T.central le j
  graded := F.projection T le
  third := F.third hc τ
  ordinary x hx hz := by
    rw [← F.exp_linear,F.ordinary_third hc T le τ p factor hx,hz,map_zero,d.zero]

theorem extension_third : (F.extension hc T le τ p factor).third = F.third hc τ := rfl

attribute [local instance] Submodule.isClosed_of_finiteDimensional homogeneousQuotient
  isometric_quotient

theorem extension_tensor (u v w : V) :
    (F.extension hc T le τ p factor).read
      ((F.extension hc T le τ p factor).stratified.tensor.T u v w) = τ.T u v w := by
  rw [Extension.read_tensor,F.extension_third,F.third_tensor]

theorem extension_nonzero (nz : τ.T ≠ 0) :
    (F.extension hc T le τ p factor).stratified.tensor.T ≠ 0 := by
  intro h
  apply nz
  ext u v w
  rw [← F.extension_tensor hc T le τ p factor,h]
  exact map_zero _

end Model

end QINilpotent.PaperI.Geometry.Free
