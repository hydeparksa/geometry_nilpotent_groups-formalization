module

public import QINilpotent.PaperI.FreeThree.Tensor
public import QINilpotent.PaperI.FreeModel.Universal

/-! Every skew cyclic tensor is a reading of the free third layer.
Scalar readings suffice, since evaluation embeds the value space into
a product of real lines and this linear embedding has a retraction. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

namespace Model
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℕ} (F : Model V c)
variable [FiniteDimensional ℝ V] (hc : 3 ≤ c)

noncomputable def scalar (t : Triple V ℝ) : F.L →ₗ[ℝ] ℝ :=
  Cubic.top.comp (F.linear (Cubic.law t).central hc Cubic.incl).toLinearMap

theorem scalar_tensor (t : Triple V ℝ) (u v w : V) :
    F.scalar hc t (F.H.tensor.T u v w) = t.T u v w := by
  rw [scalar,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,F.H.tensor_eval,F.linear_triple]
  exact Cubic.read t u v w

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (τ : Triple V Z)

def component (φ : Dual ℝ Z) : Triple V ℝ where
  T := ((φ.compRight ℝ).compRight ℝ).comp τ.T
  skew x y z := by
    change φ (τ.T x y z) = -φ (τ.T x z y)
    rw [τ.skew,map_neg]
  cyclic x y z := by
    change φ (τ.T x y z) + φ (τ.T y z x) + φ (τ.T z x y) = 0
    rw [← map_add,← map_add,τ.cyclic,map_zero]

include hc in
theorem third_exists :
    ∃ q : F.L →ₗ[ℝ] Z, ∀ u v w, q (F.H.tensor.T u v w) = τ.T u v w := by
  let eval : Z →ₗ[ℝ] (Dual ℝ Z → ℝ) := LinearMap.pi id
  have inj : eval.ker = ⊥ := by
    refine bot_unique fun z hz => (forall_dual_apply_eq_zero_iff ℝ z).mp ?_
    exact fun φ => congrFun (LinearMap.mem_ker.mp hz) φ
  obtain ⟨p,hp⟩ := eval.exists_leftInverse_of_injective inj
  let q := LinearMap.pi fun φ => F.scalar hc (component τ φ)
  refine ⟨p.comp q,fun u v w => ?_⟩
  have eq : q (F.H.tensor.T u v w) = eval (τ.T u v w) :=
    funext fun φ => F.scalar_tensor hc (component τ φ) u v w
  rw [LinearMap.comp_apply,eq]
  exact LinearMap.congr_fun hp (τ.T u v w)

noncomputable def third : F.L →ₗ[ℝ] Z := (F.third_exists hc τ).choose

theorem third_tensor (u v w : V) :
    F.third hc τ (F.H.tensor.T u v w) = τ.T u v w :=
  (F.third_exists hc τ).choose_spec u v w

end Model

end QINilpotent.PaperI.Geometry.Free
